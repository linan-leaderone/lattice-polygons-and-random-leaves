import Research.LeafRec
open Finset Filter Topology
noncomputable section
namespace Spider

def rate (r c : ℕ) (t : ℝ) := if r ≤ c then p (c-r) t else 0
def rateDiff (r c : ℕ) (t : ℝ) := rate r c t - rate r (c-1) t

def Flow (f : ℕ → ℝ → ℝ) := ∀ c t, HasDerivAt (f c) (f (c-1) t - f c t) t

lemma rate_flow {r : ℕ} (hr : 0 < r) : Flow (rate r) := by
  intro c t
  unfold rate
  rcases lt_trichotomy c r with h|h|h
  · simpa [not_le.mpr h,show ¬r ≤ c-1 by omega] using (hasDerivAt_const t (0:ℝ))
  · subst c
    simpa [show ¬r ≤ r-1 by omega] using dp0 t
  · have he : c-r = c-1-r+1 := by omega
    simp only [if_pos h.le,if_pos (show r ≤ c-1 by omega),he]
    exact dp _ _

lemma diff_flow {r : ℕ} (hr : 0 < r) : Flow (rateDiff r) := by
  intro c t
  convert (rate_flow hr c t).sub (rate_flow hr (c-1) t) using 1
  unfold rateDiff;ring

lemma W_flow : Flow W := by
  intro c t
  cases c with
  | zero =>
    have he : W 0 = fun _ => 1 := funext W_zero
    simp only [Nat.zero_sub,he,sub_self]
    exact hasDerivAt_const _ _
  | succ n =>
    convert dW n t using 1
    simp [W,sum_range_succ]

lemma rate_lim (r c : ℕ) : Tendsto (rate r c) atTop (𝓝 0) := by
  by_cases h : r ≤ c
  · unfold rate; simpa only [if_pos h] using p_lim (c-r)
  · unfold rate; simp only [if_neg h];exact tendsto_const_nhds

lemma rate_start {r : ℕ} (c : ℕ) :
    rate r c 0 = if c = r then 1 else 0 := by
  simp only [rate,p_init]
  split_ifs <;> first | rfl | omega

variable {ι : Type} [Fintype ι] [DecidableEq ι]
def kernel (i : ι) (r : ℕ) (j : ι) : ℕ → ℝ → ℝ := if j = i then rateDiff r else W
def J (i : ι) (r : ℕ) (x : ι → ℕ) (t : ℝ) := ∏ j, kernel i r j (x j) t

lemma J_eq (i : ι) (r : ℕ) (x : ι → ℕ) (t : ℝ) :
    J i r x t = (∏ j ∈ univ.erase i, W (x j) t) * rateDiff r (x i) t := by
  unfold J
  rw [← prod_erase_mul _ _ (mem_univ i)]
  congr 1
  · exact prod_congr rfl fun j hj => by simp [kernel,(mem_erase.mp hj).1]
  · simp [kernel]

lemma J_lim (i : ι) (r : ℕ) (x : ι → ℕ) : Tendsto (J i r x) atTop (𝓝 0) := by
  have hp := tendsto_finset_prod (univ.erase i) (fun j _ => W_lim (x j))
  have h := hp.mul ((rate_lim r (x i)).sub (rate_lim r (x i - 1)))
  have e : J i r x = fun t => (∏ j ∈ univ.erase i, W (x j) t) * rateDiff r (x i) t :=
    funext (J_eq i r x)
  rw [e]
  simpa only [sub_self,mul_zero] using h

lemma J_start (i : ι) (r : ℕ) (x : ι → ℕ) (h : 1 < #(live x)) :
    J i r x 0 = 0 := by
  have he : ∃ j ∈ live x, j ≠ i := by
    by_contra! e
    exact h.not_ge (card_le_one.mpr fun a ha b hb => (e _ ha).trans (e _ hb).symm)
  obtain ⟨j,hj,hn⟩ := he
  rw [J_eq,prod_eq_zero (mem_erase.mpr ⟨hn,mem_univ j⟩)
    (W_init (live_iff.mp hj)),zero_mul]

lemma J_deriv (i : ι) {r : ℕ} (hr : 0 < r) (x : ι → ℕ) (t : ℝ) :
    HasDerivAt (J i r x) ((∑ j ∈ live x, J i r (trim x j) t) -
      #(live x) * J i r x t) t := by
  let f (j : ι) := kernel i r j (x j)
  let d (j : ι) := kernel i r j (x j-1) t - f j t
  have h (j) (_ : j ∈ (univ:Finset ι)) : HasDerivAt (f j) (d j) t := by
    have e : Flow (kernel i r j) := by unfold kernel;split;exact diff_flow hr;exact W_flow
    exact e (x j) t
  have hh := HasDerivAt.finset_prod h
  rw [show J i r x = ∏ j, f j by ext; simp [J,Finset.prod_apply,f]]
  convert hh using 1
  rw [← nsmul_eq_mul,← sum_const,← sum_sub_distrib,live,sum_filter]
  refine sum_congr rfl fun j _ => ?_
  split
  · have he : J i r (trim x j) t =
        (∏ a ∈ univ.erase j, f a t)*kernel i r j (x j-1) t := by
      unfold J
      rw [← prod_erase_mul _ _ (mem_univ j)]
      congr 1
      · exact prod_congr rfl fun a ha => by simp [f,trim,(mem_erase.mp ha).1]
      · simp [trim]
    rw [he,smul_eq_mul,show (∏ a, f a) t = ∏ a, f a t by simp [Finset.prod_apply],
      ← prod_erase_mul _ (fun a => f a t) (mem_univ j)]
    unfold d;ring
  next h0 =>
    have hz : x j = 0 := by omega
    simp [d,f,hz]

lemma stop_total (i : ι) {r : ℕ} (hr : 0 < r) (x : ι → ℕ) (h : #(live x) ≤ 1) :
    Total (J i r x) (mark i r x) := by
  by_cases hx : x i = 0
  · refine ⟨fun _ => 0,rfl,?_,?_⟩
    · simp only [mark,hx,if_neg hr.ne]
      exact tendsto_const_nhds
    · intro t
      rw [J_eq];simp only [rateDiff,hx,Nat.zero_sub,sub_self,mul_zero]
      exact hasDerivAt_const _ _
  have hz (j) (hj : j ∈ univ.erase i) : x j = 0 := by
    by_contra e
    exact (mem_erase.mp hj).1 (card_le_one.mp h j
      (live_iff.mpr (Nat.pos_of_ne_zero e)) i (live_iff.mpr (Nat.pos_of_ne_zero hx)))
  refine ⟨fun t => mark i r x - rate r (x i) t,by simp only [rate_start,mark,sub_self],?_,?_⟩
  · simpa using (tendsto_const_nhds (x := mark i r x)).sub (rate_lim r (x i))
  · intro t
    have he : (∏ j ∈ univ.erase i, W (x j) t) = 1 :=
      prod_eq_one fun j hj => by rw [hz j hj,W_zero]
    rw [J_eq,he,one_mul,rateDiff]
    simpa only [neg_sub] using (rate_flow hr (x i) t).const_sub (mark i r x)

lemma total_sum {α : Type} (s : Finset α) (f : α → ℝ → ℝ) (v : α → ℝ)
    (h : ∀ j ∈ s, Total (f j) (v j)) :
    Total (fun t => ∑ j ∈ s, f j t) (∑ j ∈ s, v j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact ⟨fun _ => 0,rfl,tendsto_const_nhds,fun t => hasDerivAt_const _ _⟩
  | @insert i s hi ih =>
    obtain ⟨A,hA,lA,dA⟩ := h i (mem_insert_self _ _)
    obtain ⟨B,hB,lB,dB⟩ := ih (fun j hj => h _ (mem_insert_of_mem hj))
    simp only [sum_insert hi]
    exact ⟨fun t => A t+B t,by simp [hA,hB],lA.add lB,fun t => (dA t).add (dB t)⟩

/-- Uniform deletion recurrence implies the analytic representation, by
induction on the available number of deletions. -/
theorem representation (i : ι) {r : ℕ} (hr : 0 < r) (k : ℕ) (x : ι → ℕ)
    (hk : mass x ≤ k) : Total (J i r x) (Z i r k x) := by
  induction k generalizing x with
  | zero =>
    exact stop_total i hr x ((count_le_mass x).trans (by omega))
  | succ k ih =>
    by_cases h : #(live x) ≤ 1
    · rw [Z,run_stop _ _ _ h]; exact stop_total i hr x h
    have h1 : 1 < #(live x) := by omega
    have hp : (#(live x):ℝ) ≠ 0 := by exact_mod_cast (show #(live x) ≠ 0 by omega)
    obtain ⟨A,hA,lA,dA⟩ := total_sum (live x) (fun j => J i r (trim x j))
      (fun j => Z i r k (trim x j)) (fun j hj =>
      ih _ (by have := trim_mass x hj;omega))
    rw [Z,run,if_neg h]
    refine ⟨fun t => (A t - J i r x t) / #(live x),by simp [hA,J_start i r x h1],?_,?_⟩
    · simpa only [sub_zero,Z] using (lA.sub (J_lim i r x)).div_const (#(live x):ℝ)
    · intro t
      convert ((dA t).sub (J_deriv i hr x t)).div_const (#(live x):ℝ) using 1
      field_simp

#print axioms representation
end Spider
