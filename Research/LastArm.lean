import Research.Flow
import Research.PoissonTail
open Finset Filter Topology
noncomputable section
namespace Spider

def G (n L : ℕ) (t : ℝ) := (W L t)^n
def g (n L : ℕ) (t : ℝ) := (n:ℝ) * (W L t)^(n-1) * p (L-1) t
def B (n L : ℕ) (t : ℝ) :=
  G n L t - (n:ℝ)/(n+1:ℝ)*G (n+1) L t

lemma dG (n L : ℕ) (hL : 0 < L) (t : ℝ) : HasDerivAt (G n L) (g n L t) t := by
  obtain _|l := L
  · omega
  exact (dW l t).pow n

lemma g_nn (n L : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ g n L t :=
  mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (W_box _ ht).1 _)) (p_nn _ ht)

lemma dB (n L : ℕ) (hL : 0 < L) (t : ℝ) :
    HasDerivAt (B n L) ((1-W L t)*g n L t) t := by
  convert (dG n L hL t).sub ((dG (n+1) L hL t).const_mul ((n:ℝ)/(n+1:ℝ))) using 1
  cases n with
  | zero => simp [g]
  | succ n =>
    simp only [g,Nat.succ_sub_one,Nat.cast_add,Nat.cast_one]
    rw [pow_succ (W L t) n]
    field_simp
    ring

lemma G_lim (n L : ℕ) : Tendsto (G n L) atTop (𝓝 1) := by
  simpa only [one_pow] using (W_lim L).pow n

lemma B_lim (n L : ℕ) : Tendsto (B n L) atTop (𝓝 (1/((n:ℝ)+1))) := by
  have h := (G_lim n L).sub ((G_lim (n+1) L).const_mul ((n:ℝ)/(n+1:ℝ)))
  rw [show 1 - (n:ℝ)/(n+1:ℝ)*1 = 1/(n+1:ℝ) by field_simp] at h
  exact h

variable {ι : Type} [Fintype ι] [DecidableEq ι]
lemma equal_arms (i : ι) {r n L k : ℕ} (hr : 0 < r) (hr' : r ≤ L)
    (hn : 0 < n) (hc : Fintype.card ι = n+1)
    (hk : mass (fun _ : ι => L) ≤ k) :
    Total (fun t => p (L-r) t * g n L t) (Z i r k (fun _ => L)) := by
  obtain ⟨A,hA,lA,dA⟩ := representation i hr k (fun _ => L) hk
  have hL : 0 < L := hr.trans_le hr'
  have h0 : G n L 0 = 0 := by rw [G,W_init hL,zero_pow hn.ne']
  refine ⟨fun t => A t + rate r L t * G n L t,by simp [hA,h0],?_,?_⟩
  · simpa using lA.add ((rate_lim r L).mul (G_lim n L))
  · intro t
    convert (dA t).add ((rate_flow hr L t).fun_mul (dG n L hL t)) using 1
    rw [J_eq,prod_const,card_erase_of_mem (mem_univ i),card_univ,hc,Nat.succ_sub_one,G,
      rateDiff,show rate r L t = p (L-r) t by simp [rate,hr']]
    ring

lemma estimate {k n L : ℕ} {z T a b : ℝ} (hn : 0 < n) (hL : 0 < L) (hT : 0 ≤ T)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hz : Total (fun t => p k t * g n L t) z)
    (h : ∀ t ≥ T, p k t ≤ a + b*(1-W L t)) :
    z ≤ G n L T + a + b*(1/((n:ℝ)+1)) := by
  obtain ⟨A,hA,lA,dA⟩ := hz
  have h0 : G n L 0 = 0 := by rw [G,W_init hL,zero_pow hn.ne']
  have h1 : A T ≤ G n L T := by
    have e := mono (fun t => (dG n L hL t).sub (dA t))
      (fun t ht => sub_nonneg.mpr (mul_le_of_le_one_left (g_nn _ _ ht) (p_le _ ht))) hT
    simp only [Pi.sub_apply,h0,hA,sub_self] at e
    exact sub_nonneg.mp e
  have htG : 0 ≤ G n L T := pow_nonneg (W_box _ hT).1 _
  have htB : 0 ≤ B n L T := by
    apply sub_nonneg.mpr
    have e : (n:ℝ)/(n+1:ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    apply le_trans (mul_le_of_le_one_left (show 0 ≤ G (n+1) L T from
      pow_nonneg (W_box _ hT).1 _) e)
    rw [G,G,pow_succ]
    exact mul_le_of_le_one_right htG (W_box _ hT).2
  have l := (((G_lim n L).const_mul a).add ((B_lim n L).const_mul b)).sub lA
  have h2 : -G n L T ≤ a*1 + b*(1/((n:ℝ)+1)) - z := by
    apply ge_of_tendsto l
    filter_upwards [eventually_ge_atTop T] with y hy
    have h3 := mono (fun t => (((dG n L hL t).const_mul a).add
      ((dB n L hL t).const_mul b)).sub (dA t))
      (fun t ht => by linarith [mul_le_mul_of_nonneg_right (h t ht) (g_nn n L (hT.trans ht))]) hy
    simp only [Pi.sub_apply,Pi.add_apply] at h3
    linarith [mul_nonneg ha htG,mul_nonneg hb htB]
  linarith

/-- Probability of a specified arm being last with exactly r vertices left. -/
theorem last_bound {u : ℕ} (hu : 10 ≤ u) (hc : Fintype.card ι = u^4)
    (i : ι) {r : ℕ} (hr : 0 < r) (hr' : r ≤ u^12) (k : ℕ)
    (hk : mass (fun _ : ι => u^12) ≤ k) :
    Z i r k (fun _ => u^12) ≤ 2/(u:ℝ)^9 := by
  have up : 0 < u := by omega
  have h1 : 1 < u^4 := one_lt_pow₀ (by omega) (by decide)
  have hn : 0 < u^4 - 1 := by omega
  have hcard : Fintype.card ι = u^4-1+1 := by omega
  have e := equal_arms i hr hr' hn hcard hk
  have h := estimate (k:=u^12-r) (T:=3*(u:ℝ)^12/4) (a:=3/(4*(u:ℝ)^9)) (b:=1/(u:ℝ)^5)
    hn (by positivity) (by positivity) (by positivity) (by positivity)
    e (fun t ht => late_bound hu (Nat.sub_lt (by positivity) hr) ht)
  have eq : ((↑(u^4-1 : ℕ) : ℝ)+1) = (u:ℝ)^4 := by
    exact_mod_cast (show u^4-1+1 = u^4 by omega)
  rw [eq] at h
  apply h.trans
  have ht : G (u^4-1) (u^12) (3*(u:ℝ)^12/4) ≤ 1/(4*(u:ℝ)^9) := early_bound hu
  calc
    _ ≤ 1/(4*(u:ℝ)^9) + 3/(4*(u:ℝ)^9) + (1/(u:ℝ)^5)*(1/(u:ℝ)^4) := by gcongr
    _ = _ := by field_simp; ring
#print axioms last_bound
end Spider
