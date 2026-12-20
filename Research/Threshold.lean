import Research.SpiderLaw
open Finset Filter Topology
noncomputable section
namespace Spider


/-- Retain the last arm label even at the hub. Its choice does not affect distance. -/
def dst {m : ℕ} (i : Fin m) (j : ℕ) (a : Fin m) (b : ℕ) :=
  if i = a then j-b+(b-j) else j+b

def around {m : ℕ} (L k : ℕ) (i : Fin m) (j : ℕ) :=
  ∑ a : Fin m, ∑ b ∈ range (L+1), if dst i j a b < k then win L a b else 0

def spiderNear (m L k : ℕ) :=
  ∑ i : Fin m, ∑ j ∈ range (L+1), win L i j * around L k i j

def pathNear (n k : ℕ) :=
  ∑ j ∈ range (n+1), coin n j * ∑ b ∈ range (n+1),
    if j-b+(b-j) < k then coin n b else 0

lemma pathNear_lo (n : ℕ) {k : ℕ} (hk : 0 < k) : pathCollision n ≤ pathNear n k := by
  refine sum_le_sum fun j hj => ?_
  rw [sq]
  apply mul_le_mul_of_nonneg_left _ (coin_nn ..)
  refine le_trans ?_ (single_le_sum (f:=fun b => if j-b+(b-j) < k then coin n b else 0)
    (fun b _ => by dsimp; split; exact coin_nn ..; exact le_rfl) hj)
  simp [hk]

def small (m L k : ℕ) := ∑ i : Fin m, ∑ j ∈ range (L+1), if j < k then win L i j else 0

lemma tiny (m L k : ℕ) : 0 ≤ small m L k :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split; exact win_nn ..; exact le_rfl

lemma small_upper {u : ℕ} (hu : 10 ≤ u) (k : ℕ) :
    small (u^4) (u^12) k ≤ 4*k/(u:ℝ)^5 := by
  have up : 0 < u := by omega
  unfold small
  calc
    _ ≤ ∑ _i : Fin (u^4), ∑ _j ∈ range k, (4:ℝ)/(u:ℝ)^9 := by
      refine sum_le_sum fun i _ => ?_
      rw [← sum_filter]
      exact (sum_le_sum fun j _ => win_cap hu i j).trans
        (sum_le_sum_of_subset_of_nonneg (fun j hj => mem_range.mpr (mem_filter.mp hj).2)
          (fun _ _ _ => by positivity))
    _ = _ := by simp; field_simp; ring

lemma band {u : ℕ} (hu : 10 ≤ u) (k j : ℕ) (i : Fin (u^4)) :
    ∑ b ∈ range (u^12+1), (if j-b+(b-j) < k then win (u^12) i b else 0) ≤
      8*k/(u:ℝ)^9 := by
  rw [← sum_filter]
  let s := (range (u^12+1)).filter (fun b => j-b+(b-j) < k)
  have h : s ⊆ Ico (j-k) (j+k) := by
    intro b hb
    have := (mem_filter.mp hb).2
    rw [mem_Ico]
    omega
  have hn : #s ≤ 2*k := (card_le_card h).trans (by rw [Nat.card_Ico]; omega)
  calc
    _ ≤ ∑ _b ∈ s, (4:ℝ)/(u:ℝ)^9 := sum_le_sum fun b _ => win_cap hu i b
    _ = (#s:ℝ)*(4/(u:ℝ)^9) := by simp
    _ ≤ (2*(k:ℝ))*(4/(u:ℝ)^9) := by gcongr; exact_mod_cast hn
    _ = _ := by ring

lemma around_upper {u : ℕ} (hu : 10 ≤ u) (k j : ℕ) (i : Fin (u^4)) :
    around (u^12) k i j ≤ 8*k/(u:ℝ)^9 +
      (if j < k then small (u^4) (u^12) k else 0) := by
  refine le_trans ?_ (add_le_add (band hu k j i) le_rfl)
  unfold around small
  let F := fun a : Fin (u^4) => ∑ b ∈ range (u^12+1),
    if j-b+(b-j) < k then win (u^12) a b else 0
  have he : F i = ∑ a : Fin (u^4), if i = a then F a else 0 := by simp
  change _ ≤ F i + _
  rw [he]
  have pull {α : Type} (s : Finset α) (f : α → ℝ) (p : Prop) [Decidable p] :
      (if p then ∑ a ∈ s, f a else 0) = ∑ a ∈ s, if p then f a else 0 := by
    by_cases hp : p <;> simp [hp]
  simp only [F,pull,← sum_add_distrib]
  refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
  have h := win_nn (u^12) a b
  unfold dst
  split_ifs <;> linarith

lemma near_upper {u : ℕ} (hu : 10 ≤ u) (k : ℕ) :
    spiderNear (u^4) (u^12) k ≤ 8*k/(u:ℝ)^9 + (4*k/(u:ℝ)^5)^2 := by
  have up : 0 < u := by omega
  have hs := win_sum (m:=u^4) (L:=u^12) (by positivity) (by positivity)
  let S := small (u^4) (u^12) k
  let A := 8*(k:ℝ)/(u:ℝ)^9
  have h : S^2 ≤ (4*k/(u:ℝ)^5)^2 := pow_le_pow_left₀ (tiny ..) (small_upper hu k) _
  refine le_trans ?_ (add_le_add le_rfl h)
  calc
    _ ≤ ∑ i : Fin (u^4), ∑ j ∈ range (u^12+1),
        win (u^12) i j * (A + (if j < k then S else 0)) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (around_upper hu k j i) (win_nn ..)
    _ = _ := by
      simp only [mul_add,sum_add_distrib,← sum_mul,mul_ite,mul_zero]
      rw [hs,one_mul,sq]
      congr 1
      unfold S small
      simp only [sum_mul,ite_mul,zero_mul]

theorem near_counterexample {u k : ℕ} (hk : 0 < k) (hu : 32*k ≤ u) :
    spiderNear (u^4) (u^12) k < pathNear (u^16) k := by
  have h : 10 ≤ u := by omega
  have up : 0 < u := by omega
  have h' : 32*(k:ℝ) ≤ u := by exact_mod_cast hu
  refine lt_of_le_of_lt (near_upper h k) (lt_of_lt_of_le ?_ ((path_lo up).trans (pathNear_lo _ hk)))
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ (u:ℝ)^10 by positivity)
  rw [add_mul,show (8:ℝ)*k/(u:ℝ)^9 * (u:ℝ)^10 = 8*k*u by field_simp; ring,
      show ((4:ℝ)*k/(u:ℝ)^5)^2 * (u:ℝ)^10 = 16*(k:ℝ)^2 by field_simp; ring,
      show 1/(2*(u:ℝ)^8) * (u:ℝ)^10 = (u:ℝ)^2/2 by field_simp; ring]
  nlinarith [show 0 < (u:ℝ)^2 by positivity, mul_le_mul_of_nonneg_right h' (show 0 ≤ (k:ℝ) by positivity),
    mul_le_mul_of_nonneg_right h' (show 0 ≤ (u:ℝ) by positivity)]
#print axioms near_counterexample
end Spider
