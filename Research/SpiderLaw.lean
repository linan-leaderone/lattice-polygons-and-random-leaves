import Research.PathLaw
import Research.LastArm
open Finset Filter Topology
noncomputable section
namespace Spider


/-- Joint law of final arm i and final distance j. For j=0 these events partition
the event of survival of the unique common vertex. -/
def win {m : ℕ} (L : ℕ) (i : Fin m) (j : ℕ) :=
  run (fun y => ∑ r ∈ Icc 1 L, mark i r y * coin r j) (m*L) (fun _ => L)

lemma mixture {m : ℕ} (L : ℕ) (i : Fin m) (j : ℕ) :
    win L i j = ∑ r ∈ Icc 1 L, Z i r (m*L) (fun _ => L) * coin r j := by
  unfold win
  rw [run_sum _ (fun r y => mark i r y * coin r j)]
  exact sum_congr rfl (fun r _ => run_scale (mark i r) (coin r j) _ _)

lemma win_nn {m : ℕ} (L : ℕ) (i : Fin m) (j : ℕ) : 0 ≤ win L i j := by
  rw [mixture]
  exact sum_nonneg (fun _ _ => mul_nonneg (z_nn ..) (coin_nn ..))

lemma mass_eq (m L : ℕ) : mass (fun _ : Fin m => L) = m * L := by simp [mass]

lemma win_sum {m L : ℕ} (hm : 0 < m) (hL : 0 < L) :
    ∑ i : Fin m, ∑ j ∈ range (L+1), win L i j = 1 := by
  let x : Fin m → ℕ := fun _ => L
  have he : mass x = m*L := mass_eq _ _
  refine Eq.trans ?_ (normalize (L:=L) (m*L) x (by rw [he]; positivity) (fun _ => le_rfl) he.le)
  refine sum_congr rfl fun i _ => ?_
  simp_rw [mixture]
  rw [sum_comm]
  refine sum_congr rfl fun r hr => ?_
  rw [← mul_sum, coin_sum (mem_Icc.mp hr).2,mul_one]

lemma win_upper {u : ℕ} (hu : 10 ≤ u) (i : Fin (u^4)) (j : ℕ) :
    win (u^12) i j ≤ 2/(u:ℝ)^9 * (if j = 0 then 1 else 2) := by
  rw [mixture]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (col_pos (u^12) j) (by positivity))
  rw [mul_sum]
  exact sum_le_sum fun r hr => mul_le_mul_of_nonneg_right
    (last_bound hu (Fintype.card_fin _) i (mem_Icc.mp hr).1 (mem_Icc.mp hr).2 _
      (mass_eq _ _).le) (coin_nn _ _)

lemma win_cap {u : ℕ} (hu : 10 ≤ u) (i : Fin (u^4)) (j : ℕ) :
    win (u^12) i j ≤ 4/(u:ℝ)^9 := by
  have h := win_upper hu i j
  rw [show (4:ℝ)/(u:ℝ)^9 = 2/(u:ℝ)^9*2 by ring]
  exact h.trans (mul_le_mul_of_nonneg_left (by split <;> norm_num) (by positivity))

def hub (m L : ℕ) := ∑ i : Fin m, win L i 0
def spiderCollision (m L : ℕ) := (hub m L)^2 + ∑ i : Fin m, ∑ j ∈ Icc 1 L, (win L i j)^2

lemma hub_cap {u : ℕ} (hu : 10 ≤ u) : hub (u^4) (u^12) ≤ 2/(u:ℝ)^5 := by
  have up : 0 < u := by omega
  unfold hub
  calc
    _ ≤ ∑ _i : Fin (u^4), 2/(u:ℝ)^9 := sum_le_sum (fun i _ => by simpa using win_upper hu i 0)
    _ = _ := by simp; field_simp; ring

lemma spider_upper {u : ℕ} (hu : 10 ≤ u) :
    spiderCollision (u^4) (u^12) ≤ 4/(u:ℝ)^10 + 4/(u:ℝ)^9 := by
  have up : 0 < u := by omega
  apply add_le_add
  · have hh : 0 ≤ hub (u^4) (u^12) := sum_nonneg fun _ _ => win_nn ..
    calc
      _ ≤ (2/(u:ℝ)^5)^2 := by gcongr; exact hub_cap hu
      _ = _ := by field_simp; ring
  · conv_rhs => rw [← mul_one (4/(u:ℝ)^9),← win_sum (m:=u^4) (L:=u^12) (by positivity) (by positivity),mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_sum]
    refine le_trans (sum_le_sum fun j _ => ?_) (sum_le_sum_of_subset_of_nonneg
      (show Icc 1 (u^12) ⊆ range (u^12+1) by intro r hr; simp at *; omega)
      (fun j _ _ => mul_nonneg (by positivity) (win_nn _ _ _)))
    rw [sq]
    exact mul_le_mul_of_nonneg_right (win_cap hu i j) (win_nn ..)

/-- Strict reverse inequality at threshold 1 on trees of exactly equal order. -/
theorem counterexample {u : ℕ} (hu : 10 ≤ u) :
    2 < u^4 ∧ u^4 * u^12 = u^16 ∧
    spiderCollision (u^4) (u^12) < pathCollision (u^16) := by
  have up : 0 < u := by omega
  have h : (10:ℝ) ≤ u := by exact_mod_cast hu
  refine ⟨lt_of_lt_of_le (show 2 < 10^4 by decide) (Nat.pow_le_pow_left hu _),
    (pow_add u 4 12).symm, lt_of_le_of_lt (spider_upper hu) (lt_of_lt_of_le ?_ (path_lo up))⟩
  have hp : 0 < (u:ℝ) := by positivity
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ (u:ℝ)^10 by positivity)
  rw [add_mul,show (4:ℝ)/(u:ℝ)^10 * (u:ℝ)^10 = 4 by field_simp,
      show (4:ℝ)/(u:ℝ)^9 * (u:ℝ)^10 = 4*u by field_simp; ring,
      show 1/(2*(u:ℝ)^8) * (u:ℝ)^10 = (u:ℝ)^2/2 by field_simp; ring]
  nlinarith

theorem explicit_counterexample :
    spiderCollision (10^4) (10^12) < pathCollision (10^16) :=
  (counterexample (u:=10) le_rfl).2.2
#print axioms counterexample
#print axioms explicit_counterexample
end Spider
