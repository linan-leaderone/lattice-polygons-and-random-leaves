import Research.Threshold
open Finset Filter Topology
noncomputable section
namespace Spider


lemma near_nn (m L k : ℕ) : 0 ≤ spiderNear m L k :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (win_nn ..)
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split; exact win_nn ..; exact le_rfl)

lemma path_one (n : ℕ) : pathNear n 1 = pathCollision n := by
  apply sum_congr rfl
  intro j hj
  have e (b : ℕ) : j-b+(b-j) < 1 ↔ j = b := by omega
  simp [e,hj,sq]

lemma around_center {m : ℕ} (i : Fin m) (L : ℕ) : around L 1 i 0 = hub m L := by
  have e (a : Fin m) (b : ℕ) : dst i 0 a b < 1 ↔ 0 = b := by
    simp [dst]; omega
  simp [around,e,hub]

lemma around_pos {m : ℕ} (i : Fin m) (L j : ℕ) (hj : j ∈ Icc 1 L) :
    around L 1 i j = win L i j := by
  obtain ⟨h1,h2⟩ := mem_Icc.mp hj
  have e (a : Fin m) (b : ℕ) : dst i j a b < 1 ↔ i = a ∧ j = b := by
    unfold dst; by_cases h : i = a <;> simp [h] <;> omega
  have h' : j ∈ range (L+1) := mem_range.mpr (by omega)
  simp [around,e,ite_and,h']

lemma spider_one (m L : ℕ) : spiderNear m L 1 = spiderCollision m L := by
  have e : range (L+1) = insert 0 (Icc 1 L) := by ext; simp; omega
  unfold spiderNear spiderCollision
  simp only [e,sum_insert (by simp : 0 ∉ Icc 1 L),around_center,sum_add_distrib,← sum_mul]
  congr 1
  · exact (sq (hub m L)).symm
  · exact sum_congr rfl fun i _ => sum_congr rfl fun j hj => by rw [around_pos i L j hj,sq]

theorem reverse_tail {u : ℕ} (hu : 10 ≤ u) :
    1 - pathNear (u^16) 1 < 1 - spiderNear (u^4) (u^12) 1 := by
  rw [path_one,spider_one]
  exact sub_lt_sub_left (counterexample hu).2.2 1

theorem ratio_zero {k : ℕ} (hk : 0 < k) :
    Tendsto (fun u : ℕ => spiderNear (u^4) (u^12) k / pathNear (u^16) k) atTop (𝓝 0) := by
  have e (x : ℝ) : Tendsto (fun u : ℕ => x/(u:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h := (e (16*k)).add ((e (4*k)).pow 2 |>.const_mul 2)
  simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [eventually_ge_atTop 10] with u hu
    have up : 0 < u := by omega
    exact div_nonneg (near_nn ..) ((show 0 ≤ 1/(2*(u:ℝ)^8) by positivity).trans
      ((path_lo up).trans (pathNear_lo _ hk)))
  filter_upwards [eventually_ge_atTop 10] with u hu
  have up : 0 < u := by omega
  refine le_trans (div_le_div₀ (by positivity) (near_upper hu k)
    (by positivity) ((path_lo up).trans (pathNear_lo _ hk))) ?_
  change _ ≤ 16*(k:ℝ)/u + 2*(4*(k:ℝ)/u)^2
  rw [div_eq_mul_inv _ (1/_),one_div,inv_inv,add_mul]
  apply le_of_eq
  congr 1 <;> field_simp <;> ring
#print axioms reverse_tail
#print axioms ratio_zero
end Spider
