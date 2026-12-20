import Research.Summation
open Finset Filter Topology Real
noncomputable section
namespace Plane.Cloud
variable {ι : Type} [Fintype ι] (P : Cloud ι) {T y Y : ℝ}
open Sieve
open Classical

lemma area_nn : 0 ≤ P.area := sum_nonneg fun i _ => sum_nonneg fun j _ =>
  mul_nonneg (mul_nonneg (P.wp i).le (P.wp j).le) (abs_nonneg _)

lemma area_pos (n : 2 ≤ Fintype.card ι) : 0 < P.area := by
  obtain ⟨i,_,j,_,e⟩ := one_lt_card.mp (show 1 < #(univ : Finset ι) by rw [card_univ]; exact n)
  have g (i j) : 0 ≤ P.w i*P.w j*|P.x i-P.x j| :=
    mul_nonneg (mul_nonneg (P.wp i).le (P.wp j).le) (abs_nonneg _)
  exact sum_pos' (fun i _ => sum_nonneg fun j _ => g i j) ⟨i,mem_univ _,
    sum_pos' (fun j _ => g i j) ⟨j,mem_univ _,mul_pos (mul_pos (P.wp i) (P.wp j))
      (abs_pos.mpr (sub_ne_zero.mpr (P.inj.ne e)))⟩⟩

lemma cost_lower (ha : 0 < P.area) (ht : 0 < T) :
    (Fintype.card ι:ℝ) - P.area/T ≤ P.cost T 0 := by
  have e : P.area = ∑ i, P.w i * P.r (P.x i) := by
    unfold area r
    simp only [mul_sum,mul_assoc]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [abs_sub_comm]
  rw [e,div_eq_mul_inv,sum_mul]
  conv_lhs => lhs; rw [show (Fintype.card ι:ℝ) = ∑ _i : ι, (1:ℝ) by simp]
  rw [← sum_sub_distrib]
  refine sum_le_sum fun i _ => le_trans ?_ (le_max_right _ _)
  have h : cut (P.b i) (P.height T i) ≤ P.w i*P.r (P.x i)*T⁻¹ := by
    have h0 := (P.pos ha).2 (P.x i)
    have e1 : P.w i * P.r (P.x i) * T⁻¹ = (P.b i:ℝ)/P.height T i := by
      unfold w height; field_simp
    rw [e1,cut]
    split
    · exact le_rfl
    · exact (one_le_div (P.ht_pos ha ht _)).mpr (by linarith)
  rw [show cut (P.b i) 0 = 1 from if_neg (not_lt_of_ge (Nat.cast_nonneg _))]
  linarith

theorem cubic_lower :
    (Fintype.card ι:ℝ)^3 ≤ (27*41/3200)*π^2*P.area +
      589824*P.W*(Fintype.card ι:ℝ) + 1 := by
  let N : ℝ := Fintype.card ι
  have e0 : 0 ≤ N := by unfold N; positivity
  by_cases n : 2 ≤ Fintype.card ι
  case neg =>
    have e : (Fintype.card ι:ℝ)^3 ≤ 1 := by
      have e : Fintype.card ι = 0 ∨ Fintype.card ι = 1 := by omega
      rcases e with h|h <;> norm_num [h]
    have a := P.area_nn
    have b := P.wn
    linarith [mul_nonneg (sq_nonneg π) a,mul_nonneg b (Nat.cast_nonneg (α:=ℝ) (Fintype.card ι))]
  have np : 0 < N := by unfold N; exact_mod_cast (show 0 < Fintype.card ι by omega)
  let T := 3*P.area/(2*N)
  have ha := P.area_pos n
  have ht : 0 < T := by unfold T; positivity
  have te : T*(2*N) = 3*P.area := div_mul_cancel₀ _ (by positivity)
  let H := ⌊3*P.W/N⌋₊
  have w := P.wn
  have hr : P.relevant T (Icc 1 H) := by
    intro i hi
    refine mem_Icc.mpr ⟨P.hb _,Nat.le_floor ?_⟩
    apply hi.le.trans
    have hr := (P.pos ha).2 (P.x i)
    apply (div_le_div_iff₀ hr np).mpr
    linarith [P.basic (P.x i)]
  have g := P.polar_count ha ht _ (fun _ h => (mem_Icc.mp h).1) hr
  rw [Nat.card_Icc,Nat.add_sub_cancel] at g
  have e1 : P.area/T = 2*N/3 := by apply (div_eq_iff ht.ne').mpr; linarith
  have e := P.cost_lower ha ht
  rw [e1] at e
  change N - _ ≤ _ at e
  have a : (H:ℝ)*N ≤ 3*P.W := (le_div_iff₀ np).mp (Nat.floor_le (by positivity))
  have g1 : 2*P.area*(N/3-65536*H) ≤ 41/400*(π^2*T^2) :=
    le_trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) g
  change N^3 ≤ _ * _ * P.area + 589824*P.W*N + 1
  apply le_of_mul_le_mul_left _ ha
  have e2 : π^2*(T*(2*N))^2 = π^2*(3*P.area)^2 := by rw [te]
  linarith only [e2,mul_le_mul_of_nonneg_right g1 (sq_nonneg N),
    mul_le_mul_of_nonneg_right a (mul_pos ha np).le,ha]

#print axioms cubic_lower
end Plane.Cloud
