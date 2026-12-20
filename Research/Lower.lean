import Research.Halves
import Research.Sharp
import Mathlib.Data.Real.Pi.Bounds
open Finset Filter Topology
noncomputable section
namespace Plane
variable {ι : Type} [Fintype ι]
open Classical Real

def constantA : ℝ := 1107/200*π^2

lemma cpos : 0 < constantA := by unfold constantA; positivity

lemma Polygon.ordinary_estimate (P : Polygon ι) {n : ℕ} (hn : Fintype.card ι = n)
    (hp : 0 < P.twice) (hg : ∀ i, Grid (P.edge i)) :
    (n:ℝ)^3 ≤ constantA*(P.twice/2)+2359296*P.Y*n+12*(n:ℝ)^2+8 := by
  let s := P.partSet 1
  let t := P.partSet (-1)
  have dis : Disjoint s t := by
    apply disjoint_left.mpr
    intro i hi hj
    linarith [(mem_filter.mp hi).2.2.2,(mem_filter.mp hj).2.2.2]
  have c : #(s ∪ t) = #s+#t := card_union_of_disjoint dis
  have h : #s+#t ≤ n := by rw [← c,← hn]; exact card_le_univ _
  have h1 : n ≤ #s+#t+4 := by
    have g := P.thin_axes hp
    have sub : (univ : Finset ι) ⊆ (s ∪ t) ∪
        (univ.filter fun i => (P.edge i).1 = 0 ∨ (P.edge i).2 = 0) := by
      intro i hi
      by_cases e : (P.edge i).1 = 0 ∨ (P.edge i).2 = 0
      · exact mem_union_right _ (mem_filter.mpr ⟨hi,e⟩)
      push_neg at e
      apply mem_union_left
      rw [mem_union]
      by_cases v : 0 ≤ (P.edge i).2
      · exact Or.inl (mem_filter.mpr ⟨hi,e.1,e.2,if_pos v⟩)
      exact Or.inr (mem_filter.mpr ⟨hi,e.1,e.2,if_neg v⟩)
    have e := (card_le_card sub).trans (card_union_le _ _)
    rw [card_univ,hn,c] at e
    omega
  have hw : (∑ i ∈ s, P.rowCost i) + (∑ i ∈ t, P.rowCost i) ≤ 4*P.twice := by
    rw [← sum_union dis,← P.kernel_area hp]
    exact sum_le_univ_sum_of_nonneg P.row_nn
  have h' : (#s:ℝ)+#t ≤ n := by exact_mod_cast h
  have h1' : (n:ℝ) ≤ (#s:ℝ)+#t+4 := by exact_mod_cast h1
  have g : (n:ℝ)^3 ≤ ((#s:ℝ)+#t)^3 +12*(n:ℝ)^2 := by
    let u : ℝ := (#s:ℝ)+#t
    have b : 0 ≤ u := by unfold u; positivity
    have h2 : (n:ℝ)^2 + n*u + u^2 ≤ 3*(n:ℝ)^2 := by
      have : u ≤ n := h'
      nlinarith
    have h3 := mul_le_mul (show (n:ℝ)-u ≤ 4 by unfold u;linarith) h2 (by positivity) (by norm_num)
    unfold u at h3;linarith only [h3]
  have a := P.count_part hp hg 1
  have b := P.count_part hp hg (-1)
  have d := mul_nonneg (sq_nonneg ((#s:ℝ)-#t)) (show 0 ≤ (#s:ℝ)+#t by positivity)
  have w := mul_le_mul_of_nonneg_left hw (sq_nonneg π)
  have y := mul_le_mul_of_nonneg_left h' P.Ynn
  unfold s t at *
  unfold constantA
  linarith only [a,b,d,w,y,g]

lemma ordinary_norm {R n : ℕ} (hr : 0 < R) (hn : 24*R^2 ≤ n) :
    (1-3000000/(R:ℝ))/constantA ≤ normArea false n := by
  have hn1 : R ≤ n := by nlinarith
  have hn2 : 3 ≤ n := by nlinarith
  have n0 : 0 < n := by omega
  have r0 : 0 < (R:ℝ) := by positivity
  have e : 24*(R:ℝ)^2 ≤ n := by exact_mod_cast hn
  have h : (R:ℝ) ≤ n := by exact_mod_cast hn1
  have g : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from n0)
  have ca : 1 ≤ constantA := by
    unfold constantA
    nlinarith [Real.pi_gt_d2]
  apply (le_div_iff₀ (by positivity : 0 < (n:ℝ)^3)).mpr
  apply le_min hn2
  intro a ha
  rw [div_mul_eq_mul_div,div_le_iff₀ cpos]
  by_cases hx : (n:ℝ)^3 ≤ a
  · have h' : 1-3000000/(R:ℝ) ≤ 1 := sub_le_self _ (by positivity)
    have ha' : 0 ≤ a := (show 0 ≤ (n:ℝ)^3 by positivity).trans hx
    exact (mul_le_of_le_one_left (by positivity) h').trans
      (hx.trans (le_mul_of_one_le_right ha' ca))
  have ha0 := pos_values false hn2 a ha
  obtain ⟨κ,inst,Q,hq,qg,_,eq⟩ := ha
  have hQ : Q.Model false (2*a) := ⟨by linarith,qg,fun h => by contradiction⟩
  obtain ⟨P,hP,yp,yx,xy⟩ := Q.small_width hQ (by positivity)
  have h0 : 0 < P.twice := by rw [hP.area]; positivity
  have yb : P.Y*R ≤ (n:ℝ)^2 := by
    apply le_of_sq_le_sq _ (by positivity)
    have y : P.Y^2 ≤ 24*(n:ℝ)^3 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right y (sq_nonneg (R:ℝ)),
      mul_le_mul_of_nonneg_right e (show 0 ≤ (n:ℝ)^3 by positivity)]
  have hh := P.ordinary_estimate hq h0 hP.edge_grid
  rw [hP.area] at hh
  rw [sub_mul,one_mul,div_mul_eq_mul_div,sub_le_comm,le_div_iff₀ r0]
  linarith only [mul_le_mul_of_nonneg_right hh r0.le,
    mul_le_mul_of_nonneg_right yb (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_right h (sq_nonneg (n:ℝ)),
    h,show (n:ℝ) ≤ (n:ℝ)^3 by nlinarith [mul_le_mul_of_nonneg_right g (sq_nonneg (n:ℝ))],
    show 0 < (n:ℝ)^3 by positivity]

theorem ordinary_sharp : 200/(1107*π^2) ≤ bottom false := by
  have t : Tendsto (fun R : ℕ => 3000000/(R:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have u := ((tendsto_const_nhds (x:=(1:ℝ))).sub t).div_const constantA
  rw [sub_zero,show 1/constantA = 200/(1107*π^2) by unfold constantA;ring] at u
  apply le_of_tendsto u
  filter_upwards [eventually_ge_atTop 1] with R hr
  apply le_bottom
  filter_upwards [eventually_ge_atTop (24*R^2)] with n hn
  exact ordinary_norm hr hn

theorem ratio_upper :
    bottom true / bottom false ≤ 41*π^2/250 ∧ 41*π^2/250 < 1619/1000 := by
  have h : 0 < 200/(1107*π^2) := by positivity
  constructor
  · apply le_trans (div_le_div₀ (by norm_num) Strip.improved.2.le h ordinary_sharp)
    apply le_of_eq
    field_simp; ring
  · nlinarith [Real.pi_lt_d4,Real.pi_pos]
#print axioms ordinary_sharp
#print axioms ratio_upper
end Plane
