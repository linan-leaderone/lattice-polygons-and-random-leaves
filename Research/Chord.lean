import Research.Polar
open Finset Filter Topology Real
noncomputable section
namespace Plane.Cloud
variable {ι : Type} [Fintype ι] (P : Cloud ι)
lemma slope_step (s t x y : ℝ) (h : s ≤ t) :
    2*(|min x t-min y t|-|min x s-min y s|)*(t-s) ≤
      (t-s)^2-(|x-t|-|x-s|)*(|y-t|-|y-s|) := by
  have g (x : ℝ) : |x-t|-|x-s| = t-s-2*(min x t-min x s) := by
    have e (a b : ℝ) : |a-b| = a+b-2*min a b := by
      rcases le_total a b with e|e
      · rw [min_eq_left e,abs_of_nonpos (sub_nonpos.mpr e)];ring
      · rw [min_eq_right e,abs_of_nonneg (sub_nonneg.mpr e)];ring
    rw [e,e];ring
  have e (x : ℝ) : (-(t-s) ≤ |x-t|-|x-s|) ∧ (|x-t|-|x-s| ≤ t-s) := by
    have q := abs_sub_le x t s
    have w := abs_sub_le x s t
    rw [abs_of_nonneg (sub_nonneg.mpr h)] at q
    rw [abs_of_nonpos (sub_nonpos.mpr h)] at w
    constructor <;> linarith
  have b : 2*(|min x t-min y t|-|min x s-min y s|) ≤
      |(|x-t|-|x-s|)-(|y-t|-|y-s|)| := by
    apply le_trans (mul_le_mul_of_nonneg_left (le_abs_self _ |>.trans
      (abs_abs_sub_abs_le _ _)) (by norm_num : (0:ℝ) ≤ 2))
    rw [g,g,← abs_of_pos (by norm_num : (0:ℝ) < 2),← abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    rw [show t-s-2*(min x t-min x s)-(t-s-2*(min y t-min y s)) =
      -(2*(min x t-min y t-(min x s-min y s))) by ring,abs_neg]
  refine le_trans (mul_le_mul_of_nonneg_right b (sub_nonneg.mpr h)) ?_
  obtain ⟨x1,x2⟩ := e x
  obtain ⟨y1,y2⟩ := e y
  rw [abs_eq_max_neg,max_def];split
  · linarith only [mul_nonneg (sub_nonneg.mpr y2) (sub_nonneg.mpr x1)]
  · linarith only [mul_nonneg (sub_nonneg.mpr x2) (sub_nonneg.mpr y1)]

lemma sweep (s t : ℝ) (h : s ≤ t) :
    2*(P.part t-P.part s)*(t-s) ≤ P.W^2*(t-s)^2-(P.r t-P.r s)^2 := by
  let g i := |P.x i-t|-|P.x i-s|
  have er : P.r t-P.r s = ∑ i, P.w i*g i := by simp [r,g,mul_sub,sum_sub_distrib]
  have e (f : ι → ℝ) : (∑ i, f i)^2 = ∑ i, ∑ j, f i*f j := by
    simp only [sq,← mul_sum,← sum_mul]
  rw [er,W,e,e]
  unfold part
  simp only [← sum_sub_distrib,mul_sum,sum_mul]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  unfold g
  linarith only [mul_le_mul_of_nonneg_left (slope_step s t (P.x i) (P.x j) h)
    (mul_nonneg (P.wp i).le (P.wp j).le)]

lemma arc_le (a b u v z : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    -(u-v)^2 - z^2 - 2*z*(v*cos b-u*cos a) ≤ u*v*(b-a)^2 := by
  have e : 1-(b-a)^2/2 ≤ cos (b-a) := one_sub_sq_div_two_le_cos
  rw [cos_sub] at e
  linarith only [sq_nonneg (v*cos b-u*cos a+z),sq_nonneg (v*sin b-u*sin a),
    mul_le_mul_of_nonneg_left e (mul_nonneg hu hv),
    congrArg (fun x => u^2*x) (sin_sq_add_cos_sq a),
    congrArg (fun x => v^2*x) (sin_sq_add_cos_sq b)]

end Plane.Cloud
