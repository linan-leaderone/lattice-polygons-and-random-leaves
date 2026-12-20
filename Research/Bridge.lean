import Research.Chord
open Finset Filter Topology Real
noncomputable section
namespace Plane.Cloud
variable {ι : Type} [Fintype ι] (P : Cloud ι)

def Link (s t d : ℝ) : Prop := ∀ θ c : ℝ, P.pot t (θ+c*d)-P.pot s θ ≤ c^2*d

lemma Link.append {P : Cloud ι} {s t u a b : ℝ} (h : P.Link s t a) (g : P.Link t u b) :
    P.Link s u (a+b) := by
  intro θ c
  rw [mul_add,← add_assoc]
  linarith [h θ c,g (θ+c*a) c]

lemma link_step {s t d : ℝ} (h : s ≤ t) (hd : 0 ≤ d)
    (e : d*P.r s*P.r t ≤ t-s) (hs : 0 < P.r s) : P.Link s t d := by
  intro θ c
  rcases h.eq_or_lt with he|he
  · subst t
    have : d = 0 := le_antisymm (by
      apply le_of_mul_le_mul_right _ (mul_pos hs hs)
      linarith) hd
    simp [this]
  have h1 := arc_le θ (θ+c*d) (P.r s) (P.r t) (P.W*(t-s)) hs.le (P.rn t)
  apply le_of_mul_le_mul_right _ (sub_pos.mpr he)
  unfold pot
  linarith only [h1,P.sweep s t h, mul_le_mul_of_nonneg_left e (mul_nonneg (sq_nonneg c) hd)]

lemma caps {s t d z : ℝ} (h : P.Link s t d) (hd : 0 ≤ d) (hz : 0 < z)
    (l : z*P.W*P.r s ≤ 1) (r : z*P.W*P.r t ≤ 1) :
    2*P.area*(d+2*z) ≤ π^2 := by
  have g : 0 < d+2*z := by linarith
  let c := π/(d+2*z)
  have hc : c*(d+2*z) = π := div_mul_cancel₀ _ g.ne'
  have a : 2*P.W*P.r s*(1-cos (c*z)) ≤ c^2*z := by
    have e : 1-(c*z)^2/2 ≤ cos (c*z) := one_sub_sq_div_two_le_cos
    linarith only [mul_le_mul_of_nonneg_left e (mul_nonneg P.wn (P.rn s)),
      mul_le_mul_of_nonneg_left l (mul_nonneg (sq_nonneg c) hz.le)]
  have b : 2*P.W*P.r t*(1+cos (c*z+c*d)) ≤ c^2*z := by
    rw [show c*z+c*d = π-c*z by linarith,cos_pi_sub]
    have e : 1-(c*z)^2/2 ≤ cos (c*z) := one_sub_sq_div_two_le_cos
    linarith only [mul_le_mul_of_nonneg_left e (mul_nonneg P.wn (P.rn t)),
      mul_le_mul_of_nonneg_left r (mul_nonneg (sq_nonneg c) hz.le)]
  have u := h (c*z) c
  unfold pot at u
  have main : 2*P.area ≤ c^2*(d+2*z) := by
    linarith only [a,b,u,(P.endpoints s).1,(P.endpoints t).2]
  exact (mul_le_mul_of_nonneg_right main g.le).trans_eq (by rw [← hc]; ring)
end Plane.Cloud
