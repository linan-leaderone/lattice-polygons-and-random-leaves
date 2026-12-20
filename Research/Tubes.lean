import Research.Band
open Finset Filter Topology Real
noncomputable section
namespace Plane.Cloud
variable {ι : Type} [Fintype ι] (P : Cloud ι) {T y Y : ℝ}

def Tube (T y : ℝ) (b : P.Band T y) (d : ℝ) :=
  0 ≤ d ∧ P.Link b.l b.u d

lemma tube_init (ha : 0 < P.area) (ht : 0 < T) (hy : 0 < y) (b : P.Band T y) :
    ∃ d, P.Tube T y b d ∧ d*T^2 = b.width*y := by
  let d := (b.u-b.l)*y^2/T^2
  have hn : 0 ≤ d := div_nonneg (mul_nonneg (sub_nonneg.mpr b.ord) (sq_nonneg _)) (sq_nonneg _)
  refine ⟨d,⟨hn,P.link_step b.ord hn ?_ ((P.pos ha).2 _)⟩,?_⟩
  · have g := mul_le_mul b.lo b.hi (mul_nonneg hy.le (P.rn _)) ht.le
    unfold d
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left g (sub_nonneg.mpr b.ord)]
  · unfold d Band.width;rw [div_mul_cancel₀ _ (by positivity)];ring

lemma tube_step (ha : 0 < P.area) (ht : 0 < T) (hy : 0 < y) (h : y ≤ Y)
    (b : P.Band T y) (c : P.Band T Y) {d : ℝ} (g : P.Tube T Y c d) :
    ∃ z, P.Tube T y b z ∧
      z*T^2 - b.width*y = d*T^2-c.width*Y + (Y-y)*(b.width+c.width) := by
  have hY := hy.trans_le h
  obtain ⟨l,r,_⟩ := P.nest ha b c hy h
  have aux (s t i j) (e : s ≤ t) (fi : 0 < i) (fj : 0 < j) (a : i*P.r s ≤ T) (f : j*P.r t ≤ T) :
      0 ≤ (t-s)*i*j/T^2 ∧ P.Link s t ((t-s)*i*j/T^2) := by
    have hn : 0 ≤ (t-s)*i*j/T^2 := by have := sub_nonneg.mpr e; positivity
    refine ⟨hn,P.link_step e hn ?_ ((P.pos ha).2 _)⟩
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (mul_le_mul a f
      (mul_nonneg fj.le (P.rn _)) ht.le) (sub_nonneg.mpr e)]
  obtain ⟨n1,h1⟩ := aux _ _ _ _ l hy hY b.lo c.lo
  obtain ⟨n2,h2⟩ := aux _ _ _ _ r hY hy c.hi b.hi
  refine ⟨_,⟨add_nonneg (add_nonneg n1 g.1) n2,(h1.append g.2).append h2⟩,?_⟩
  rw [add_mul,add_mul,div_mul_cancel₀ _ (by positivity),div_mul_cancel₀ _ (by positivity)]
  unfold Band.width; ring

lemma tube_end (ha : 0 < P.area) (ht : 0 < T) (hy : 0 < y)
    (b : P.Band T y) {d : ℝ} (g : P.Tube T y b d) :
    2*P.area*(d*T^2+b.width*y) ≤ π^2*T^2 := by
  have hw := (P.pos ha).1
  let z := y/(P.W*T)
  have hz : 0 < z := by unfold z; positivity
  have eq : z*P.W*T = y := by unfold z;field_simp;ring
  have aux (s) (h : y*P.r s ≤ T) : z*P.W*P.r s ≤ 1 := by
    apply le_of_mul_le_mul_right _ ht
    linarith only [h,congrArg (fun x => x*P.r s) eq]
  have h := P.caps g.2 g.1 hz (aux _ b.lo) (aux _ b.hi)
  have e : b.width*y ≤ 2*z*T^2 := by
    apply le_of_mul_le_mul_left _ hw
    linarith only [mul_le_mul_of_nonneg_right (b.bound hy) hy.le,
      congrArg (fun x => T*x) eq]
  linarith only [mul_le_mul_of_nonneg_left e ha.le,mul_le_mul_of_nonneg_right h (sq_nonneg T)]
end Plane.Cloud
