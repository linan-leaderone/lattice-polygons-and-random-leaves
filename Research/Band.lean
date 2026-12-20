import Research.Bridge
open Finset Filter Topology Real
noncomputable section
namespace Plane.Cloud
variable {ι : Type} [Fintype ι] (P : Cloud ι) {T y Y : ℝ}
def height (T : ℝ) (i : ι) := T/P.r (P.x i)

lemma pos (ha : 0 < P.area) : 0 < P.W ∧ ∀ s, 0 < P.r s := by
  have h (s) := ha.trans_le (P.basic s)
  exact ⟨pos_of_mul_pos_right (pos_of_mul_pos_left (h 0) (P.rn _)) (by norm_num),
    fun s => pos_of_mul_pos_right (h s) (mul_nonneg (by norm_num) P.wn)⟩

lemma ht_pos (ha : 0 < P.area) (ht : 0 < T) (i) : 0 < P.height T i :=
  div_pos ht ((P.pos ha).2 _)

lemma lip (s t : ℝ) : P.r s ≤ P.r t + P.W*|s-t| := by
  unfold W r
  rw [sum_mul,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by rw [abs_sub_comm s]; exact abs_sub_le _ _ _) (P.wp _).le

lemma span {s t : ℝ} : P.W*(t-s) ≤ P.r s+P.r t := by
  unfold W r
  rw [sum_mul,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith [le_abs_self (P.x i-s),neg_le_abs (P.x i-t)])
    (P.wp _).le

structure Band (T y : ℝ) where
  l : ℝ
  u : ℝ
  ord : l ≤ u
  lo : y*P.r l ≤ T
  hi : y*P.r u ≤ T
  cover (s) : y*P.r s ≤ T → l ≤ s ∧ s ≤ u

def Band.width {P : Cloud ι} (b : P.Band T y) := y*(b.u-b.l)
lemma Band.bound {P : Cloud ι} (b : P.Band T y) (hy : 0 < y) :
    P.W*b.width ≤ 2*T := by
  unfold width
  linarith only [b.lo,b.hi,mul_le_mul_of_nonneg_left (P.span (s:=b.l) (t:=b.u)) hy.le]

lemma get_band (ha : 0 < P.area) (hy : 0 < y) (e : ∃ i, P.height T i = y) :
    Nonempty (P.Band T y) := by
  obtain ⟨i,hi⟩ := e
  obtain ⟨hw,hp⟩ := P.pos ha
  let S := {s | y*P.r s ≤ T}
  have hs : S.Nonempty := ⟨P.x i,(le_div_iff₀ (hp _)).mp hi.ge⟩
  have hc : IsClosed S := by
    apply isClosed_le _ continuous_const
    unfold r
    fun_prop
  let R := (T/y+P.r 0)/P.W
  have hb : S ⊆ Set.Icc (-R) R := by
    intro s h
    have e' : P.r s ≤ T/y := (le_div_iff₀ hy).mpr (by rw [mul_comm]; exact h)
    constructor
    · rw [neg_le,le_div_iff₀ hw]
      linarith [P.span (s:=s) (t:=0)]
    · rw [le_div_iff₀ hw]
      linarith [P.span (s:=0) (t:=s)]
  have hk := isCompact_Icc.of_isClosed_subset hc hb
  obtain ⟨a,ga⟩ := hk.exists_isLeast hs
  obtain ⟨b,gb⟩ := hk.exists_isGreatest hs
  exact ⟨⟨a,b,ga.2 gb.1,ga.1,gb.1,fun _ h => ⟨ga.2 h,gb.2 h⟩⟩⟩

lemma nest (ha : 0 < P.area) (b : P.Band T y) (c : P.Band T Y) (hy : 0 < y) (h : y ≤ Y) :
    b.l ≤ c.l ∧ c.u ≤ b.u ∧ c.width ≤ b.width := by
  have hY := hy.trans_le h
  have hw := (P.pos ha).1
  let d := (T/y-T/Y)/P.W
  have ht : 0 ≤ T := (mul_nonneg hy.le (P.rn _)).trans b.lo
  have hd : 0 ≤ d := div_nonneg (sub_nonneg.mpr (by gcongr)) hw.le
  have eq : P.W*d = T/y-T/Y := mul_div_cancel₀ _ hw.ne'
  have a := (b.cover (c.l-d) (by
    have g := P.lip (c.l-d) c.l
    rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg hd,eq] at g
    rw [mul_comm,← le_div_iff₀ hy]
    linarith [(le_div_iff₀ hY).mpr (show P.r c.l*Y ≤ T by rw [mul_comm]; exact c.lo)])).1
  have z := (b.cover (c.u+d) (by
    have g := P.lip (c.u+d) c.u
    rw [add_sub_cancel_left,abs_of_nonneg hd,eq] at g
    rw [mul_comm,← le_div_iff₀ hy]
    linarith [(le_div_iff₀ hY).mpr (show P.r c.u*Y ≤ T by rw [mul_comm]; exact c.hi)])).2
  refine ⟨by linarith,by linarith,?_⟩
  have e : P.W*d*y*Y = T*(Y-y) := by rw [eq]; field_simp; ring
  apply le_of_mul_le_mul_left _ (mul_pos hw hY)
  have g := mul_le_mul_of_nonneg_right (c.bound hY) (sub_nonneg.mpr h)
  unfold Band.width at *
  linarith only [g,e,mul_le_mul_of_nonneg_left
    (show c.u-c.l+2*d ≤ b.u-b.l by linarith) (mul_nonneg (mul_pos hw hY).le hy.le)]

end Plane.Cloud
