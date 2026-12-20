import Research.Tubes
open Finset Filter Topology Real
noncomputable section
namespace Plane.Cloud
variable {ι : Type} [Fintype ι] (P : Cloud ι) {T y Y : ℝ}
open Sieve
open Classical

def cost (T y : ℝ) :=
  ∑ i, max 0 (cut (P.b i) y - cut (P.b i) (P.height T i))
def slack (s : Finset ℕ) (y : ℝ) := ∑ b ∈ s, 65536 * cut b y
def relevant (T : ℝ) (s : Finset ℕ) :=
  ∀ i, (P.b i:ℝ) < P.height T i → P.b i ∈ s

lemma interval_step (ha : 0 < P.area) (hY : 0 < Y) (h : y ≤ Y)
    (c : P.Band T Y) (b : ℕ) (hb : 0 < b) (s : Finset ι)
    (e : ∀ i ∈ s, P.b i = b ∧ Y ≤ P.height T i) :
    (∑ i ∈ s, (cut (P.b i) y-cut (P.b i) Y)) ≤
      c.width * (v b*(1-cut b Y^2)/2 - v b*(1-cut b y^2)/2)
        + (65536 * cut b y - 65536 * cut b Y) := by
  have r := P.pos ha
  have g := row_bound s hb P.x P.inj.injOn
    (fun i hi => by rw [← (e i hi).1]; exact P.grid i) c.ord
    (fun i hi => c.cover _ ((le_div_iff₀ (r.2 _)).mp (e i hi).2))
  rw [sum_congr rfl (g:=fun _ => cut b y-cut b Y) (fun i hi => by rw [(e i hi).1]),
    sum_const,nsmul_eq_mul]
  have hcut := cutoff_mono b h
  have h0 := cut_le b y
  by_cases by' : (b:ℝ) < Y
  · have eq : c.width * v b * cut b Y = v b*b*(c.u-c.l) := by
      rw [cut,if_pos by',Band.width]; field_simp; ring
    have w : 0 ≤ c.width*v b := mul_nonneg (mul_nonneg hY.le (sub_nonneg.mpr c.ord)) (vnn b)
    rw [← eq] at g
    linarith only [mul_le_mul_of_nonneg_right g (sub_nonneg.mpr hcut),
      mul_nonneg w (sq_nonneg (cut b y-cut b Y))]
  · rw [show cut b Y = 1 from if_neg by',show cut b y = 1 from if_neg (by linarith)]
    simp

lemma cost_step (ha : 0 < P.area) (hY : 0 < Y) (h : y ≤ Y)
    (c : P.Band T Y) (s : Finset ℕ) (hs : ∀ b ∈ s, 0 < b) (hr : P.relevant T s)
    (gap : ∀ i, P.height T i ≤ y ∨ Y ≤ P.height T i) :
    P.cost T y - P.cost T Y ≤ c.width*(rate s Y-rate s y) + (slack s y-slack s Y) := by
  let f i := cut (P.b i) y-cut (P.b i) Y
  let u := univ.filter (fun i => Y ≤ P.height T i ∧ P.b i ∈ s)
  have eq : P.cost T y - P.cost T Y = ∑ i ∈ u, f i := by
    unfold cost u
    rw [← sum_sub_distrib,sum_filter]
    refine sum_congr rfl fun i _ => ?_
    by_cases e : Y ≤ P.height T i
    · rw [max_eq_right (sub_nonneg.mpr (cutoff_mono _ (h.trans e))),
        max_eq_right (sub_nonneg.mpr (cutoff_mono _ e))]
      by_cases eb : P.b i ∈ s
      · rw [if_pos ⟨e,eb⟩]; unfold f; ring
      have h' : P.height T i ≤ P.b i := le_of_not_gt fun g => eb (hr i g)
      rw [if_neg (fun he => eb he.2)]
      unfold cut; split_ifs <;> linarith
    · have g := (gap i).resolve_right e
      rw [max_eq_left (sub_nonpos.mpr (cutoff_mono _ g)),
        max_eq_left (sub_nonpos.mpr (cutoff_mono _ (g.trans h))),if_neg (fun z => e z.1),sub_self]
  rw [eq,← sum_fiberwise_of_maps_to (g:=P.b) (s:=u) (t:=s)
    (fun i hi => (mem_filter.mp hi).2.2) f]
  unfold rate slack
  rw [← sum_sub_distrib,← sum_sub_distrib,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun b hb => P.interval_step ha hY h c b (hs b hb) _ (fun i hi => ?_)
  exact ⟨(mem_filter.mp hi).2,(mem_filter.mp (mem_filter.mp hi).1).2.1⟩
end Plane.Cloud
