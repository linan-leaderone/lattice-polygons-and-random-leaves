import Research.Count
open Finset Filter Topology
noncomputable section
namespace Plane
variable {ι : Type} [Fintype ι]
variable {κ : Type} [Fintype κ]
def fee (A B : ℝ) (x : V) := |x.1|/A+|x.2|/B
def bill (A B : ℝ) (u : ι → V) := ∑ i, fee A B (u i)
def diag (a b : ℝ) (v : V) : V := (a*v.1,b*v.2)
variable {A B : ℝ}

lemma fplus (ha : 0 < A) (hb : 0 < B) (x y : V) :
    fee A B (x+y) ≤ fee A B x + fee A B y := by
  simp only [fee,Prod.fst_add,Prod.snd_add]
  rw [add_add_add_comm]
  simp only [← add_div]
  gcongr <;> exact abs_add_le _ _

lemma fminus (ha : 0 < A) (hb : 0 < B) (x y : V) :
    fee A B (x-y) ≤ fee A B x + fee A B y := by
  simpa [sub_eq_add_neg,fee] using fplus ha hb x (-y)

lemma fsum (ha : 0 < A) (hb : 0 < B) (u : ι → V) :
    fee A B (∑ i, u i) ≤ bill A B u := by
  simp only [fee,bill,sum_add_distrib,Prod.fst_sum,Prod.snd_sum,div_eq_mul_inv,← sum_mul]
  gcongr <;> exact abs_sum_le_sum_abs _ _

lemma bill_add (ha : 0 < A) (hb : 0 < B) (u v : ι → V) :
    bill A B v ≤ bill A B u + bill A B (u-v) := by
  rw [bill,bill,bill,← sum_add_distrib]
  exact sum_le_sum fun i _ => by simpa using fminus ha hb (u i) (u i-v i)

lemma bill_sum (u : ι → V) (v : κ → V) :
    bill A B (Sum.elim u v) = bill A B u + bill A B v := by
  simp [bill,Fintype.sum_sum_type]

lemma diag_sum (a b : ℝ) (u : ι → V) : ∑ i, diag a b (u i) = diag a b (∑ i, u i) := by
  ext <;> simp [diag,Prod.fst_sum,Prod.snd_sum,mul_sum]

lemma diag_K {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x y : V) :
    K (diag a b x) (diag a b y) = a*b*K x y := by
  have e : det (diag a b x) (diag a b y) = a*b*det x y := by simp [diag,det]; ring
  have f (v : V) : signY (diag a b v) = signY v := by
    simp [signY,diag,mul_nonneg_iff_of_pos_left hb]
  rw [K,e,f,f,K,abs_mul,abs_of_pos (mul_pos ha hb)]
  ring

lemma diag_area {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (u : ι → V) :
    eightArea (fun i => diag a b (u i)) = a*b*eightArea u := by
  simp only [eightArea,diag_K ha hb,mul_sum]

lemma stability_bill {R : ℝ} (ha : 0 < A) (hb : 0 < B) (hr : 8 ≤ R)
    {u v : ι → V} (hu : ∑ i, u i = 0) (hv : ∑ i, v i = 0)
    (hs : bill A B u ≤ 2) (he : bill A B (u-v) ≤ 8/R) :
    eightArea v / 8 ≤ eightArea u / 8 + 20/R*(A*B) := by
  have hr' : 0 < R := by linarith
  have hs' : bill A B v ≤ 3 := by
    linarith [bill_add ha hb u v, (div_le_one hr').mpr hr]
  let D := diag A⁻¹ B⁻¹
  have eq (w : ι → V) : length (fun i => D (w i)) = bill A B w := by
    simp [length,bill,D,diag,tax,fee,abs_mul,abs_of_pos (inv_pos.mpr ha),abs_of_pos (inv_pos.mpr hb),div_eq_mul_inv,mul_comm]
  have dif (i : ι) : D (u i) - D (v i) = D ((u-v) i) := by ext <;> simp [D,diag,mul_sub]
  have closed (w : ι → V) (h : ∑ i, w i = 0) : ∑ i, D (w i) = 0 := by
    unfold D; rw [diag_sum,h]; simp [diag]
  have h := stability _ _ (closed u hu) (closed v hv)
  simp only [dif,eq] at h
  have nn : 0 ≤ bill A B (u-v) := sum_nonneg fun _ _ => by unfold fee; positivity
  have h1 := (abs_le.mp h).1
  unfold D at h1
  rw [diag_area (inv_pos.mpr ha) (inv_pos.mpr hb),diag_area (inv_pos.mpr ha) (inv_pos.mpr hb)] at h1
  have E : 4 * bill A B (u-v)*(bill A B u + bill A B v) ≤ 4*(8/R)*5 := by
    apply le_trans (mul_le_mul_of_nonneg_left (by linarith : bill A B u+bill A B v ≤ 5)
      (by positivity : 0 ≤ 4*bill A B (u-v)))
    gcongr
  have h2 : A⁻¹*B⁻¹*(eightArea v-eightArea u) ≤ 4*(8/R)*5 := by linarith
  rw [← mul_inv,inv_mul_le_iff₀ (mul_pos ha hb)] at h2
  simp only [div_eq_mul_inv] at h2 ⊢
  linarith only [h2]
end Plane
