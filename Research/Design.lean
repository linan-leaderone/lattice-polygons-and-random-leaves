import Research.Fill
open Finset Filter Topology
noncomputable section
namespace Plane
variable {ι : Type} [Fintype ι]
open Classical
namespace Design
variable (u : ι → V) (s : Finset ι) (l r : ℕ)

abbrev Core := ↥s × Fin l
abbrev Rest := ↥(sᶜ : Finset ι) ⊕ Fin r
abbrev Full := (Core s l ⊕ Rest s r) ⊕ Three

def proto (p : Core s l) := diag l 1 (u p.1)
def reserve : Rest s r → V :=
  Sum.elim (fun i => diag ((l:ℝ)^2) l (u i)) 0
def ideal : Full s l r → V :=
  Sum.elim (Sum.elim (proto u s l) (reserve u s l r)) 0

lemma ideal_test (f : V → ℝ) (hf : ∀ v, f ((l:ℝ) • v) = (l:ℝ)*f v) (h0 : f 0 = 0) :
    ∑ i, f (ideal u s l r i) = ∑ i, f (diag ((l:ℝ)^2) l (u i)) := by
  have E (i : ι) : f (diag ((l:ℝ)^2) l (u i)) = (l:ℝ)*f (diag l 1 (u i)) := by
    rw [← hf]
    congr 1
    ext <;> simp [diag]; ring
  simp only [ideal,proto,reserve,Fintype.sum_sum_type,Fintype.sum_prod_type,
    Sum.elim_inl,Sum.elim_inr,Pi.zero_apply,h0,sum_const_zero,add_zero,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  rw [← sum_add_sum_compl s (fun i => f (diag ((l:ℝ)^2) l (u i)))]
  rw [sum_subtype s (fun _ => Iff.rfl),sum_subtype (sᶜ : Finset ι) (fun _ => Iff.rfl)]
  simp_rw [E]
  all_goals infer_instance

lemma ideal_closed (h : ∑ i, u i = 0) : ∑ i, ideal u s l r i = 0 := by
  have h0 : ∑ i, diag ((l:ℝ)^2) l (u i) = 0 := by rw [diag_sum,h]; simp [diag]
  ext
  · rw [Prod.fst_sum,ideal_test u s l r Prod.fst (by simp) rfl,← Prod.fst_sum,h0]
  · rw [Prod.snd_sum,ideal_test u s l r Prod.snd (by simp) rfl,← Prod.snd_sum,h0]

lemma homK {c : ℝ} (hc : 0 < c) (x y : V) : K (c • x) y = c * K x y := by
  have E : det (c • x) y = c*det x y := by simp [det]; ring
  have F : signY (c • x) = signY x := by simp [signY,mul_nonneg_iff_of_pos_left hc]
  rw [K,F,E,abs_mul,abs_of_pos hc,K]; ring

lemma ideal_area (hl : 0 < l) :
    eightArea (ideal u s l r) = (l:ℝ)^3*eightArea u := by
  have h : 0 < (l:ℝ) := by positivity
  let w := fun i => diag ((l:ℝ)^2) l (u i)
  have e (x : V) : ∑ i, K (ideal u s l r i) x = ∑ i, K (w i) x :=
    ideal_test u s l r (fun v => K v x) (fun v => homK h v x) (by simp [K,det])
  calc
    _ = eightArea w := by
      unfold eightArea
      rw [sum_comm]
      simp_rw [e]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      simp_rw [K_comm (w i),e]
    _ = _ := by rw [diag_area (by positivity) h]; ring

lemma ideal_cost {P : Polygon ι} {H : ℝ} (hl : 0 < l) (hx : P.X ≤ H)
    (hy : 0 < P.Y) (hh : 0 < H) :
    bill ((l:ℝ)^2*H) (l*P.Y) (ideal P.edge s l r) ≤ 2 := by
  let A := (l:ℝ)^2*H
  let B := (l:ℝ)*P.Y
  have h : 0 ≤ (l:ℝ) := by positivity
  have e (v) : fee A B ((l:ℝ) • v) = (l:ℝ)*fee A B v := by
    simp only [fee,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,abs_mul,abs_of_nonneg h]
    ring
  unfold bill
  rw [ideal_test P.edge s l r (fee A B) e (by simp [fee])]
  simp only [fee,diag,abs_mul,abs_of_nonneg (sq_nonneg (l:ℝ)), abs_of_nonneg h,
    div_eq_mul_inv,sum_add_distrib,← sum_mul,← mul_sum]
  change ((l:ℝ)^2*P.X)*A⁻¹ + (l*P.Y)*B⁻¹ ≤ 2
  have ha : (l:ℝ)^2*P.X ≤ A := mul_le_mul_of_nonneg_left hx (sq_nonneg _)
  have pa : 0 < A := by unfold A; positivity
  have pb : 0 < B := by unfold B; positivity
  rw [← div_eq_mul_inv,← div_eq_mul_inv,div_self pb.ne']
  linarith [(div_le_one pa).mpr ha]

lemma grid_reserve (hg : ∀ i, Grid (u i)) (j : Rest s r) : Grid (reserve u s l r j) := by
  rcases j with i|i
  · obtain ⟨a,b,e⟩ := hg i
    exact ⟨(l:ℤ)^2*a,l*b,by simp [reserve,diag,e]⟩
  · exact ⟨0,0,by simp [reserve]; rfl⟩
end Design
end Plane
