import Research.Budget
import Research.Fresh
open Finset Filter Topology
noncomputable section
namespace Plane
variable {ι : Type} [Fintype ι]
variable {κ : Type} [Fintype κ] {d : Bool} {u : ι → V} {v : κ → V}
variable {A B : ℝ}
open Classical

lemma extend_bulk (hu : Allowed d u) (hw : ∀ j, Grid (v j))
    (ha : 0 < A) (hb : 0 < B) :
    ∃ w : κ → V, Allowed d (Sum.elim u w) ∧
      bill A B (v-w) ≤ (Fintype.card κ:ℝ) *
        (((Fintype.card ι:ℝ)+Fintype.card κ)/A+1/B) := by
  let S := univ.image u
  have hn : ∀ x ∈ S, x ≠ 0 := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact hu.rays.nz i
  have hc : (#S:ℝ) ≤ Fintype.card ι := by
    exact_mod_cast card_image_le.trans (le_of_eq card_univ)
  obtain ⟨w,h,e⟩ := many_fresh S hn v hw univ
  let f (i : κ) := h i (mem_univ _)
  refine ⟨w,hu.combine (fun i => (f i).1) (fun i => (f i).2.1)
    (fun i j => e i (mem_univ _) j (mem_univ _))
    (fun i j => (f j).2.2.1 _ (mem_image_of_mem _ (mem_univ i))),?_⟩
  rw [bill,← card_univ,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun j _ => ?_
  simp only [fee,Pi.sub_apply,Prod.fst_sub,Prod.snd_sub]
  exact add_le_add (div_le_div_of_nonneg_right
    ((f j).2.2.2.1.trans (add_le_add hc le_rfl)) ha.le)
    (div_le_div_of_nonneg_right (f j).2.2.2.2 hb.le)

abbrev Three := Unit ⊕ Unit ⊕ Unit
def three (a b c : V) : Three → V := Sum.elim (fun _ => a) (Sum.elim (fun _ => b) (fun _ => c))
lemma card_three : Fintype.card Three = 3 := by simp [Three]

lemma pay_three (ha : 0 < A) (hb : 0 < B)
    (a b c : V) (N : ℝ) (ax : |a.1| ≤ N+1) (ay : a.2 = 1)
    (bx : |b.1| ≤ 2*N+3) (by' : b.2 = 1 ∨ b.2 = 2) :
    bill A B (three a b c) ≤ fee A B (a+b+c) + 2*((3*N+4)/A + 3/B) := by
  have h1 : fee A B a + fee A B b ≤ (3*N+4)/A + 3/B := by
    rw [fee,fee,add_add_add_comm,← add_div,← add_div]
    refine add_le_add (div_le_div_of_nonneg_right ?_ ha.le) (div_le_div_of_nonneg_right ?_ hb.le)
    · linarith
    · rcases by' with e|e <;> norm_num [e,ay]
  have h2 := fminus ha hb (a+b+c) (a+b)
  rw [add_sub_cancel_left] at h2
  simp [bill,three,Fintype.sum_sum_type]
  linarith [fplus ha hb a b]

lemma close_three (hu : Allowed d u) (w : ι → V) (hw : ∑ i, w i = 0)
    (ha : 0 < A) (hb : 0 < B) :
    ∃ t : Three → V, Allowed d (Sum.elim u t) ∧ (∑ i, Sum.elim u t i) = 0 ∧
      bill A B (0-t) ≤ bill A B (w-u) + 2*((3*(Fintype.card ι:ℝ)+4)/A + 3/B) := by
  let S := univ.image u
  have hn : ∀ x ∈ S, x ≠ 0 := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact hu.rays.nz i
  have hc : (#S:ℝ) ≤ Fintype.card ι := by
    exact_mod_cast card_image_le.trans (le_of_eq card_univ)
  have g := (sum_grid univ u (fun i _ => hu.grid i)).neg
  obtain ⟨a,b,c,ga,gb,gc,e,ma,mb,mc,dab,dac,dbc,ax,ay,bx,by'⟩ := three_edges hn g
  have na : a ≠ 0 := fun h => by simp [h,det] at dab
  have nb : b ≠ 0 := fun h => by simp [h,det] at dab
  have nc : c ≠ 0 := fun h => by simp [h,det] at dac
  have dba : det b a ≠ 0 := by rw [dswap]; exact neg_ne_zero.mpr dab
  have dca : det c a ≠ 0 := by rw [dswap]; exact neg_ne_zero.mpr dac
  have dcb : det c b ≠ 0 := by rw [dswap]; exact neg_ne_zero.mpr dbc
  refine ⟨three a b c,hu.combine ?_ ?_ ?_ ?_,?_,?_⟩
  · rintro (_|_|_) <;> assumption
  · rintro (_|_|_) <;> assumption
  · rintro (⟨⟩|⟨⟩|⟨⟩) (⟨⟩|⟨⟩|⟨⟩) h <;> first | exact (h rfl).elim | assumption
  · intro i j
    have hm : misses S (three a b c j) := by rcases j with (_|_|_) <;> assumption
    exact hm _ (mem_image_of_mem _ (mem_univ i))
  · simp [Fintype.sum_sum_type,three,← add_assoc]
    rw [add_assoc,add_assoc,← add_assoc a b c,e,add_neg_cancel]
  · have h0 : bill A B (0-three a b c) = bill A B (three a b c) := by simp [bill,fee]
    rw [h0]
    refine le_trans (pay_three ha hb a b c _ (ax.trans (by gcongr)) ay
      (bx.trans (by gcongr)) by') (add_le_add ?_ le_rfl)
    have hs := fsum ha hb (w-u)
    simp only [Pi.sub_apply,sum_sub_distrib,hw,zero_sub] at hs
    rw [e]
    exact hs
end Plane
