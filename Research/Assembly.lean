import Research.Design
import Research.Sizes
open Finset Filter Topology
noncomputable section
namespace Plane
variable {ι : Type} [Fintype ι]
variable {κ : Type} [Fintype κ] {d : Bool}
open Classical

omit [Fintype ι] [Fintype κ] in
lemma elim_sub (x u : ι → V) (y v : κ → V) :
    Sum.elim x y - Sum.elim u v = Sum.elim (x-u) (y-v) := by
  funext i; cases i <;> rfl

theorem finish {A B : ℝ} {R n l : ℕ} (hr : 8 ≤ R) (hl : 0 < l)
    (h : liftMin R n ≤ l) (ha : (l:ℝ)^2 ≤ A) (hb : (l:ℝ) ≤ B)
    (hm : Fintype.card ι + Fintype.card κ ≤ 2*n*l) (ht : Fintype.card κ ≤ 2*n)
    (x y : ι → V) (z : κ → V) (hy : Allowed d y) (hz : ∀ i, Grid (z i))
    (he : bill A B (x-y) ≤ 1/(R:ℝ))
    (hc : ∑ i, Sum.elim (Sum.elim x z) (0 : Three → V) i = 0) :
    ∃ v : (ι ⊕ κ) ⊕ Three → V, Allowed d v ∧ (∑ i, v i) = 0 ∧
      bill A B (Sum.elim (Sum.elim x z) (0 : Three → V)-v) ≤ 8/(R:ℝ) := by
  have a : 0 < A := lt_of_lt_of_le (by positivity) ha
  have b : 0 < B := lt_of_lt_of_le (by positivity) hb
  have hR : 0 < R := by omega
  obtain ⟨e1,e2⟩ := extra_bounds hl hR h ha hb
    (show 0 ≤ (Fintype.card ι:ℝ) + Fintype.card κ by positivity)
    (Nat.cast_nonneg (α:=ℝ) (Fintype.card κ)) (by exact_mod_cast hm) (by exact_mod_cast ht)
  obtain ⟨w,hw,hw'⟩ := extend_bulk hy hz a b
  have hd : bill A B (Sum.elim x z - Sum.elim y w) ≤ 1/(R:ℝ) + 1/R := by
    rw [elim_sub,bill_sum]
    exact add_le_add he (hw'.trans e1)
  have hc' : ∑ i, Sum.elim x z i = 0 := by simpa only [Fintype.sum_sum_type,Sum.elim_inl,
    Sum.elim_inr,Pi.zero_apply,sum_const_zero,add_zero] using hc
  obtain ⟨t,h1,h2,h3⟩ := close_three hw _ hc' a b
  rw [Fintype.card_sum,Nat.cast_add] at h3
  refine ⟨_,h1,h2,?_⟩
  rw [elim_sub,bill_sum]
  have hh := show (0:ℝ) ≤ 1/R by positivity
  simp only [div_eq_mul_inv] at hh hd e2 h3 ⊢
  linarith only [hd,h3,e2,hh]

namespace Design
variable {P : Polygon ι} {s : Finset ι} {n R l r : ℕ} {H : ℝ}

lemma core_exists (hp : 0 < P.twice) (hd : NoPair d P.edge) (hn : Fintype.card ι = n)
    (hn' : 0 < n) (hR : 0 < R) (hl : 0 < l) (hh : 0 < H) (hy : P.Y ≤ H)
    (hc : cutoff R ≤ n) (hw : (n:ℝ)^3 ≤ H^2)
    (c : ι → Digit) (he : ∀ i ∈ s, P.edge i = (c i).base) (hm : ∀ i ∈ s, (c i).m ≤ 128*R^2) :
    ∃ y : Core s l → V, Allowed d y ∧
      bill ((l:ℝ)^2*H) (l*P.Y) (proto P.edge s l-y) ≤ 1/(R:ℝ) := by
  let u (i : ↥s) := P.edge i
  let w (i : ↥s) := c i
  have eq (i : ↥s) : u i = (w i).base := he i i.property
  have g : Rays u := ⟨fun i => P.edge_ne _ hp,fun i j h =>
    P.opposite (show i.val ≠ j.val from fun e => h (Subtype.ext e))⟩
  have pa : NoPair d u := fun h i j e => hd h i j (fun f => e (Subtype.ext f))
  refine ⟨_,Digit.copies g pa w eq l,?_⟩
  have a (i : ↥s) : ((w i).b:ℝ) ≤ H := by
    have e : |(u i).2| ≤ P.Y :=
      single_le_sum (f:=fun j => |(P.edge j).2|) (fun _ _ => abs_nonneg _) (mem_univ i.val)
    rw [eq,Digit.vy] at e
    refine le_trans ?_ (e.trans hy)
    exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast (show 1 ≤ (w i).m from (w i).pm))
  calc
    _ ≤ ∑ _i : Core s l, 1/((n:ℝ)*l*R) := by
      refine sum_le_sum fun i _ => ?_
      change fee _ _ (diag l 1 (u i.1) - (w i.1).copy i.2) ≤ _
      rw [eq]
      exact copy_error _ _ hR hn' hh (small_rank hh hc hw _ (hm _ i.1.property) (a i.1))
    _ ≤ _ := by
      have hs : #s ≤ n := hn ▸ card_le_univ s
      simp only [Core,sum_const,card_univ,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,
        nsmul_eq_mul,Nat.cast_mul]
      apply le_trans (mul_le_mul_of_nonneg_right (show (#s:ℝ)*l ≤ (n:ℝ)*l by gcongr)
        (by positivity : 0 ≤ 1/((n:ℝ)*l*R)))
      rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]

lemma counts (hn : Fintype.card ι = n) (hl : 1 ≤ l) (hr : r < #s) :
    Fintype.card (Rest s r) ≤ 2*n ∧
    Fintype.card (Core s l)+Fintype.card (Rest s r) ≤ 2*n*l ∧
    Fintype.card (Full s l r) = #s*l + (#sᶜ + r) + 3 := by
  have hs : #s ≤ n := hn ▸ card_le_univ s
  have ht := card_add_card_compl s
  simp only [Rest,Core,Full,Fintype.card_prod,Fintype.card_sum,Fintype.card_coe,
    Fintype.card_fin]
  exact ⟨by omega,by nlinarith,rfl⟩

end Design
end Plane
