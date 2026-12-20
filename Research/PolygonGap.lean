import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Logic.Equiv.Fin.Rotate

/-! 第二题 · 两个下极限的严格分离。最终定理 Plane.strict_gap。
本文件中的条件命题不用于最终收敛证明，直接证明见 Limits.lean。 -/
noncomputable section

/-! ## 1　由支撑线与一阶矩证明差体上界 -/
section
open Finset
namespace Plane
abbrev V := ℝ × ℝ
def det (u v : V) : ℝ := u.1 * v.2 - u.2 * v.1
def tri (a b c : V) : ℝ := det (b-a) (c-a)

variable {ι : Type} [Fintype ι]
/-- The endpoints are v i and v (next i). All vertices lie on the left
of each edge. No two different edges share a supporting line. -/
structure Polygon (ι : Type) [Fintype ι] where
  v : ι → V
  next : Equiv.Perm ι
  support (i j : ι) : 0 ≤ tri (v i) (v (next i)) (v j)
  separate (i j : ι) : i ≠ j →
    0 < tri (v i) (v (next i)) (v j) + tri (v i) (v (next i)) (v (next j))

lemma spanSum {α : Type} (s : Finset α) (l r : α → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hl : ∀ i ∈ s, 0 ≤ l i) (hr : ∀ i ∈ s, r i ≤ M)
    (hp : ∀ i ∈ s, l i < r i)
    (hs : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → r i ≤ l j ∨ r j ≤ l i) :
    ∑ i ∈ s, (r i - l i) ≤ M := by
  classical
  induction s using Finset.strongInductionOn generalizing M with
  | _ s ih =>
    by_cases h : s.Nonempty
    · obtain ⟨i,hi,hi'⟩ := exists_max_image s r h
      by_cases hri : r i ≤ l i
      · have hprev := ih (s.erase i) (erase_ssubset hi) M hM
          (fun j hj => hl j (mem_of_mem_erase hj))
          (fun j hj => hr j (mem_of_mem_erase hj))
          (fun j hj => hp j (mem_of_mem_erase hj))
          (fun j hj k hk => hs j (mem_of_mem_erase hj) k (mem_of_mem_erase hk))
        rw [← add_sum_erase _ _ hi]
        linarith
      · have hprev := ih (s.erase i) (erase_ssubset hi) (l i) (hl i hi)
          (fun j hj => hl j (mem_of_mem_erase hj))
          (fun j hj => by
            obtain ⟨hne,hj⟩ := mem_erase.mp hj
            rcases hs j hj i hi hne with e|e
            · exact e
            · have := hi' j hj
              linarith [hp j hj])
          (fun j hj => hp j (mem_of_mem_erase hj))
          (fun j hj k hk => hs j (mem_of_mem_erase hj) k (mem_of_mem_erase hk))
        rw [← add_sum_erase _ _ hi]
        linarith [hr i hi]
    · simpa [not_nonempty_iff_eq_empty.mp h] using hM

namespace Polygon
variable (P : Polygon ι)
def edge (i : ι) := P.v (P.next i) - P.v i
def ht (i : ι) (x : V) := tri (P.v i) (P.v (P.next i)) x
def twice := ∑ i, det (P.v i) (P.v (P.next i))
def mom (i : ι) (z : V) := ∑ j, P.ht j z *
  (P.ht i z + P.ht i (P.v j) + P.ht i (P.v (P.next j)))

lemma cancel (f : V → ℝ) : ∑ j, (f (P.v (P.next j)) - f (P.v j)) = 0 := by
  rw [sum_sub_distrib, Equiv.sum_comp P.next (fun x => f (P.v x)), sub_self]

lemma ht_sum (z : V) : ∑ i, P.ht i z = P.twice := by
  unfold twice
  rw [← sub_eq_zero, ← sum_sub_distrib]
  convert P.cancel (fun x => det x z) using 1
  apply sum_congr rfl
  intro i _
  simp [ht,tri,det]
  ring

lemma delta (i j : ι) : det (P.edge i) (P.edge j) =
    P.ht i (P.v (P.next j)) - P.ht i (P.v j) := by
  simp [edge,ht,tri,det]
  ring

lemma mom_eq (i : ι) (z w : V) : P.mom i z = P.mom i w := by
  unfold mom
  rw [← sub_eq_zero, ← sum_sub_distrib]
  convert P.cancel (fun x => tri x z w * (P.ht i x + P.ht i z + P.ht i w)) using 1
  apply sum_congr rfl
  intro j _
  simp [ht,tri,det]
  ring

lemma mom_total (z : V) : ∑ i, P.mom i z = 3 * P.twice^2 := by
  unfold mom
  rw [sum_comm]
  simp only [← mul_sum, sum_add_distrib, ht_sum, ← sum_mul]
  ring

lemma mom_lower (i k : ι) : P.twice * P.ht i (P.v k) ≤ P.mom i 0 := by
  rw [P.mom_eq i 0 (P.v k),← P.ht_sum (P.v k),sum_mul]
  apply sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left _ (P.support j k)
  have h : 0 ≤ P.ht i (P.v j) := P.support i j
  have g : 0 ≤ P.ht i (P.v (P.next j)) := P.support i _
  linarith

/-- Projection intervals of two edges going up do not overlap in their interiors. -/
lemma sep_rising (i j k : ι) (hj : 0 < det (P.edge i) (P.edge j))
    (hk : 0 < det (P.edge i) (P.edge k)) (hne : j ≠ k) :
    P.ht i (P.v (P.next j)) ≤ P.ht i (P.v k) ∨
    P.ht i (P.v (P.next k)) ≤ P.ht i (P.v j) := by
  have rel : ∀ (a b : ι), det (P.edge i) (P.edge a) * P.ht b (P.v (P.next a)) +
      det (P.edge i) (P.edge b) * P.ht a (P.v b) = det (P.edge a) (P.edge b) *
      (P.ht i (P.v b) - P.ht i (P.v (P.next a))) := by
    intro a b
    simp [edge,ht,tri,det]
    ring
  have supp (a b : ι) : 0 ≤ P.ht a (P.v b) := P.support a b
  have aux (a b : ι) (ha : 0 < det (P.edge i) (P.edge a))
      (hb : 0 < det (P.edge i) (P.edge b)) (hab : 0 < det (P.edge a) (P.edge b)) :
      P.ht i (P.v (P.next a)) ≤ P.ht i (P.v b) := by
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right _ hab
    rw [← rel]
    exact add_nonneg (mul_nonneg ha.le (supp _ _)) (mul_nonneg hb.le (supp _ _))
  rcases lt_trichotomy 0 (det (P.edge j) (P.edge k)) with h|h|h
  · exact .inl (aux j k hj hk h)
  · have s : 0 < P.ht j (P.v k) + P.ht j (P.v (P.next k)) := P.separate j k hne
    have t : 0 < P.ht j (P.v k) := by linarith [P.delta j k]
    have e := rel j k
    rw [← h,zero_mul] at e
    linarith [mul_pos hk t,mul_nonneg hj.le (supp k (P.next j))]
  · right
    apply aux k j hk hj
    unfold det at *
    linarith

lemma width (i k : ι) (hk : ∀ j, P.ht i (P.v j) ≤ P.ht i (P.v k)) :
    ∑ j, |det (P.edge i) (P.edge j)| ≤ 2 * P.ht i (P.v k) := by
  let f (j : ι) := det (P.edge i) (P.edge j)
  let U := univ.filter fun j => 0 < f j
  have h : ∑ j ∈ U, f j ≤ P.ht i (P.v k) := by
    have hspan := spanSum U (fun j => P.ht i (P.v j)) (fun j => P.ht i (P.v (P.next j)))
      (P.ht i (P.v k)) (P.support i k) (fun j _ => P.support i j) (fun j _ => hk _)
      (fun j hj => sub_pos.mp ((P.delta i j) ▸ (mem_filter.mp hj).2 : 0 <
        P.ht i (P.v (P.next j)) - P.ht i (P.v j)))
      (fun j hj k hk => P.sep_rising i j k (mem_filter.mp hj).2 (mem_filter.mp hk).2)
    simpa only [f,P.delta] using hspan
  have hz : ∑ j, f j = 0 := by simp only [f,P.delta]; exact P.cancel (P.ht i)
  calc
    _ = ∑ j, (2 * (if 0 < f j then f j else 0) - f j) := by
      refine sum_congr rfl fun j _ => ?_
      change |f j| = _
      split
      · rw [abs_of_pos (by assumption)]; ring
      · rw [abs_of_nonpos (by linarith)]; ring
    _ = 2 * ∑ j ∈ U, f j := by rw [sum_sub_distrib,hz,sub_zero,← mul_sum,← sum_filter]
    _ ≤ _ := by linarith

/-- Planar Rogers–Shephard in edge coordinates.
The double sum is twice the area of the difference zonotope. -/
theorem difference_bound (h : 0 < P.twice) :
    ∑ i, ∑ j, |det (P.edge i) (P.edge j)| ≤ 6 * P.twice := by
  apply le_of_mul_le_mul_left _ h
  calc
    _ ≤ ∑ i, 2 * P.mom i 0 := by
      rw [mul_sum]
      apply sum_le_sum
      intro i _
      obtain ⟨k,_,hk⟩ := exists_max_image (univ : Finset ι) (fun j => P.ht i (P.v j))
        ⟨i,mem_univ _⟩
      have e := mul_le_mul_of_nonneg_left (P.width i k (fun j => hk j (mem_univ _))) h.le
      linarith [P.mom_lower i k]
    _ = _ := by rw [← mul_sum,P.mom_total]; ring

#print axioms difference_bound
end Polygon
end Plane
end

/-! ## 2　平面线段和的混合面积不等式 -/
section
open Finset
namespace Plane
variable {ι : Type}

/-- Lower bound on the quadratic form of the kernel min(x,y). -/
lemma min_bound (s : Finset ι) (x w : ι → ℝ) (b : ℝ) (hb : ∀ i ∈ s, b ≤ x i) :
    b * (∑ i ∈ s, w i)^2 ≤ ∑ i ∈ s, ∑ j ∈ s, w i*w j*min (x i) (x j) := by
  classical
  induction s using Finset.strongInductionOn generalizing b with
  | _ s ih =>
    by_cases h : s.Nonempty
    · obtain ⟨k,hk,hk'⟩ := exists_min_image s x h
      let t := s.erase k
      have ht (i) (hi : i ∈ t) := hk' i (mem_of_mem_erase hi)
      have bound := ih t (erase_ssubset hk) (x k) ht
      have he : s = insert k t := (insert_erase hk).symm
      have hkt : k ∉ t := notMem_erase _ _
      apply le_trans (mul_le_mul_of_nonneg_right (hb k hk) (sq_nonneg _))
      rw [he,sum_insert hkt,sum_insert hkt,sum_insert hkt,min_self]
      simp_rw [sum_insert hkt]
      have e : ∑ j ∈ t, w k*w j*min (x k) (x j) = w k*(∑ j ∈ t, w j)*x k := by
        rw [mul_sum,sum_mul]
        exact sum_congr rfl fun j hj => by rw [min_eq_left (ht j hj)]
      have f : ∑ j ∈ t, w j*w k*min (x j) (x k) = (∑ j ∈ t, w j)*w k*x k := by
        rw [sum_mul,sum_mul]
        exact sum_congr rfl fun j hj => by rw [min_eq_right (ht j hj)]
      rw [sum_add_distrib,e,f]
      linarith
    · simp [not_nonempty_iff_eq_empty.mp h]

lemma line_negative (s : Finset ι) (x w : ι → ℝ) (hw : ∑ i ∈ s, w i = 0) :
    ∑ i ∈ s, ∑ j ∈ s, w i*w j*|x i - x j| ≤ 0 := by
  by_cases h : s.Nonempty
  · obtain ⟨k,hk,hk'⟩ := exists_min_image s x h
    have b := min_bound s x w (x k) hk'
    rw [hw] at b
    have e (i j : ι) : w i*w j*|x i - x j| =
        w i*x i*w j + w i*(w j*x j) - 2*(w i*w j*min (x i) (x j)) := by
      rcases le_total (x i) (x j) with h|h
      · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]; ring
      · rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]; ring
    simp only [e,sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_mul,hw,mul_zero,zero_mul,zero_add]
    linarith
  · simp [not_nonempty_iff_eq_empty.mp h]

def project (t : ℝ) (v : V) := v.1 + t*v.2

lemma generic_axis (s : Finset ι) (u : ι → V) (hu : ∀ i ∈ s, u i ≠ 0) :
    ∃ t : ℝ, ∀ i ∈ s, project t (u i) ≠ 0 := by
  classical
  obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset (s.image (fun i => -(u i).1/(u i).2))
  refine ⟨t,fun i hi eq => ?_⟩
  unfold project at eq
  by_cases hy : (u i).2 = 0
  · rw [hy,mul_zero,add_zero] at eq
    exact hu i hi (Prod.ext eq hy)
  exact ht (mem_image.mpr ⟨i,hi, (div_eq_iff hy).mpr (by linarith)⟩)

def mass (s : Finset ι) (u : ι → V) (t : ℝ) (a : ι → ℝ) :=
  ∑ i ∈ s, a i * |project t (u i)|
def mix (s : Finset ι) (u : ι → V) (a b : ι → ℝ) :=
  ∑ i ∈ s, ∑ j ∈ s, a i*b j*|det (u i) (u j)|

lemma det_negative (s : Finset ι) (u : ι → V) (t : ℝ)
    (ht : ∀ i ∈ s, project t (u i) ≠ 0) (a : ι → ℝ) (ha : mass s u t a = 0) :
    mix s u a a ≤ 0 := by
  let x (i : ι) := (u i).2 / project t (u i)
  let w (i : ι) := a i * |project t (u i)|
  apply le_of_eq_of_le _ (line_negative s x w ha)
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  have e : det (u i) (u j) = project t (u i) * project t (u j) * (x j - x i) := by
    have h := ht i hi
    have g := ht j hj
    unfold x
    field_simp
    simp [det,project]
    ring
  unfold w
  rw [e,abs_mul,abs_mul,abs_sub_comm]
  ring

lemma mix_symm (s : Finset ι) (u : ι → V) (a b : ι → ℝ) :
    mix s u a b = mix s u b a := by
  unfold mix
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have h : det (u j) (u i) = - det (u i) (u j) := by unfold det; ring
  rw [h,abs_neg,mul_comm (a j)]

lemma expand_mix (s : Finset ι) (u : ι → V) (a b : ι → ℝ) (r q : ℝ) :
    mix s u (fun i => r*a i+q*b i) (fun i => r*a i+q*b i) =
      r^2 * mix s u a a + 2*r*q * mix s u a b + q^2 * mix s u b b := by
  have h : mix s u (fun i => r*a i+q*b i) (fun i => r*a i+q*b i) =
      r^2 * mix s u a a + r*q * mix s u a b + r*q * mix s u b a + q^2 * mix s u b b := by
    unfold mix
    simp only [mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring
  rw [h,mix_symm s u b a]
  ring

lemma mix_nonneg (s : Finset ι) (u : ι → V) {a b : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i) :
    0 ≤ mix s u a b := sum_nonneg fun i hi => sum_nonneg fun j hj =>
  mul_nonneg (mul_nonneg (ha i hi) (hb j hj)) (abs_nonneg _)

lemma mass_pos {s : Finset ι} {u : ι → V} {t : ℝ} {a : ι → ℝ}
    (ht : ∀ i ∈ s, project t (u i) ≠ 0) (ha : ∀ i ∈ s, 0 ≤ a i)
    (h : 0 < mix s u a a) : 0 < mass s u t a := by
  by_contra! e
  have z (i) (hi : i ∈ s) : a i = 0 := by
    have he : a i * |project t (u i)| ≤ 0 :=
      (single_le_sum (f := fun j => a j * |project t (u j)|)
        (fun j hj => mul_nonneg (ha j hj) (abs_nonneg _)) hi).trans e
    exact le_antisymm (nonpos_of_mul_nonpos_left he (abs_pos.mpr (ht i hi))) (ha i hi)
  have m : mix s u a a = 0 := by
    refine sum_eq_zero fun i hi => sum_eq_zero fun j _ => ?_
    rw [z i hi,zero_mul,zero_mul]
  exact h.ne' m

open Real

theorem mixed_area (s : Finset ι) (u : ι → V) (hu : ∀ i ∈ s, u i ≠ 0)
    {a b : ι → ℝ} (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i) :
    √(mix s u a a) * √(mix s u b b) ≤ mix s u a b := by
  have hab := mix_nonneg s u ha hb
  rcases (mix_nonneg s u ha ha).eq_or_lt with ez|hp
  · rw [← ez,sqrt_zero,zero_mul]; exact hab
  rcases (mix_nonneg s u hb hb).eq_or_lt with ez|hq
  · rw [← ez,sqrt_zero,mul_zero]; exact hab
  obtain ⟨t,ht⟩ := generic_axis s u hu
  let r := mass s u t b
  let q := mass s u t a
  have hr : 0 < r := mass_pos ht hb hq
  have hq' : 0 < q := mass_pos ht ha hp
  have hn := det_negative s u t ht (fun i => r*a i + -q*b i) (by
    simp only [mass,add_mul,sum_add_distrib,mul_assoc,← mul_sum]
    change r*q + -q*r = 0
    ring)
  rw [expand_mix] at hn
  apply le_of_mul_le_mul_left _ (show 0 < 2*r*q by positivity)
  have he := sq_nonneg (r*√(mix s u a a)-q*√(mix s u b b))
  rw [sub_sq,mul_pow,mul_pow,sq_sqrt hp.le,sq_sqrt hq.le] at he
  linarith

/-- Brunn–Minkowski for planar zonotopes in edge coordinates. -/
theorem zonotope_sum (s : Finset ι) (u : ι → V) (hu : ∀ i ∈ s, u i ≠ 0)
    {a b : ι → ℝ} (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i) :
    (√(mix s u a a) + √(mix s u b b))^2 ≤
      mix s u (fun i => a i + b i) (fun i => a i + b i) := by
  have hm := expand_mix s u a b 1 1
  simp only [one_mul] at hm
  rw [hm,add_sq,sq_sqrt (mix_nonneg s u ha ha),sq_sqrt (mix_nonneg s u hb hb)]
  linarith [mixed_area s u hu ha hb]

#print axioms zonotope_sum
end Plane
end

/-! ## 3　将互异边长拆成两组格向量 -/
section
open Finset Real
namespace Plane

def Grid (x : V) := ∃ a b : ℤ, x = ((a:ℝ),(b:ℝ))

lemma Grid.add {u v : V} (hu : Grid u) (hv : Grid v) : Grid (u+v) := by
  obtain ⟨a,b,rfl⟩ := hu
  obtain ⟨c,d,rfl⟩ := hv
  exact ⟨a+c,b+d,by simp⟩

lemma Grid.neg {u : V} (hu : Grid u) : Grid (-u) := by
  obtain ⟨a,b,rfl⟩ := hu
  exact ⟨-a,-b,by simp⟩

lemma det_scale (u v : V) (r q : ℝ) : det (r • u) (q • v) = r * q * det u v := by
  simp [det]
  ring

lemma parallel {u v : V} (hu : u ≠ 0) (h : det u v = 0) :
    ∃ r : ℝ, v = r • u := by
  unfold det at h
  by_cases hx : u.1 = 0
  · have hy : u.2 ≠ 0 := fun he => hu (Prod.ext hx he)
    rw [hx,zero_mul,zero_sub,neg_eq_zero,mul_eq_zero] at h
    exact ⟨v.2/u.2,Prod.ext (by simp [hx,h.resolve_left hy]) (by simp [hy])⟩
  · refine ⟨v.1/u.1,Prod.ext (by simp [hx]) ?_⟩
    simp only [Prod.smul_snd,smul_eq_mul]
    field_simp
    linarith

namespace Polygon
variable {ι : Type} [Fintype ι] (P : Polygon ι)

lemma edge_ne (i : ι) (hp : 0 < P.twice) : P.edge i ≠ 0 := by
  intro h
  have e : P.v (P.next i) = P.v i := sub_eq_zero.mp h
  have hall (j : ι) : j = i := by
    by_contra hne
    have hs := P.separate i j (Ne.symm hne)
    simp [e,tri,det] at hs
  have hz : P.twice = 0 := by
    refine sum_eq_zero fun j _ => ?_
    rw [hall j,e]
    simp [det,mul_comm]
  linarith

lemma opposite {i j : ι} (hne : i ≠ j) (h : det (P.edge i) (P.edge j) = 0) :
    ∃ r : ℝ, 0 < r ∧ P.edge j = (-r) • P.edge i := by
  have hne' : P.edge i ≠ 0 := by
    intro he
    have e := P.separate i j hne
    simp [tri,show P.v (P.next i) = P.v i from sub_eq_zero.mp he,det] at e
  obtain ⟨r,hr⟩ := parallel hne' h
  have hi : 0 < P.ht i (P.v j) := by
    have hs : 0 < P.ht i (P.v j)+P.ht i (P.v (P.next j)) := P.separate i j hne
    linarith [P.delta i j]
  have hj : 0 < P.ht j (P.v i) := by
    have hs : 0 < P.ht j (P.v i)+P.ht j (P.v (P.next i)) := P.separate j i (Ne.symm hne)
    have h' : det (P.edge j) (P.edge i) = 0 := by unfold det at *; linarith
    linarith [P.delta j i]
  have he : P.ht j (P.v i) = -r * P.ht i (P.v j) := by
    change det (P.edge j) (P.v i-P.v j) = -r * det (P.edge i) (P.v j-P.v i)
    rw [hr]
    simp [det]
    ring
  exact ⟨-r,pos_of_mul_pos_left (he ▸ hj) hi.le,by simpa using hr⟩

def Long (i : ι) := ∃ j : ι, ∃ r : ℝ, 0 < r ∧ r < 1 ∧ P.edge j = (-r) • P.edge i
def lenSq (x : V) := x.1^2 + x.2^2
def Distinct := Function.Injective fun i => lenSq (P.edge i)

lemma no_both {i j : ι} (hne : i ≠ j) (h : det (P.edge i) (P.edge j) = 0)
    (hp : 0 < P.twice) (hi : P.Long i) : ¬P.Long j := by
  obtain ⟨r,hr,he⟩ := P.opposite hne h
  obtain ⟨k,s,hs,hs',he'⟩ := hi
  have uniq {a b : ι} {p q : ℝ} (h1 : 0 < p) (h2 : 0 < q)
      (h3 : P.edge b = (-p) • P.edge a)
      (h4 : P.edge a = (-q) • P.edge i) :
      b = i := by
    by_contra e
    rw [h4,smul_smul,neg_mul_neg] at h3
    have h5 : det (P.edge i) (P.edge b) = 0 := by rw [h3]; simp [det]; ring
    obtain ⟨l,hl,heq⟩ := P.opposite (Ne.symm e) h5
    have hz := sub_eq_zero.mpr (h3.symm.trans heq)
    rw [← sub_smul,smul_eq_zero] at hz
    linarith [hz.resolve_right (P.edge_ne i hp),mul_pos h1 h2]
  have hkj : k = j := by
    by_contra e
    have h1 : det (P.edge k) (P.edge j) = 0 := by rw [he',he,det_scale];simp [det,mul_comm]
    obtain ⟨l,hl,h2⟩ := P.opposite e h1
    exact hne (uniq hl hs h2 he').symm
  subst k
  have er : r = s := by
    have hz := sub_eq_zero.mpr (he.symm.trans he')
    rw [← sub_smul,smul_eq_zero] at hz
    linarith [hz.resolve_right (P.edge_ne i hp)]
  rintro ⟨m,t,ht,ht',he''⟩
  have hmi := uniq ht hr he'' he
  rw [hmi,he,smul_smul,neg_mul_neg] at he''
  have hz : ((1:ℝ) - t*r) • P.edge i = 0 := by rw [sub_smul,one_smul,← he'',sub_self]
  rw [smul_eq_zero] at hz
  nlinarith [hz.resolve_right (P.edge_ne i hp)]

lemma one_long {i j : ι} (hne : i ≠ j) (h : det (P.edge i) (P.edge j) = 0)
    (hd : P.Distinct) : P.Long i ∨ P.Long j := by
  obtain ⟨r,hr,he⟩ := P.opposite hne h
  rcases lt_trichotomy r 1 with e|e|e
  · exact .inl ⟨j,r,hr,e,he⟩
  · subst r
    exact False.elim (hne (hd (by simp [he,lenSq])))
  · exact .inr ⟨i,r⁻¹,inv_pos.mpr hr,inv_lt_one_of_one_lt₀ e,by
      rw [he,smul_smul,neg_mul_neg,inv_mul_cancel₀ hr.ne',one_smul]⟩

lemma small_piece (hg : ∀ i, Grid (P.edge i)) (i : ι) (hi : P.Long i) :
    ∃ r : ℝ, 0 < r ∧ 2*r ≤ 1 ∧ Grid (r • P.edge i) := by
  obtain ⟨j,s,hs,hs',he⟩ := hi
  by_cases h : 2*s ≤ 1
  · exact ⟨s,hs,h,by simpa [he] using (hg j).neg⟩
  · exact ⟨1-s,by linarith,by linarith,by
      have e : (1-s) • P.edge i = P.edge i + P.edge j := by rw [he,sub_smul,one_smul,neg_smul,sub_eq_add_neg]
      rw [e]
      exact (hg i).add (hg j)⟩

end Polygon
variable {ι : Type}

structure Pack (s : Finset ι) (u : ι → V) : Prop where
  grid : ∀ i ∈ s, Grid (u i)
  nz : ∀ i ∈ s, u i ≠ 0
  diff : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → det (u i) (u j) ≠ 0

def zone (s : Finset ι) (u : ι → V) := ∑ i ∈ s, ∑ j ∈ s, |det (u i) (u j)|

lemma zone_nn (s : Finset ι) (u : ι → V) : 0 ≤ zone s u :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _

lemma weight_eq [Fintype ι] (s : Finset ι) (u : ι → V) (a : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hz : ∀ i, i ∉ s → a i = 0) :
    mix univ u a a = zone s (fun i => a i • u i) := by
  unfold mix zone
  rw [← sum_subset (subset_univ s) (fun i _ hi => by simp [hz i hi])]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_subset (subset_univ s) (fun j _ hj => by simp [hz j hj])]
  refine sum_congr rfl fun j _ => ?_
  rw [det_scale,abs_mul,abs_of_nonneg (mul_nonneg (ha i) (ha j))]

lemma double_weight [Fintype ι] (u : ι → V) (b : ι → ℝ) :
    √(mix univ u (fun i => 2*b i) (fun i => 2*b i)) = 2 * √(mix univ u b b) := by
  have he : mix univ u (fun i => 2*b i) (fun i => 2*b i) = 2^2 * mix univ u b b := by
    unfold mix
    simp only [mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring
  rw [he,sqrt_mul (by norm_num),sqrt_sq (by norm_num)]

namespace Polygon
variable [Fintype ι] (P : Polygon ι)

/-- Splitting into grid generators, with no opposite vectors within each group. -/
theorem split (hp : 0 < P.twice) (hg : ∀ i, Grid (P.edge i)) (hd : P.Distinct) :
    ∃ (S T : Finset ι) (u v : ι → V), #S + #T = Fintype.card ι ∧
    Pack S u ∧ Pack T v ∧
    (√(zone S u) + 2 * √(zone T v))^2 ≤ 6 * P.twice := by
  classical
  let S := univ.filter fun i => ¬ P.Long i
  let T := univ.filter P.Long
  let a (i) : ℝ := if P.Long i then 0 else 1
  have ex (i : ι) : ∃ r : ℝ, (P.Long i → 0 < r ∧ 2*r ≤ 1 ∧ Grid (r • P.edge i)) ∧
      (¬ P.Long i → r = 0) := by
    by_cases h : P.Long i
    · obtain ⟨r,hr⟩ := P.small_piece hg i h
      exact ⟨r,fun _ => hr,fun e => (e h).elim⟩
    · exact ⟨0,fun e => (h e).elim,fun _ => rfl⟩
  choose b hb using ex
  have ha0 (i) : 0 ≤ a i := by unfold a; split <;> norm_num
  have hb0 (i) : 0 ≤ b i := by
    by_cases h : P.Long i
    · exact ((hb i).1 h).1.le
    · exact ((hb i).2 h).ge
  have hx (i) : a i + 2*b i ≤ 1 := by
    by_cases h : P.Long i
    · simpa [a,h] using ((hb i).1 h).2.1
    · simp [a,h,(hb i).2 h]
  have hs {i} (hi : i ∈ S) : ¬P.Long i := (mem_filter.mp hi).2
  have ht {i} (hi : i ∈ T) : P.Long i := (mem_filter.mp hi).2
  refine ⟨S,T,fun i => a i • P.edge i,fun i => b i • P.edge i,?_,?_,?_,?_⟩
  · have hc := sum_filter_add_sum_filter_not (univ : Finset ι) P.Long (fun _ => (1:ℕ))
    simpa [S,T,add_comm] using hc
  · constructor
    · intro i hi
      simpa [a,hs hi] using hg i
    · intro i hi
      simpa [a,hs hi] using P.edge_ne i hp
    · intro i hi j hj hne
      simp only [a,if_neg (hs hi),if_neg (hs hj),one_smul]
      exact fun e => (P.one_long hne e hd).elim (hs hi) (hs hj)
  · constructor
    · exact fun i hi => ((hb i).1 (ht hi)).2.2
    · exact fun i hi => smul_ne_zero ((hb i).1 (ht hi)).1.ne' (P.edge_ne i hp)
    · intro i hi j hj hne
      rw [det_scale]
      exact mul_ne_zero (mul_ne_zero ((hb i).1 (ht hi)).1.ne' ((hb j).1 (ht hj)).1.ne')
        (fun e => P.no_both hne e hp (ht hi) (ht hj))
  · rw [← weight_eq S P.edge a ha0 (by simp [a,S]),
        ← weight_eq T P.edge b hb0 (by simpa [T] using fun i => (hb i).2), ← double_weight]
    apply (zonotope_sum univ P.edge (fun i _ => P.edge_ne i hp)
      (fun i _ => ha0 i) (fun i _ => mul_nonneg (by norm_num) (hb0 i))).trans
    apply le_trans _ (P.difference_bound hp)
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    exact mul_le_of_le_one_left (abs_nonneg _) (mul_le_one₀ (hx i)
      (add_nonneg (ha0 j) (mul_nonneg (by norm_num) (hb0 j))) (hx j))

#print axioms split
end Polygon
end Plane
end

/-! ## 4　格向量的定向、排序与闭合 -/
section
open Finset
namespace Plane

variable {ι : Type}

lemma sum_grid (s : Finset ι) (u : ι → V) (h : ∀ i ∈ s, Grid (u i)) :
    Grid (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,0,by simp; rfl⟩
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self i s)).add (ih fun j hj => h j (mem_insert_of_mem hj))

lemma det_sum (s : Finset ι) (v : V) (u : ι → V) :
    det v (∑ i ∈ s, u i) = ∑ i ∈ s, det v (u i) := by
  simp [det,Prod.fst_sum,Prod.snd_sum,mul_sum,sum_sub_distrib]

lemma telescope (s : Finset ι) (k : ι → ℝ) (u : ι → V) (hk : Function.Injective k)
    (f : V → ℝ) :
    ∑ i ∈ s, (f ((∑ j ∈ s with k j < k i, u j) + u i) - f (∑ j ∈ s with k j < k i, u j)) =
      f (∑ j ∈ s, u j) - f 0 := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : s.Nonempty
    · obtain ⟨m,hm,hm'⟩ := exists_max_image s k h
      have top : s.filter (fun j => k j < k m) = s.erase m := by
        ext j
        simp only [mem_filter,mem_erase]
        exact ⟨fun ⟨hj,e⟩ => ⟨fun he => e.ne (congrArg k he),hj⟩, fun ⟨e,hj⟩ =>
          ⟨hj,lt_of_le_of_ne (hm' j hj) (fun he => e (hk he))⟩⟩
      have low (i : ι) (hi : i ∈ s.erase m) :
          s.filter (fun j => k j < k i) = (s.erase m).filter (fun j => k j < k i) := by
        ext j
        simp only [mem_filter,mem_erase]
        exact ⟨fun ⟨hj,e⟩ => ⟨⟨fun he => (lt_of_lt_of_le e
          (hm' i (mem_of_mem_erase hi))).ne (congrArg k he),hj⟩,e⟩, fun h => ⟨h.1.2,h.2⟩⟩
      rw [← sum_erase_add _ _ hm, top,sum_erase_add _ _ hm]
      have hrec := ih (s.erase m) (erase_ssubset hm)
      rw [sum_congr (s₁ := s.erase m) rfl (fun i hi =>
        show f ((∑ j ∈ s with k j < k i, u j) + u i) - f (∑ j ∈ s with k j < k i, u j) =
          f ((∑ j ∈ s.erase m with k j < k i, u j) + u i) -
          f (∑ j ∈ s.erase m with k j < k i, u j) by rw [low i hi]), hrec]
      ring
    · simp [not_nonempty_iff_eq_empty.mp h]

lemma close_perm [Fintype ι] (a b : ι → V) (h : ∀ f : V → ℝ, ∑ i, f (a i) = ∑ i, f (b i)) :
    ∃ σ : Equiv.Perm ι, ∀ i, a (σ i) = b i := by
  classical
  have card (v : V) : Fintype.card {i // b i = v} = Fintype.card {i // a i = v} := by
    rw [Fintype.card_subtype,Fintype.card_subtype]
    have e := h (fun w => if w = v then 1 else 0)
    simp only [← sum_filter,sum_const,nsmul_eq_mul,mul_one] at e
    exact_mod_cast e.symm
  let e (v : V) := Fintype.equivOfCardEq (card v)
  refine ⟨(Equiv.sigmaFiberEquiv b).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv a)), fun i => ?_⟩
  exact (e (b i) ⟨i,rfl⟩).property

structure Fan (ι : Type) where
  u : ι → V
  k : ι → ℝ
  grid : ∀ i, Grid (u i)
  inj : Function.Injective k
  order (i j) : k i < k j → 0 < det (u i) (u j)

lemma orient [Fintype ι] (u : ι → V) (hu : Pack univ u) :
    ∃ F : Fan ι, zone univ F.u = zone univ u := by
  obtain ⟨t,ht⟩ := generic_axis univ u hu.nz
  let v (i : ι) := if 0 < project t (u i) then u i else -u i
  have hp (i) : 0 < project t (v i) := by
    unfold v
    split
    · assumption
    · have hz := ht i (mem_univ _)
      simp [project] at *
      by_contra! ha
      apply hz
      linarith
  have he (i j) : |det (v i) (v j)| = |det (u i) (u j)| := by
    unfold v
    split <;> split <;> simp [det] <;> rw [abs_sub_comm] <;> congr 1 <;> ring
  let k (i) := (v i).2 / project t (v i)
  have hd (i j) : det (v i) (v j) = project t (v i) * project t (v j) * (k j - k i) := by
    have h := hp i
    have g := hp j
    unfold k
    field_simp
    simp [project,det]
    ring
  have hi : Function.Injective k := by
    intro i j h
    by_contra hne
    apply hu.diff i (mem_univ _) j (mem_univ _) hne
    apply abs_eq_zero.mp
    rw [← he,hd,h,sub_self,mul_zero,abs_zero]
  have hg (i) : Grid (v i) := by
    unfold v
    split
    · exact hu.grid i (mem_univ _)
    · exact (hu.grid i (mem_univ _)).neg
  have hord (i j) (h : k i < k j) : 0 < det (v i) (v j) := by
    rw [hd]
    exact mul_pos (mul_pos (hp i) (hp j)) (sub_pos.mpr h)
  exact ⟨⟨v,k,hg,hi,hord⟩,sum_congr rfl fun i _ => sum_congr rfl fun j _ => he i j⟩
end Plane
end

/-! ## 5　将线段和实现为格点多边形并计算鞋带面积 -/
section
open Finset
namespace Plane
namespace Fan

variable {ι : Type} [Fintype ι] (F : Fan ι)
def total := ∑ i, F.u i
def p (i : ι) := ∑ j with F.k j < F.k i, F.u j
def a (x : ι × Bool) := if x.2 then F.p x.1 else F.total - F.p x.1
def e (x : ι × Bool) := if x.2 then F.u x.1 else -F.u x.1
def b (x : ι × Bool) := F.a x + F.e x

lemma cycle : ∃ σ : Equiv.Perm (ι × Bool), ∀ x, F.a (σ x) = F.b x := by
  apply close_perm
  intro f
  rw [← sub_eq_zero, ← sum_sub_distrib, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,b,e,a,if_true,Bool.false_eq_true,if_false]
  have h1 : ∑ i, (f (F.p i + F.u i) - f (F.p i)) = f F.total - f 0 :=
    telescope univ F.k F.u F.inj f
  have h2 : ∑ i, (f (F.total - (F.p i + F.u i)) - f (F.total - F.p i)) =
      f (F.total - F.total) - f (F.total - 0) := telescope univ F.k F.u F.inj
        (fun x => f (F.total - x))
  simp only [sum_sub_distrib,sub_self,sub_zero,sub_add_eq_sub_sub] at h1 h2
  simp only [sum_add_distrib,sum_sub_distrib,← sub_eq_add_neg]
  linarith

lemma base (i : ι) : det (F.u i) (F.p i) = ∑ j, min 0 (det (F.u i) (F.u j)) := by
  rw [p,det_sum,sum_filter]
  refine sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy (F.k j) (F.k i) with h|h|h
  · have he := F.order j i h
    rw [if_pos h,min_eq_right]
    unfold det at *
    linarith
  · rw [F.inj h]
    simp [det,mul_comm]
  · rw [if_neg h.not_gt,min_eq_left (F.order i j h).le]

lemma low (i : ι) (s : Finset ι) : det (F.u i) (F.p i) ≤ det (F.u i) (∑ j ∈ s, F.u j) := by
  classical
  rw [F.base,det_sum]
  conv_rhs => rw [← show univ.filter (fun j => j ∈ s) = s by ext; simp, sum_filter]
  apply sum_le_sum
  intro j _
  split
  · exact min_le_right _ _
  · exact min_le_left _ _

lemma at_p (i j : ι) : det (F.u i) (F.p i) ≤ det (F.u i) (F.p j) := F.low i _

lemma at_c (i j : ι) : det (F.u i) (F.p i) ≤ det (F.u i) (F.total - F.p j) := by
  classical
  conv_rhs => unfold total p
  rw [ ← sum_sdiff_eq_sub (subset_univ _)]
  exact F.low i _

lemma support (x y : ι × Bool) : 0 ≤ tri (F.a x) (F.b x) (F.a y) := by
  obtain ⟨i,_|_⟩ := x <;> obtain ⟨j,_|_⟩ := y <;>
    simp [tri,b,a,e,det] <;>
    have h := F.at_p i j <;> have g := F.at_c i j <;>
    simp [det] at h g <;> linarith

lemma width (i : ι) : det (F.u i) F.total - 2*det (F.u i) (F.p i) =
    ∑ j, |det (F.u i) (F.u j)| := by
  rw [F.base,total,det_sum,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rcases le_total (det (F.u i) (F.u j)) 0 with h|h
  · rw [min_eq_right h,abs_of_nonpos h]; ring
  · rw [min_eq_left h,abs_of_nonneg h]; ring

omit [Fintype ι] in
lemma cross {i j : ι} (h : i ≠ j) : det (F.u i) (F.u j) ≠ 0 := by
  rcases lt_or_gt_of_ne (F.inj.ne h) with e|e
  · exact (F.order i j e).ne'
  · have hh := F.order j i e
    unfold det at *
    intro he
    linarith

lemma width_pos (h : 2 ≤ Fintype.card ι) (i : ι) :
    0 < det (F.u i) F.total - 2*det (F.u i) (F.p i) := by
  haveI : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp h
  obtain ⟨j,hj⟩ := exists_ne i
  rw [F.width]
  exact sum_pos' (fun _ _ => abs_nonneg _) ⟨j,mem_univ _,abs_pos.mpr (F.cross hj.symm)⟩

lemma separate (h : 2 ≤ Fintype.card ι) (σ : Equiv.Perm (ι × Bool))
    (he : ∀ x, F.a (σ x) = F.b x) (x y : ι × Bool) (hne : x ≠ y) :
    0 < tri (F.a x) (F.b x) (F.a y) + tri (F.a x) (F.b x) (F.b y) := by
  have h1 := F.support x y
  have h2 := F.support x (σ y)
  rw [he] at h2
  by_contra! hz
  have eq : det (F.e x) (F.e y) = 0 := by
    have hh : det (F.e x) (F.e y) = tri (F.a x) (F.b x) (F.b y) - tri (F.a x) (F.b x) (F.a y) := by
      simp [tri,b,det]
      ring
    linarith
  obtain ⟨i,c⟩ := x
  obtain ⟨j,d⟩ := y
  by_cases hij : i = j
  · subst j
    have hp := F.width_pos h i
    cases c <;> cases d <;> first | exact (hne rfl).elim | (simp [a,b,e,tri,det] at hz hp; linarith)
  · apply F.cross hij
    cases c <;> cases d <;> simp [det,e] at eq ⊢ <;> linarith

lemma grid_a (x : ι × Bool) : Grid (F.a x) := by
  have hp : Grid (F.p x.1) := sum_grid _ _ fun i _ => F.grid i
  have ht : Grid F.total := sum_grid _ _ fun i _ => F.grid i
  unfold a
  split
  · exact hp
  · rw [sub_eq_add_neg]; exact ht.add hp.neg

theorem realize (h : 2 ≤ Fintype.card ι) :
    ∃ P : Polygon (ι × Bool), (∀ i, Grid (P.v i)) ∧ P.twice = zone univ F.u := by
  obtain ⟨σ,he⟩ := F.cycle
  let Q : Polygon (ι × Bool) := {
    v := F.a, next := σ
    support := fun i j => by rw [he]; exact F.support i j
    separate := fun i j hne => by rw [he,he]; exact F.separate h σ he i j hne }
  refine ⟨Q,F.grid_a,?_⟩
  change (∑ x, det (F.a x) (F.a (σ x))) = _
  simp only [he,Fintype.sum_prod_type,Fintype.sum_bool]
  apply sum_congr rfl
  intro i _
  rw [← F.width]
  simp [b,a,e,det]
  ring
end Fan
variable {ι : Type}

theorem Pack.polygon {s : Finset ι} {u : ι → V} (h : Pack s u) (hs : 2 ≤ #s) :
    ∃ P : Polygon (↥s × Bool), (∀ i, Grid (P.v i)) ∧ P.twice = zone s u := by
  classical
  let v (i : ↥s) := u i
  have hv : Pack univ v := ⟨fun i _ => h.grid _ i.property,fun i _ => h.nz _ i.property,
    fun i _ j _ he => h.diff _ i.property _ j.property (fun e => he (Subtype.ext e))⟩
  obtain ⟨F,hF⟩ := orient v hv
  obtain ⟨P,hP,hz⟩ := F.realize (by simpa using hs)
  refine ⟨P,hP,hz.trans (hF.trans ?_)⟩
  unfold zone
  rw [sum_subtype s (fun _ => Iff.rfl)]
  exact sum_congr rfl fun i _ => (sum_subtype s (fun _ => Iff.rfl)
    (fun j => |det (u i) (u j)|)).symm
#print axioms Pack.polygon
end Plane
end

/-! ## 6　有限比较与渐近转移 -/
section
open Finset Real Filter Topology
namespace Plane

lemma cubic_min (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    4*(x^2+y^2)^3 ≤ 5*(x^3+2*y^3)^2 := by
  have hz : 0 ≤ (x-2*y)^2 * (x^4+4*x^3*y+4*x*y^3+4*y^4) := by positivity
  linarith

lemma lower_algebra {x y A B C a n : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a)
    (hn : n ≤ x+y) (hA : 16*a*x^3 ≤ A) (hB : 16*a*y^3 ≤ B)
    (hC : (√A+2*√B)^2 ≤ 6*C) : 32/15 * a * n^3 ≤ C := by
  have e {r D : ℝ} (hr : 0 ≤ r) (hd : 16*a*r^3 ≤ D) : 4*√a*(√r)^3 ≤ √D := by
    apply le_sqrt_of_sq_le
    calc
      _ = 16*a*r^3 := by
        rw [mul_pow,mul_pow,sq_sqrt ha,← pow_mul,show 3*2 = 2*3 by rfl,pow_mul,sq_sqrt hr]
        norm_num
      _ ≤ _ := hd
  have ee := cubic_min (√x) (√y) (sqrt_nonneg _) (sqrt_nonneg _)
  rw [sq_sqrt hx,sq_sqrt hy] at ee
  have e1 : 4*n^3 ≤ 5*((√x)^3+2*(√y)^3)^2 := by
    by_cases hn' : 0 ≤ n
    · apply le_trans _ ee
      gcongr
    · have h3 : n^3 ≤ 0 := by nlinarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hn') (sq_nonneg n)]
      exact le_trans (by linarith : 4*n^3 ≤ 0) (by positivity)
  have e2 : (4*√a*((√x)^3+2*(√y)^3))^2 ≤ (√A+2*√B)^2 := by
    apply pow_le_pow_left₀ (by positivity) _ 2
    linarith [e hx hA,e hy hB]
  rw [mul_pow,mul_pow,sq_sqrt ha] at e2
  linarith [mul_le_mul_of_nonneg_left e1 ha]

/-- A lower bound for arbitrary lattice polygons, for all orders at least m. -/
def Ordinary (a : ℝ) (m : ℕ) : Prop :=
  ∀ {κ : Type} [Fintype κ] (Q : Polygon κ), (∀ i, Grid (Q.v i)) →
    m ≤ Fintype.card κ → 2*a*(Fintype.card κ : ℝ)^3 ≤ Q.twice

def keep (m r : ℕ) : ℕ := if m ≤ 2*r then r else 0

lemma keep_bound (m r : ℕ) : r ≤ keep m r + m/2 := by unfold keep; split <;> omega

lemma zone_bound {m : ℕ} {a : ℝ} (hm : 3 ≤ m) (h : Ordinary a m)
    {ι : Type} {s : Finset ι} {u : ι → V} (hu : Pack s u) :
    16*a*(keep m #s : ℝ)^3 ≤ zone s u := by
  unfold keep
  split
  next hms =>
    obtain ⟨Q,hQ,hz⟩ := hu.polygon (by omega)
    have e : Fintype.card (↥s × Bool) = 2*#s := by simp [mul_comm]
    have he := h Q hQ (e.symm ▸ hms)
    rw [hz,e] at he
    push_cast at he
    linarith
  next => simpa using zone_nn s u

/-- Finite comparison, including classes with fewer than two directions. -/
theorem finite_gap {a : ℝ} {m : ℕ} (hm : 3 ≤ m) (ha : 0 ≤ a) (h : Ordinary a m)
    {ι : Type} [Fintype ι] (P : Polygon ι) (hp : 0 < P.twice)
    (hg : ∀ i, Grid (P.v i)) (hd : P.Distinct) :
    (32/15 : ℝ)*a*((Fintype.card ι : ℝ)-m)^3 ≤ P.twice := by
  have eg (i : ι) : Grid (P.edge i) := by
    rw [Polygon.edge,sub_eq_add_neg]
    exact (hg _).add (hg i).neg
  obtain ⟨S,T,u,v,hc,hs,ht,hz⟩ := P.split hp eg hd
  apply lower_algebra (by positivity) (by positivity) ha _ (zone_bound hm h hs) (zone_bound hm h ht) hz
  have h' : Fintype.card ι ≤ keep m #S + keep m #T + m := by
    have := keep_bound m #S
    have := keep_bound m #T
    omega
  exact sub_le_iff_le_add.mpr (by exact_mod_cast h')

#print axioms finite_gap

def LowerModel (A : ℕ → ℝ) : Prop :=
  ∀ {κ : Type} [Fintype κ] (Q : Polygon κ), (∀ i, Grid (Q.v i)) →
    3 ≤ Fintype.card κ → 2*A (Fintype.card κ) ≤ Q.twice

/-- The comparison requires only the ordinary asymptotic and no limit for B. -/
theorem eventual_gap_of_lower {A : ℕ → ℝ} {α c : ℝ} (hA : LowerModel A) (hp : 0 < α)
    (hl : ∀ d < α, ∀ᶠ n : ℕ in atTop, d ≤ A n / (n:ℝ)^3) (hc : c < 16/15*α) :
    ∃ M : ℕ, ∀ {ι : Type} [Fintype ι] (P : Polygon ι), M ≤ Fintype.card ι →
      0 < P.twice → (∀ i, Grid (P.v i)) → P.Distinct →
        c * (Fintype.card ι : ℝ)^3 < P.twice / 2 := by
  obtain ⟨a,ha,hα⟩ := exists_between (max_lt hp (by linarith : c*15/16 < α))
  have ha' : 0 < a := (le_max_left _ _).trans_lt ha
  have ha'' : c < 16/15*a := by linarith [(le_max_right _ _).trans_lt ha]
  obtain ⟨m,hm⟩ := eventually_atTop.mp
    ((hl a hα).and (eventually_ge_atTop 3))
  have hm' := (hm m le_rfl).2
  have ho : Ordinary a m := by
    intro κ inst Q hg hq
    obtain ⟨h1,h2⟩ := hm (Fintype.card κ) hq
    have hk : 0 < Fintype.card κ := by omega
    have h3 := (le_div_iff₀ (by positivity : (0:ℝ) < (Fintype.card κ : ℝ)^3)).mp h1
    linarith [hA Q hg h2]
  have lim : Tendsto (fun n : ℕ => 16/15 * a * (1-(m:ℝ)/n)^3) atTop (𝓝 (16/15*a)) := by
    have h0 : Tendsto (fun n : ℕ => (m:ℝ) / n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using (tendsto_const_nhds (x := 16/15*a)).mul
      (((tendsto_const_nhds (x := (1:ℝ))).sub h0).pow 3)
  obtain ⟨M,hM⟩ := eventually_atTop.mp
    (((tendsto_const_nhds (x := c)).eventually_lt lim ha'').and (eventually_gt_atTop 0))
  refine ⟨M,?_⟩
  intro ι inst P hn hpos hg hd
  obtain ⟨h1,h2⟩ := hM (Fintype.card ι) hn
  have h3 := mul_lt_mul_of_pos_right h1 (show (0:ℝ) < (Fintype.card ι : ℝ)^3 by positivity)
  have hn0 : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  rw [mul_assoc (16/15*a),← mul_pow, sub_mul, one_mul, div_mul_cancel₀ _ hn0] at h3
  linarith [finite_gap hm' ha'.le ho P hpos hg hd]
theorem eventual_gap {A : ℕ → ℝ} {α c : ℝ} (hA : LowerModel A) (hp : 0 < α)
    (hl : Tendsto (fun n : ℕ => A n / (n:ℝ)^3) atTop (𝓝 α)) (hc : c < 16/15*α) :
    ∃ M : ℕ, ∀ {ι : Type} [Fintype ι] (P : Polygon ι), M ≤ Fintype.card ι →
      0 < P.twice → (∀ i, Grid (P.v i)) → P.Distinct →
        c * (Fintype.card ι : ℝ)^3 < P.twice / 2 :=
  eventual_gap_of_lower hA hp (fun _ e => hl.eventually_const_le e) hc

#print axioms eventual_gap
end Plane
end

/-! ## 7　格点剪切消去等长 -/
section
open Finset Filter
namespace Plane

def shear (t : ℝ) (x : V) : V := (x.1+t*x.2,x.2)
lemma shear_sub (t : ℝ) (x y : V) : shear t x - shear t y = shear t (x-y) := by
  ext <;> simp [shear]
  ring
lemma shear_det (t : ℝ) (x y : V) : det (shear t x) (shear t y) = det x y := by
  simp [det,shear]; ring
lemma shear_tri (t : ℝ) (x y z : V) :
    tri (shear t x) (shear t y) (shear t z) = tri x y z := by
  rw [tri,shear_sub,shear_sub,shear_det]; rfl

lemma Grid.shear_nat {x : V} (h : Grid x) (n : ℕ) : Grid (shear n x) := by
  obtain ⟨a,b,rfl⟩ := h
  exact ⟨a+n*b,b,by simp [shear]⟩

namespace Polygon

lemma unique_length {u v : V} (hu : u ≠ v) (hv : u ≠ -v) :
    ∀ᶠ n : ℕ in atTop, lenSq (shear n u) ≠ lenSq (shear n v) := by
  by_contra h
  rw [eventually_atTop] at h
  push_neg at h
  obtain ⟨a,_,ha⟩ := h 0
  obtain ⟨b,hab,hb⟩ := h (a+1)
  obtain ⟨c,hbc,hc⟩ := h (b+1)
  have h1 : (a:ℝ) < b := by exact_mod_cast (by omega : a < b)
  have h2 : (b:ℝ) < c := by exact_mod_cast (by omega : b < c)
  simp only [lenSq,shear] at ha hb hc
  have line {r s : ℝ} (h : r < s)
      (hr : (u.1+r*u.2)^2+u.2^2 = (v.1+r*v.2)^2+v.2^2)
      (hs : (u.1+s*u.2)^2+u.2^2 = (v.1+s*v.2)^2+v.2^2) :
      2*(u.1*u.2-v.1*v.2)+(r+s)*(u.2^2-v.2^2) = 0 := by
    apply (mul_eq_zero.mp (show (s-r)*(2*(u.1*u.2-v.1*v.2)+(r+s)*(u.2^2-v.2^2)) = 0 by
      linarith)).resolve_left (sub_ne_zero.mpr h.ne')
  have l1 := line h1 ha hb
  have l2 := line h2 hb hc
  have e2 : u.2^2 = v.2^2 := by
    apply sub_eq_zero.mp
    exact (mul_eq_zero.mp (show ((c:ℝ)-a)*(u.2^2-v.2^2) = 0 by linarith)).resolve_left
      (sub_ne_zero.mpr (h1.trans h2).ne')
  have ex : u.1*u.2 = v.1*v.2 := by rw [e2] at l1; linarith
  have e1 : u.1^2 = v.1^2 := by
    linarith [congrArg (fun z : ℝ => (a:ℝ)*z) ex,congrArg (fun z : ℝ => (a:ℝ)^2*z) e2]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e1 with e|e <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e2 with f|f
  · exact hu (Prod.ext e f)
  · rw [e,f] at ex
    rcases mul_eq_zero.mp (show v.1*v.2=0 by linarith) with h|h
    · exact hv (Prod.ext (by simp [e,h]) f)
    · exact hu (Prod.ext e (by simp [f,h]))
  · rw [e,f] at ex
    rcases mul_eq_zero.mp (show v.1*v.2=0 by linarith) with h|h
    · exact hu (Prod.ext (by simp [e,h]) f)
    · exact hv (Prod.ext e (by simp [f,h]))
  · exact hv (Prod.ext e f)

variable {ι : Type} [Fintype ι] (P : Polygon ι)

def sheared (t : ℝ) : Polygon ι where
  v i := shear t (P.v i)
  next := P.next
  support i j := by rw [shear_tri]; exact P.support i j
  separate i j h := by rw [shear_tri,shear_tri]; exact P.separate i j h

lemma edge_injective (hp : 0 < P.twice) : Function.Injective P.edge := by
  intro i j h
  by_contra e
  have hd : det (P.edge i) (P.edge j) = 0 := by rw [h]; simp [det,mul_comm]
  obtain ⟨r,hr,he⟩ := P.opposite e hd
  have eq : ((1:ℝ)- -r) • P.edge i = 0 := by rw [sub_smul,one_smul,← he,h,sub_self]
  exact (smul_eq_zero.mp eq).elim (fun h0 => by linarith) (P.edge_ne i hp)

theorem distinct_by_shear (hp : 0 < P.twice) (hg : ∀ i, Grid (P.v i))
    (hn : ∀ i j, i ≠ j → P.edge i ≠ -P.edge j) :
    ∃ n : ℕ, (P.sheared n).Distinct ∧ (P.sheared n).twice = P.twice ∧
    ∀ i, Grid ((P.sheared n).v i) := by
  have H : ∀ᶠ n : ℕ in atTop, ∀ i j, i ≠ j →
      lenSq (shear n (P.edge i)) ≠ lenSq (shear n (P.edge j)) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : i = j
    · exact Eventually.of_forall fun _ e => (e h).elim
    · exact (unique_length ((P.edge_injective hp).ne h) (hn _ _ h)).mono fun _ he _ => he
  obtain ⟨n,h⟩ := H.exists
  refine ⟨n,?_,?_,fun i => (hg i).shear_nat n⟩
  · intro i j he
    by_contra hij
    apply h i j hij
    simpa only [edge,sheared,shear_sub] using he
  · exact sum_congr rfl fun i _ => shear_det _ _ _

#print axioms distinct_by_shear
end Polygon
end Plane
end

/-! ## 8　每种边数上的抛物线构造 -/
section
open Finset
namespace Plane
namespace Parabola
variable {n : ℕ}

def v (i : Fin (n+1)) : V := (i.val,(i.val:ℝ)^2)
abbrev rot (i : Fin (n+1)) := finRotate (n+1) i

lemma step (i : Fin (n+1)) :
    ((rot i).val = i.val+1 ∧ i.val < n) ∨ ((rot i).val = 0 ∧ i.val = n) := by
  obtain ⟨i,hi⟩ := i
  by_cases h : i < n
  · exact Or.inl ⟨congrArg Fin.val (finRotate_of_lt h),h⟩
  · have e : i = n := by omega
    subst i
    exact Or.inr ⟨congrArg Fin.val (finRotate_last' (n:=n)),rfl⟩

lemma strict {i j : Fin (n+1)} (hi : j ≠ i) (hj : j ≠ rot i) :
    0 < tri (v i) (v (rot i)) (v j) := by
  have e : tri (v i) (v (rot i)) (v j) =
      ((rot i).val - (i.val:ℝ)) * (j.val - (i.val:ℝ)) * (j.val - ((rot i).val:ℝ)) := by
    simp [tri,det,v]
    ring
  rw [e]
  have ni : j.val ≠ i.val := fun h => hi (Fin.ext h)
  have nj : j.val ≠ (rot i).val := fun h => hj (Fin.ext h)
  have aux {a b : ℕ} (h : a < b) : (a:ℝ) < b := by exact_mod_cast h
  rcases step i with h|h
  · have a := sub_pos.mpr (aux (show i.val < (rot i).val by omega))
    rcases lt_or_gt_of_ne ni with hl|hr
    · exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg a (sub_neg.mpr (aux hl)))
        (sub_neg.mpr (aux (by omega)))
    · exact mul_pos (mul_pos a (sub_pos.mpr (aux hr))) (sub_pos.mpr (aux (by omega)))
  · exact mul_pos (mul_pos_of_neg_of_neg (sub_neg.mpr (aux (by omega)))
      (sub_neg.mpr (aux (by omega)))) (sub_pos.mpr (aux (by omega)))

lemma supp (i j : Fin (n+1)) : 0 ≤ tri (v i) (v (rot i)) (v j) := by
  by_cases hi : j = i
  · simp [hi,tri,det]
  by_cases hj : j = rot i
  · simp [hj,tri,det,mul_comm]
  exact (strict hi hj).le

def poly (hn : 2 ≤ n) : Polygon (Fin (n+1)) where
  v := v
  next := finRotate _
  support := supp
  separate i j h := by
    by_cases e : j = rot i
    · apply add_pos_of_nonneg_of_pos (supp i j)
      apply strict
      · intro f
        have h1 := step i
        have h2 := step j
        have h3 : j.val = (rot i).val := congrArg Fin.val e
        have f' : rot j = i := f
        have h4 : (rot j).val = i.val := congrArg Fin.val f'
        omega
      · exact (finRotate _).injective.ne h.symm
    · exact add_pos_of_pos_of_nonneg (strict h.symm e) (supp i _)

lemma grid_v (hn : 2 ≤ n) (i : Fin (n+1)) : Grid ((poly hn).v i) := by
  exact ⟨i.val,(i.val:ℤ)^2,by simp [poly,v]⟩

lemma bound (hn : 2 ≤ n) : (poly hn).twice ≤ ((n:ℝ)+1)^3 := by
  calc
    _ ≤ ∑ _i : Fin (n+1), ((n:ℝ)+1)^2 := by
      refine sum_le_sum fun i _ => ?_
      change det (v i) (v (rot i)) ≤ _
      simp only [det,v]
      rcases step i with ⟨e,h⟩|⟨e,h⟩
      · have hi : (i.val:ℝ) < n := by exact_mod_cast h
        rw [e,Nat.cast_add,Nat.cast_one]
        nlinarith [sq_nonneg ((i.val:ℝ)-n)]
      · rw [e]; simp; positivity
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; push_cast;ring

lemma x_step (hn : 2 ≤ n) (i : Fin (n+1)) : ((poly hn).edge i).1 = 1 ∨
    ((poly hn).edge i).1 = -(n:ℝ) := by
  change ((rot i).val:ℝ)-i.val = 1 ∨ ((rot i).val:ℝ)-i.val = -n
  rcases step i with ⟨h,_⟩|⟨h,e⟩
  · rw [h];simp
  · rw [h,e]; simp

lemma no_pair (hn : 2 ≤ n) (i j : Fin (n+1)) :
    (poly hn).edge i ≠ -(poly hn).edge j := by
  intro he
  have e : ((poly hn).edge i).1 = -((poly hn).edge j).1 := congrArg Prod.fst he
  have hl : (2:ℝ) ≤ n := by exact_mod_cast hn
  rcases x_step hn i with h|h <;> rcases x_step hn j with g|g <;> linarith

end Parabola

lemma Polygon.positive {ι : Type} [Fintype ι] (P : Polygon ι) (hn : 2 ≤ Fintype.card ι) :
    0 < P.twice := by
  haveI : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp hn
  obtain ⟨i,j,h⟩ := exists_pair_ne ι
  have hs : 0 < P.ht i (P.v j)+P.ht i (P.v (P.next j)) := P.separate i j h
  have ub (k : ι) : P.ht i (P.v k) ≤ P.twice := by
    rw [← P.ht_sum (P.v k)]
    exact single_le_sum (f:=fun x => P.ht x (P.v k)) (fun x _ => P.support x k) (mem_univ _)
  linarith [ub j,ub (P.next j)]

theorem admissible {n : ℕ} (hn : 3 ≤ n) :
    ∃ P : Polygon (Fin n), (∀ i, Grid (P.v i)) ∧ P.Distinct ∧ P.twice ≤ (n:ℝ)^3 := by
  obtain _|n := n
  · omega
  have h : 2 ≤ n := by omega
  let P := Parabola.poly h
  have hp := P.positive (by rw [Fintype.card_fin]; omega)
  obtain ⟨k,hd,he,hg⟩ := P.distinct_by_shear hp (Parabola.grid_v h)
    (fun i j _ => Parabola.no_pair h i j)
  exact ⟨_,hg,hd,he.trans_le (by simpa [P] using Parabola.bound h)⟩
#print axioms admissible
end Plane
end

/-! ## 9　角度排序的面积公式与稳定性 -/
section
open Finset
namespace Plane
def tax (x : V) := |x.1| + |x.2|
def signY (x : V) : ℝ := if 0 ≤ x.2 then 1 else -1
def K (x y : V) := (1+signY x*signY y)*|det x y|
lemma tax_nn (x : V) : 0 ≤ tax x := by unfold tax; positivity
lemma abs_signY (x : V) : |signY x| = 1 := by unfold signY; split <;> norm_num
lemma signY_mul (x : V) : signY x * |x.2| = x.2 := by
  unfold signY
  split
  · rw [abs_of_nonneg (by assumption),one_mul]
  · rw [abs_of_neg (by linarith)]; ring

lemma K_comm (x y : V) : K x y = K y x := by
  have h : det x y = -det y x := by unfold det; ring
  rw [K,K,h,abs_neg,mul_comm (signY x)]

lemma det_le_tax (x y : V) : |det x y| ≤ tax x*tax y := by
  unfold det tax
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul]
  linarith [mul_nonneg (abs_nonneg x.1) (abs_nonneg y.1),
    mul_nonneg (abs_nonneg x.2) (abs_nonneg y.2)]

lemma flip (x z : V) : |signY x - signY z| *|x.2| ≤ 2*tax (x-z) := by
  have ha : |signY x - signY z| ≤ 2 := by
    have := abs_sub (signY x) (signY z)
    rw [abs_signY,abs_signY] at this
    linarith
  by_cases h : signY x = signY z
  · rw [h,sub_self,abs_zero,zero_mul]; exact mul_nonneg (by norm_num) (tax_nn _)
  have he : |x.2| ≤ |x.2-z.2| := by
    unfold signY at h
    split at h <;> split at h <;> try contradiction
    · rw [abs_of_nonneg (by assumption),abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_neg (by linarith),abs_of_neg (by linarith)]; linarith
  exact mul_le_mul ha (he.trans (le_add_of_nonneg_left (abs_nonneg _))) (abs_nonneg _) (by norm_num)

lemma approx (x y : V) : |signY y * |det x y| - |x.1| * y.2| ≤ |x.2| *|y.1| := by
  have he : |x.1| * y.2 = signY y * |x.1*y.2| := by
    rw [abs_mul,mul_left_comm,signY_mul]
  rw [he,← mul_sub,abs_mul,abs_signY,one_mul,← abs_mul]
  apply (abs_abs_sub_abs_le _ _).trans
  unfold det
  rw [sub_right_comm,sub_self,zero_sub,abs_neg]

lemma point_error (x z y : V) :
    |K x y - K z y - ((signY x-signY z)*|x.1|)*y.2| ≤ 4*tax (x-z)*tax y := by
  have e : K x y - K z y - ((signY x-signY z)*|x.1|)*y.2 =
      (signY x-signY z)*(signY y*|det x y|-|x.1| *y.2) +
      (1+signY z*signY y)*(|det x y|-|det z y|) := by unfold K; ring
  have d : det x y - det z y = det (x-z) y := by simp [det]; ring
  have a : |1+signY z*signY y| ≤ 2 := by
    have := abs_add_le 1 (signY z*signY y)
    rw [abs_mul,abs_signY,abs_signY,abs_one] at this
    linarith
  rw [e]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul (1+_)]
  have b := abs_abs_sub_abs_le (det x y) (det z y)
  rw [d] at b
  have c := tax_nn (x-z)
  have cy := tax_nn y
  calc
    _ ≤ |signY x-signY z| *(|x.2| *|y.1|) + 2*(tax (x-z)*tax y) :=
      add_le_add (mul_le_mul_of_nonneg_left (approx _ _) (abs_nonneg _))
        (mul_le_mul a (b.trans (det_le_tax _ _)) (abs_nonneg _) (by norm_num))
    _ ≤ 2*tax (x-z)*tax y + 2*(tax (x-z)*tax y) := by
      rw [← mul_assoc]
      exact add_le_add (mul_le_mul (flip x z) (le_add_of_nonneg_right (abs_nonneg _))
        (abs_nonneg _) (by positivity)) le_rfl
    _ = _ := by ring

variable {ι : Type} [Fintype ι]
def length (v : ι → V) := ∑ i, tax (v i)
def eightArea (v : ι → V) := ∑ i, ∑ j, K (v i) (v j)

lemma row_error (x z : V) (v : ι → V) (hv : ∑ i, v i = 0) :
    |(∑ i, K x (v i)) - ∑ i, K z (v i)| ≤ 4 * tax (x-z)*length v := by
  have he : (∑ i, K x (v i)) - ∑ i, K z (v i) =
      ∑ i, (K x (v i) - K z (v i) - ((signY x-signY z)*|x.1|)*(v i).2) := by
    rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,← Prod.snd_sum,hv]
    simp
  rw [he,length,mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => point_error _ _ _)

lemma half_error (u v w : ι → V) (hw : ∑ i, w i = 0) :
    |(∑ i, ∑ j, K (u i) (w j)) - ∑ i, ∑ j, K (v i) (w j)| ≤
      4 * length (fun i => u i-v i)*length w := by
  rw [← sum_sub_distrib,length,mul_sum,sum_mul]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => row_error _ _ _ hw)

/-- Robust under reordering and changes of half-plane. -/
theorem stability (u v : ι → V) (hu : ∑ i, u i = 0) (hv : ∑ i, v i = 0) :
    |eightArea u - eightArea v| ≤ 4*length (fun i => u i-v i)*(length u + length v) := by
  have e : (∑ i, ∑ j, K (v i) (u j)) = ∑ i, ∑ j, K (u i) (v j) := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => K_comm _ _
  have h1 := half_error u v u hu
  rw [e] at h1
  rw [mul_add]
  exact (abs_sub_le _ _ _).trans (add_le_add h1 (half_error u v v hv))

/-- Sorting starting in the upper half-plane, allowing ties on one ray. -/
structure Sorted (u : ι → V) (r : ι → ℝ) : Prop where
  mono (i j : ι) : signY (u j) < signY (u i) → r i < r j
  within (i j : ι) : signY (u i) = signY (u j) → r i ≤ r j → 0 ≤ det (u i) (u j)

def term (u : ι → V) (r : ι → ℝ) (i j : ι) :=
  if r i < r j then det (u i) (u j) else 0

omit [Fintype ι] in
lemma pair_rule {u : ι → V} {r : ι → ℝ} (h : Sorted u r) (i j : ι) :
    2*(term u r i j + term u r j i) =
    K (u i) (u j) + (signY (u i)-signY (u j))*det (u i) (u j) := by
  have hd : det (u j) (u i) = -det (u i) (u j) := by unfold det; ring
  unfold term K
  rw [hd]
  rcases lt_trichotomy (signY (u j)) (signY (u i)) with e|e|e
  · have hr := h.mono i j e
    rw [if_pos hr,if_neg hr.not_gt]
    unfold signY at *
    split_ifs at e ⊢ <;> first | (exfalso; linarith) | ring
  · have es : signY (u i) * signY (u i) = 1 := by unfold signY; split <;> norm_num
    rw [e,es,sub_self,zero_mul,add_zero]
    rcases lt_trichotomy (r i) (r j) with a|a|a
    · rw [if_pos a,if_neg a.not_gt,abs_of_nonneg (h.within i j e.symm a.le)]; ring
    · have he : det (u i) (u j) = 0 := by
        linarith [h.within i j e.symm a.le,h.within j i e a.ge]
      simp [he]
    · have he : det (u i) (u j) ≤ 0 := by linarith [h.within j i e a.le]
      rw [if_pos a,if_neg a.not_gt,abs_of_nonpos he]; ring
  · have hr := h.mono j i e
    rw [if_pos hr,if_neg hr.not_gt]
    unfold signY at *
    split_ifs at e ⊢ <;> first | (exfalso; linarith) | ring

def chainTwice (u : ι → V) (r : ι → ℝ) :=
  ∑ j, det (∑ i with r i < r j, u i) (u j)

theorem sorted_formula {u : ι → V} {r : ι → ℝ} (h : Sorted u r) (hu : ∑ i, u i = 0) :
    eightArea u = 4 * chainTwice u r := by
  have he (x y : V) : det x y = -det y x := by unfold det; ring
  have row (i) : ∑ j, signY (u i) * det (u i) (u j) = 0 := by
    rw [← mul_sum,← det_sum,hu]; simp [det]
  have col (j) : ∑ i, signY (u j) * det (u i) (u j) = 0 := by
    simp_rw [he _ (u j),mul_neg,sum_neg_distrib,row,neg_zero]
  have hc : chainTwice u r = ∑ j, ∑ i, term u r i j := by
    refine sum_congr rfl fun j _ => ?_
    rw [he,det_sum,sum_filter,← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold term
    split <;> simp [he (u i) (u j)]
  have q := sum_congr (s₁ := (univ : Finset ι)) rfl fun i _ =>
    sum_congr (s₁ := (univ : Finset ι)) rfl fun j _ => pair_rule h i j
  simp only [sub_mul,sum_add_distrib,sum_sub_distrib,← mul_sum,row] at q
  have hcol : ∑ i, ∑ j, signY (u j) * det (u i) (u j) = 0 := by
    rw [sum_comm]; simp [col]
  have ht : (∑ i, ∑ j, term u r i j) = ∑ j, ∑ i, term u r i j := sum_comm
  rw [sum_const_zero] at q
  rw [hc,eightArea]
  linarith
#print axioms stability
#print axioms sorted_formula
end Plane
end

/-! ## 10　有条件的收敛推论 -/
section
open Finset Filter Topology
namespace Plane
/-- Matched normalized edges. Each list has its own angular order.
The two bounds include a possible rescaling error. -/
def Matched (a b δ : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (u v : ι → V) (r s : ι → ℝ),
    Sorted u r ∧ Sorted v s ∧ (∑ i, u i) = 0 ∧ (∑ i, v i) = 0 ∧
    chainTwice u r / 2 ≤ a + δ ∧ b ≤ chainTwice v s / 2 + δ ∧
    length (fun i => u i - v i) * (length u + length v) ≤ 2*δ

theorem matched_bound {a b δ : ℝ} (h : Matched a b δ) : b ≤ a + 3*δ := by
  obtain ⟨ι,inst,u,v,r,s,hr,hs,hu,hv,ha,hb,hL⟩ := h
  have he := stability u v hu hv
  rw [sorted_formula hr hu,sorted_formula hs hv] at he
  linarith [(abs_le.mp he).1]

/-- This is a hypothesis to be proved by the arithmetic construction.
N may depend on the fixed template n. -/
def Refinement (b : ℕ → ℝ) (C : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ m : ℕ, ∀ n ≥ m, b n ≤ C →
    ∃ M : ℕ, ∀ N ≥ M, Matched (b n) (b N) δ

theorem convergence_of_refinement {b : ℕ → ℝ} {C : ℝ}
    (hn : ∀ n, 0 ≤ b n)
    (hC : ∀ m : ℕ, ∃ n ≥ m, b n ≤ C)
    (hr : Refinement b C) :
    ∃ β : ℝ, Tendsto b atTop (𝓝 β) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨m,hm⟩ := hr (ε/5) (by positivity)
  obtain ⟨k,hk,hkc⟩ := hC m
  let S : Set ℝ := {x | ∃ n ≥ m, x = b n}
  have ne : S.Nonempty := ⟨b k,k,hk,rfl⟩
  have bb : BddBelow S := by
    refine ⟨0,?_⟩
    rintro x ⟨n,-,rfl⟩
    exact hn n
  have lower (i : ℕ) (hi : m ≤ i) : sInf S ≤ b i := csInf_le bb ⟨i,hi,rfl⟩
  obtain ⟨_,⟨n,hn',rfl⟩,hclose⟩ := exists_lt_of_csInf_lt ne
    (show sInf S < sInf S + ε/5 by linarith)
  have sel : ∃ i ≥ m, b i ≤ C ∧ b i < sInf S + ε/5 := by
    by_cases e : b n ≤ C
    · exact ⟨n,hn',e,hclose⟩
    · exact ⟨k,hk,hkc,by linarith⟩
  obtain ⟨i,hi,hiC,hlo⟩ := sel
  obtain ⟨M,hM⟩ := hm i hi hiC
  refine ⟨max m M,?_⟩
  intro j hj l hl
  obtain ⟨hj1,hj2⟩ := max_le_iff.mp hj
  obtain ⟨hl1,hl2⟩ := max_le_iff.mp hl
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [matched_bound (hM j hj2),matched_bound (hM l hl2),lower j hj1,lower l hl1]

#print axioms convergence_of_refinement
end Plane
end

/-! ## 11　最小面积与下极限比较 -/
section
open Finset Filter Topology
namespace Plane

/-- false for the classical problem, true for the distinct-length problem. -/
def values (distinct : Bool) (n : ℕ) : Set ℝ := {x |
  ∃ (ι : Type) (_ : Fintype ι) (P : Polygon ι), Fintype.card ι = n ∧
    (∀ i, Grid (P.v i)) ∧ (distinct = true → P.Distinct) ∧ x = P.twice / 2}
def minimum (distinct : Bool) (n : ℕ) := if 3 ≤ n then sInf (values distinct n) else 0
def A := minimum false
def B := minimum true
def normArea (d : Bool) (n : ℕ) := minimum d n / (n : ℝ)^3

lemma data (d : Bool) {n : ℕ} (hn : 3 ≤ n) :
    ∃ x ∈ values d n, x ≤ (n:ℝ)^3 / 2 := by
  obtain ⟨P,hg,hd,h⟩ := admissible hn
  exact ⟨P.twice / 2,⟨Fin n,inferInstance,P,Fintype.card_fin _,hg,fun _ => hd,rfl⟩,
    by linarith⟩

lemma pos_values (d : Bool) {n : ℕ} (hn : 3 ≤ n) (x : ℝ) (hx : x ∈ values d n) : 0 < x := by
  obtain ⟨ι,inst,P,hc,_,_,rfl⟩ := hx
  exact half_pos (P.positive (by omega))

lemma min_le {d : Bool} {n : ℕ} (hn : 3 ≤ n) {x : ℝ} (hx : x ∈ values d n) :
    minimum d n ≤ x := by
  rw [minimum,if_pos hn]
  exact csInf_le ⟨0,fun _ h => (pos_values d hn _ h).le⟩ hx

lemma le_min {d : Bool} {n : ℕ} (hn : 3 ≤ n) {x : ℝ} (h : ∀ y ∈ values d n, x ≤ y) :
    x ≤ minimum d n := by
  rw [minimum,if_pos hn]
  obtain ⟨v,hv,_⟩ := data d hn
  exact le_csInf ⟨v,hv⟩ h

lemma normalized_bounds (d : Bool) (n : ℕ) : 0 ≤ normArea d n ∧ normArea d n ≤ 1/2 := by
  by_cases hn : 3 ≤ n
  · obtain ⟨x,hx,he⟩ := data d hn
    have hp : 0 < n := by omega
    refine ⟨div_nonneg (le_min hn fun y hy => (pos_values d hn y hy).le) (by positivity),?_⟩
    apply (div_le_iff₀ (by positivity : (0:ℝ) < (n:ℝ)^3)).mpr
    linarith [min_le hn hx]
  · simp [normArea,minimum,hn]

lemma ordinary_lower : LowerModel A := by
  intro ι inst P hg hn
  have h : P.twice/2 ∈ values false (Fintype.card ι) :=
    ⟨ι,inst,P,rfl,hg,by simp,rfl⟩
  unfold A
  linarith [min_le hn h]

def bottom (d : Bool) := liminf (normArea d) atTop

lemma le_bottom (d : Bool) {a : ℝ} (h : ∀ᶠ n in atTop, a ≤ normArea d n) :
    a ≤ bottom d := le_liminf_of_le
      (isCoboundedUnder_ge_of_eventually_le _ (Eventually.of_forall fun n =>
        (normalized_bounds d n).2)) h

/-- Unconditional comparison of the two lower limits. -/
theorem liminf_separation : 16/15 * bottom false ≤ bottom true := by
  have hp : 0 ≤ bottom false := le_bottom _ (Eventually.of_forall fun n =>
    (normalized_bounds false n).1)
  rcases hp.eq_or_lt with he|hp
  · rw [← he,mul_zero]
    exact le_bottom _ (Eventually.of_forall fun n => (normalized_bounds true n).1)
  have hl : ∀ a < bottom false, ∀ᶠ n in atTop, a ≤ A n / (n:ℝ)^3 := by
    intro a ha
    have hb : IsBoundedUnder (· ≥ ·) atTop (normArea false) :=
      isBoundedUnder_of_eventually_ge (Eventually.of_forall fun n => (normalized_bounds false n).1)
    exact (eventually_lt_of_lt_liminf ha hb).mono fun _ h => h.le
  apply le_of_forall_lt_imp_le_of_dense
  intro c hc
  obtain ⟨M,hM⟩ := eventual_gap_of_lower ordinary_lower hp hl hc
  apply le_bottom
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop 3] with n hn hn'
  have hpos : 0 < n := by omega
  apply (le_div_iff₀ (by positivity : (0:ℝ) < (n:ℝ)^3)).mpr
  apply le_min hn'
  rintro _ ⟨ι,inst,P,hcard,hg,hd,rfl⟩
  rw [← hcard]
  exact (hM P (by omega) (P.positive (by omega)) hg (hd rfl)).le

theorem B_limit_if_refined (hr : Refinement (normArea true) (1/2)) :
    ∃ β : ℝ, Tendsto (fun n => B n / (n:ℝ)^3) atTop (𝓝 β) ∧ 16/15 * bottom false ≤ β := by
  obtain ⟨β,h⟩ := convergence_of_refinement (fun n => (normalized_bounds true n).1)
    (fun n => ⟨n,le_rfl,(normalized_bounds true n).2⟩) hr
  exact ⟨β,h,liminf_separation.trans h.liminf_eq.le⟩
#print axioms liminf_separation
#print axioms B_limit_if_refined
end Plane
end

/-! ## 12　方向间隔与格点边向量的计数 -/
section
open Finset
namespace Plane

lemma det_grid {u v : V} (hu : Grid u) (hv : Grid v) (h : det u v ≠ 0) :
    1 ≤ |det u v| := by
  obtain ⟨a,b,rfl⟩ := hu
  obtain ⟨c,d,rfl⟩ := hv
  simp only [det] at h ⊢
  exact_mod_cast Int.one_le_abs (show a*d-b*c ≠ 0 by exact_mod_cast h)

lemma plucker (u v x y : V) :
    det u x * det v y - det u y * det v x = det u v * det x y := by
  unfold det
  ring

lemma abs_minus (u v : V) : |det (-u) v| = |det u v| := by
  rw [show det (-u) v = -det u v by simp [det];ring, abs_neg]

lemma abs_swap (u v : V) : |det u v| = |det v u| := by
  rw [show det u v = -det v u by unfold det;ring, abs_neg]

namespace Polygon
variable {ι : Type} [Fintype ι] (P : Polygon ι)

lemma transverse {s : Finset ι} (h0 : 0 < P.twice) (hs : 3 ≤ #s) :
    ∃ i ∈ s, ∃ j ∈ s, det (P.edge i) (P.edge j) ≠ 0 := by
  by_contra! he
  obtain ⟨t,ht⟩ := generic_axis s P.edge (fun i _ => P.edge_ne i h0)
  let q (i) := 0 < project t (P.edge i)
  have uniq (i j) (hi : i ∈ s) (hj : j ∈ s) (h : q i ↔ q j) : i = j := by
    by_contra hne
    obtain ⟨r,hr,hij⟩ := P.opposite hne (he i hi j hj)
    have e : project t (P.edge j) = -r * project t (P.edge i) := by
      rw [hij]; simp [project]; ring
    unfold q at h
    rw [e] at h
    rcases lt_or_gt_of_ne (ht i hi) with hn|hp
    · exact hn.not_gt (h.mpr (mul_pos_of_neg_of_neg (by linarith) hn))
    · exact (mul_neg_of_neg_of_pos (by linarith : -r < 0) hp).not_gt (h.mp hp)
  have ha : #(s.filter q) ≤ 1 := card_le_one.mpr fun i hi j hj =>
    uniq i j (mem_filter.mp hi).1 (mem_filter.mp hj).1 (iff_of_true
      (mem_filter.mp hi).2 (mem_filter.mp hj).2)
  have hb : #(s.filter fun i => ¬q i) ≤ 1 := card_le_one.mpr fun i hi j hj =>
    uniq i j (mem_filter.mp hi).1 (mem_filter.mp hj).1 (iff_of_false
      (mem_filter.mp hi).2 (mem_filter.mp hj).2)
  have hc := filter_card_add_filter_neg_card_eq_card (s:=s) q
  omega

def sector (s : Finset ι) (u v : V) :=
  s.filter fun i => 0 < det u (P.edge i) ∧ |det v (P.edge i)| ≤ det u (P.edge i)

lemma sector_card (hg : ∀ i, Grid (P.edge i)) (s : Finset ι) (u v : V) {M : ℝ}
    (huv : |det u v| = M) (hm : 1 ≤ M) (hu : ∀ i ∈ s, |det u (P.edge i)| ≤ M) :
    (#(P.sector s u v) : ℝ) ≤ 2*M+1 := by
  let T := P.sector s u v
  let X (i) := det u (P.edge i)
  let Y (i) := det v (P.edge i)
  let w (i) := M * Y i / X i
  have hM : 0 < M := by linarith
  have hX (i) (hi : i ∈ T) : 0 < X i := (mem_filter.mp hi).2.1
  have hx (i) (hi : i ∈ T) : X i ≤ M :=
    (le_abs_self _).trans (hu i (mem_filter.mp hi).1)
  have hw (i) (hi : i ∈ T) : |w i| ≤ M := by
    unfold w
    rw [abs_div,abs_mul,abs_of_pos (hX i hi),abs_of_pos hM]
    exact (div_le_iff₀ (hX i hi)).mpr (mul_le_mul_of_nonneg_left
      (mem_filter.mp hi).2.2 hM.le)
  have gap (i) (hi : i ∈ T) (j) (hj : j ∈ T) (hne : i ≠ j) :
      1 ≤ |w j - w i| := by
    have hdet : det (P.edge i) (P.edge j) ≠ 0 := by
      intro he
      obtain ⟨r,hr,e⟩ := P.opposite hne he
      have hz : X j = -r * X i := by unfold X;rw [e];simp [det];ring
      linarith [hX j hj, mul_pos hr (hX i hi)]
    have h1 := det_grid (hg i) (hg j) hdet
    have ex : w j - w i = M * (det u v * det (P.edge i) (P.edge j)) / (X j * X i) := by
      have hp := hX i hi
      have hq := hX j hj
      unfold w
      field_simp
      rw [← plucker]
      unfold X Y
      ring
    rw [ex,abs_div,abs_mul,abs_mul (det u v),huv,abs_of_pos hM,
      abs_of_pos (mul_pos (hX j hj) (hX i hi)),le_div_iff₀ (mul_pos (hX j hj) (hX i hi)),one_mul]
    exact mul_le_mul (hx j hj) ((hx i hi).trans (le_mul_of_one_le_right hM.le h1))
      (hX i hi).le hM.le
  have h := spanSum T (fun i => w i + M) (fun i => w i + M + 1) (2*M+1)
    (by linarith) (fun i hi => by linarith [(abs_le.mp (hw i hi)).1])
    (fun i hi => by linarith [(abs_le.mp (hw i hi)).2])
    (fun _ _ => by linarith) (fun i hi j hj hij => by
      rcases le_abs.mp (gap i hi j hj hij) with h|h
      · left; linarith
      · right; linarith)
  simpa [T] using h

/-- A collection of r edges spans a parallelogram of area at least r/12. -/
theorem pack (hg : ∀ i, Grid (P.edge i)) (h0 : 0 < P.twice) (s : Finset ι)
    (hs : 3 ≤ #s) : ∃ i ∈ s, ∃ j ∈ s, (#s:ℝ) ≤ 12 * |det (P.edge i) (P.edge j)| := by
  classical
  obtain ⟨a,ha,b,hb,e⟩ := P.transverse h0 hs
  obtain ⟨⟨i,j⟩,hij,hmax⟩ := exists_max_image (s ×ˢ s)
    (fun p => |det (P.edge p.1) (P.edge p.2)|) ⟨(a,b),mem_product.mpr ⟨ha,hb⟩⟩
  obtain ⟨hi,hj⟩ := mem_product.mp hij
  let u := P.edge i
  let v := P.edge j
  let M := |det u v|
  have hm : 1 ≤ M := (det_grid (hg a) (hg b) e).trans (hmax (a,b) (mem_product.mpr ⟨ha,hb⟩))
  have hu (k) (hk : k ∈ s) : |det u (P.edge k)| ≤ M := hmax (i,k) (mem_product.mpr ⟨hi,hk⟩)
  have hv (k) (hk : k ∈ s) : |det v (P.edge k)| ≤ M := hmax (j,k) (mem_product.mpr ⟨hj,hk⟩)
  have cover : s ⊆ P.sector s u v ∪ P.sector s (-u) v ∪ P.sector s v u ∪ P.sector s (-v) u := by
    intro k hk
    have hn : det u (P.edge k) ≠ 0 ∨ det v (P.edge k) ≠ 0 := by
      by_contra! h
      have hne : det u v ≠ 0 := by intro e; norm_num [M,e] at hm
      have hz (y : V) : det (P.edge k) y = 0 := by
        have hh := plucker u v (P.edge k) y
        rw [h.1,h.2,zero_mul,mul_zero,sub_zero] at hh
        exact (mul_eq_zero.mp hh.symm).resolve_left hne
      exact P.edge_ne k h0 (Prod.ext (by simpa [det] using hz (0,1))
        (by simpa [det] using hz (1,0)))
    have dn (w x : V) : det (-w) x = -det w x := by simp [det]; ring
    have hp : 0 < |det u (P.edge k)| + |det v (P.edge k)| := hn.elim
      (fun h => add_pos_of_pos_of_nonneg (abs_pos.mpr h) (abs_nonneg _))
      (fun h => add_pos_of_nonneg_of_pos (abs_nonneg _) (abs_pos.mpr h))
    simp only [mem_union,sector,mem_filter,hk,true_and,dn]
    rcases le_total |det v (P.edge k)| |det u (P.edge k)| with t|t
    · left; left
      rcases le_total 0 (det u (P.edge k)) with l|l
      · rw [abs_of_nonneg l] at t hp
        left; exact ⟨by linarith,t⟩
      · rw [abs_of_nonpos l] at t hp
        right; exact ⟨by linarith,t⟩
    · rcases le_total 0 (det v (P.edge k)) with l|l
      · rw [abs_of_nonneg l] at t hp
        left; right; exact ⟨by linarith,t⟩
      · rw [abs_of_nonpos l] at t hp
        right; exact ⟨by linarith,t⟩
  have hc : (#s:ℝ) ≤ #(P.sector s u v) + (#(P.sector s (-u) v):ℝ) +
      #(P.sector s v u) + #(P.sector s (-v) u) := by
    exact_mod_cast (card_le_card cover).trans (by
      repeat' first | exact le_rfl | apply (card_union_le _ _).trans; apply Nat.add_le_add)
  refine ⟨i,hi,j,hj,?_⟩
  have e1 := P.sector_card hg s u v rfl hm hu
  have e2 := P.sector_card hg s (-u) v (abs_minus _ _) hm (fun k hk => by rw [abs_minus];exact hu k hk)
  have e3 := P.sector_card hg s v u (abs_swap _ _) hm hv
  have e4 := P.sector_card hg s (-v) u ((abs_minus _ _).trans (abs_swap _ _)) hm
    (fun k hk => by rw [abs_minus];exact hv k hk)
  change (#s:ℝ) ≤ 12*M
  linarith
end Polygon
end Plane
end

/-! ## 13　普通情形的立方下界与无条件严格分离 -/
section
open Finset Filter
namespace Plane
variable {ι : Type}

lemma half_small (s : Finset ι) (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) (B : ℝ)
    (h : ∑ i ∈ s, f i ≤ B) :
    ∃ t ⊆ s, #s ≤ 2*#t ∧ ∀ i ∈ t, f i * #s ≤ 2*B := by
  classical
  let q (i : ι) := f i * (#s:ℝ) ≤ 2*B
  let t := s.filter q
  let u := s.filter fun i => ¬q i
  refine ⟨t,filter_subset _ _,?_,fun _ hi => (mem_filter.mp hi).2⟩
  by_contra! he
  have hu : #t + #u = #s := filter_card_add_filter_neg_card_eq_card q
  have hC : (#s:ℝ) ≤ 2*#u := by exact_mod_cast (by omega : #s ≤ 2*#u)
  have hp : 0 ≤ B := (sum_nonneg fun i _ => hf i).trans h
  have hne : u.Nonempty := card_pos.mp (by omega)
  have bound := sum_lt_sum_of_nonempty (f:=fun _ => 2*B)
    (g:=fun i => f i * (#s:ℝ)) hne (fun i hi => lt_of_not_ge (mem_filter.mp hi).2)
  rw [sum_const,nsmul_eq_mul,← sum_mul] at bound
  have h1 : ∑ i ∈ u, f i ≤ B := (sum_le_sum_of_subset_of_nonneg
    (filter_subset _ _) (fun i _ _ => hf i)).trans h
  linarith [mul_le_mul_of_nonneg_right hC hp,
    mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α:=ℝ) #s)]

namespace Polygon
variable [Fintype ι] (P : Polygon ι)

def R (i : ι) := ∑ j, |det (P.edge i) (P.edge j)|

lemma Rnn (i : ι) : 0 ≤ P.R i := sum_nonneg fun _ _ => abs_nonneg _

lemma row_triangle (i j k : ι) :
    |det (P.edge j) (P.edge k)| * P.R i ≤
    |det (P.edge i) (P.edge j)| * P.R k + |det (P.edge i) (P.edge k)| * P.R j := by
  unfold R
  rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro l _
  rw [← abs_mul,← plucker,← abs_swap (P.edge j) (P.edge i),← abs_swap (P.edge k) (P.edge i)]
  have h := abs_sub (det (P.edge j) (P.edge i)*det (P.edge k) (P.edge l))
    (det (P.edge j) (P.edge l)*det (P.edge k) (P.edge i))
  rw [abs_mul,abs_mul,mul_comm |det (P.edge j) (P.edge l)|] at h
  exact h

theorem cubic {n : ℕ} (hc : Fintype.card ι = n) (hn : 12 ≤ n)
    (hg : ∀ i, Grid (P.v i)) : (n:ℝ)^3 ≤ 4608 * P.twice := by
  have h0 := P.positive (by omega)
  have hgrid (i) : Grid (P.edge i) := by
    rw [edge,sub_eq_add_neg]
    exact (hg _).add (hg _).neg
  obtain ⟨s,_,hs,hs'⟩ := half_small univ P.R P.Rnn _ (P.difference_bound h0)
  rw [card_univ,hc] at hs
  simp only [card_univ,hc] at hs'
  obtain ⟨a,ha,b,_,hab⟩ := P.transverse h0 (s:=s) (by omega)
  obtain ⟨i,hi,hmax⟩ := exists_max_image s P.R ⟨a,ha⟩
  have hip : 0 < P.R i := lt_of_lt_of_le (by
    exact sum_pos' (fun _ _ => abs_nonneg _) ⟨b,mem_univ _,abs_pos.mpr hab⟩) (hmax a ha)
  obtain ⟨t,ht,hsize,hsmall⟩ := half_small s (fun j => |det (P.edge i) (P.edge j)|)
    (fun _ => abs_nonneg _) (P.R i) (sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _)
  obtain ⟨j,hj,k,hk,hpack⟩ := P.pack hgrid h0 t (by omega)
  let D := |det (P.edge j) (P.edge k)|
  have hD : D * (#s:ℝ) ≤ 4 * P.R i := by
    have h1 := (P.row_triangle i j k).trans (add_le_add
      (mul_le_mul_of_nonneg_left (hmax k (ht hk)) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (hmax j (ht hj)) (abs_nonneg _)))
    rw [← add_mul] at h1
    have h2 := le_of_mul_le_mul_right h1 hip
    unfold D
    exact (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α := ℝ) #s)).trans (by
      linarith [hsmall j hj,hsmall k hk])
  have hc1 : (n:ℝ) ≤ 2 * #s := by exact_mod_cast hs
  have hc2 : (n:ℝ) ≤ 4 * #t := by exact_mod_cast (by omega : n ≤ 4*#t)
  have hp : (n:ℝ) ≤ 48*D := by unfold D;linarith
  have hsq := mul_le_mul hp hc1 (Nat.cast_nonneg n) (show 0 ≤ 48*D by unfold D;positivity)
  have h3 : (n:ℝ)^2 ≤ 384 * P.R i := by linarith
  linarith [mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg (α:=ℝ) n),hs' i hi]
end Polygon

theorem bottom_positive : (1:ℝ)/9216 ≤ bottom false := by
  apply le_bottom
  filter_upwards [eventually_ge_atTop 12] with n hn
  have h0 : 0 < n := by omega
  apply (le_div_iff₀ (by positivity : (0:ℝ) < (n:ℝ)^3)).mpr
  apply le_min (by omega)
  rintro _ ⟨ι,inst,P,hcard,hg,_,rfl⟩
  linarith [P.cubic hcard hn hg]

theorem strict_gap : bottom false < bottom true := by
  linarith [bottom_positive,liminf_separation]

#print axioms bottom_positive
#print axioms strict_gap
end Plane
end

end

