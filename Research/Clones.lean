import Research.Primitive
import Research.Width
open Finset Filter Topology
noncomputable section
namespace Plane
variable {ι : Type} [Fintype ι]
open Classical

structure Allowed (d : Bool) (u : ι → V) : Prop where
  rays : Rays u
  grid (i) : Grid (u i)
  pair : NoPair d u

namespace Digit

variable {d : Bool} {u : ι → V}
omit [Fintype ι] in
lemma along {i j : ι} (hr : Rays u) (ci cj : Digit) (ei : u i = ci.base)
    (ej : u j = cj.base) (a : ci.a = cj.a) (b : ci.b = cj.b)
    (s : sg ci.s = sg cj.s) (ne : i ≠ j) :
    ∃ t : ℝ, 0 < t ∧ u j = (-t) • u i ∧ cj.w = -t * ci.w := by
  have hd : det (u i) (u j) = 0 := by rw [ei,ej]; simp [det,base,vec,a,b,s]; ring
  obtain ⟨t,ht,e⟩ := hr.opp i j ne hd
  refine ⟨t,ht,e,?_⟩
  rw [ei,ej] at e
  have eq := congrArg Prod.snd e
  simp only [base,vec,b,Prod.smul_snd,smul_eq_mul,← mul_assoc] at eq
  exact mul_right_cancel₀ (Nat.cast_ne_zero.mpr cj.pb.ne') eq

omit [Fintype ι] in
lemma key_inj (hr : Rays u) {c : ι → Digit} (s : Finset ι)
    (he : ∀ i ∈ s, u i = (c i).base) :
    Set.InjOn (fun i => ((c i).a,(c i).b,(c i).s,(c i).t)) ↑s := by
  intro i hi j hj eq
  simp only [Prod.mk.injEq] at eq
  by_contra ne
  obtain ⟨t,ht,_,h⟩ := along hr (c i) (c j) (he i hi) (he j hj) eq.1 eq.2.1
    (congrArg sg eq.2.2.1) ne
  have h' : (↑(c j).m:ℝ) = -t*(c i).m := by
    apply mul_left_cancel₀ (sg_ne (c j).t)
    unfold w at h
    rw [eq.2.2.2] at h
    linarith
  have hi' : 0 < (↑(c i).m:ℝ) := by exact_mod_cast (c i).pm
  nlinarith [Nat.cast_nonneg (α:=ℝ) (c j).m]

omit [Fintype ι] in
lemma copies (hr : Rays u) (hd : NoPair d u) (c : ι → Digit)
    (he : ∀ i, u i = (c i).base) (l : ℕ) :
    Allowed d (fun p : ι × Fin l => (c p.1).copy p.2) := by
  have same (i j : ι) (p q : Fin l) (ne : (i,p) ≠ (j,q))
      (h : det ((c i).copy p) ((c j).copy q) = 0) :
      ∃ t : ℝ, 0 < t ∧ u j = (-t) • u i ∧ (c j).copy q = (-t) • (c i).copy p ∧ i ≠ j := by
    obtain ⟨a,b,s,r,z⟩ := recover (c i) h
    have hne : i ≠ j := fun h' => ne (Prod.ext h' r)
    obtain ⟨t,ht,e,ew⟩ := along hr _ _ (he i) (he j) a b s hne
    refine ⟨t,ht,e,?_,hne⟩
    ext <;> simp [copy,vec,ew,b,s,z] <;> ring
  have yn (i : ι) (p : Fin l) : ((c i).copy p).2 ≠ 0 :=
    mul_ne_zero (c i).wne (Nat.cast_ne_zero.mpr (c i).pb.ne')
  refine ⟨⟨fun p h => yn p.1 p.2 (congrArg Prod.snd h),?_⟩,
    fun p => (c p.1).vg _,?_⟩
  · rintro ⟨i,p⟩ ⟨j,q⟩ ne h
    obtain ⟨t,ht,_,e,_⟩ := same i j p q ne h
    exact ⟨t,ht,e⟩
  · rintro h ⟨i,p⟩ ⟨j,q⟩ ne eq
    change (c i).copy p = -(c j).copy q at eq
    obtain ⟨t,ht,e,f,hne⟩ := same i j p q ne (by rw [eq]; simp [det]; ring)
    have h1 : t = 1 := by
      apply mul_right_cancel₀ (yn i p)
      rw [f] at eq
      have g := congrArg Prod.snd eq
      simp only [Prod.snd_neg,Prod.smul_snd,smul_eq_mul] at g
      linarith
    exact hd h i j hne (by rw [e,h1]; simp)

end Digit
end Plane
