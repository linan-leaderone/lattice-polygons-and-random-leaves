import Research.Refutation
open Finset Filter Topology
noncomputable section
namespace Spider

variable {m : ℕ}
open Classical

def tip (x : Fin m → ℕ) (i : Fin m) : Vtx m := some (i,x i-1)
def leaves (x : Fin m → ℕ) := (live x).image (tip x)
def remove (x : Fin m → ℕ) : Vtx m → Fin m → ℕ
  | none => x
  | some (i,_) => trim x i

lemma leaves_exact {x : Fin m → ℕ} (h : 2 ≤ #(live x)) (v : Vtx m) :
    v ∈ leaves x ↔ leaf x v := by
  rw [all_leaves h,leaves,mem_image]
  constructor
  · rintro ⟨i,hi,rfl⟩
    refine ⟨i,⟨hi,rfl⟩,fun j hj => ?_⟩
    exact (Prod.mk.inj (Option.some.inj hj.2)).1.symm
  · rintro ⟨i,⟨h,e⟩,_⟩; exact ⟨i,h,e.symm⟩

lemma removed {x : Fin m → ℕ} (h : 2 ≤ #(live x)) {v : Vtx m} (hv : leaf x v) (w : Vtx m) :
    present (remove x v) w ↔ present x w ∧ w ≠ v := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ((leaves_exact h _).mpr hv)
  exact delete_tip hi _

lemma uniform_step {x : Fin m → ℕ} (h : 2 ≤ #(live x))
    (f : (Fin m → ℕ) → ℝ) (k : ℕ) :
    run f (k+1) x =
      (∑ v ∈ leaves x, run f k (remove x v))/(#(leaves x):ℝ) := by
  have g : Function.Injective (tip x) := by
    intro i j e; exact (Prod.mk.inj (Option.some.inj e)).1
  rw [run,if_neg (by omega),leaves,card_image_of_injective _ g,sum_image g.injOn]
  rfl

lemma sufficient_fuel (f : (Fin m → ℕ) → ℝ) {x : Fin m → ℕ} (k l : ℕ)
    (hk : mass x ≤ k) (hl : mass x ≤ l) : run f k x = run f l x := by
  induction k generalizing x l with
  | zero =>
    have h : #(live x) ≤ 1 := by have := count_le_mass x; omega
    rw [run_stop _ _ _ h,run_stop _ _ _ h]
  | succ k ih =>
    by_cases h : #(live x) ≤ 1
    · rw [run_stop _ _ _ h,run_stop _ _ _ h]
    have := count_le_mass x
    cases l with
    | zero => omega
    | succ l =>
      rw [run,run,if_neg h,if_neg h]
      congr 1
      refine sum_congr rfl fun i hi => ih _ (by have := trim_mass x hi; omega)
        (by have := trim_mass x hi; omega)

/-- Conditional law of each named final arm after the branching phase. -/
lemma path_phase {x : Fin m → ℕ} (h : #(live x) ≤ 1) (i : Fin m)
    {L : ℕ} (hi : x i ≤ L) (j k : ℕ) :
    run (fun y => ∑ r ∈ Icc 1 L, mark i r y * coin r j) k x =
      if x i = 0 then 0 else coin (x i) j := by
  rw [run_stop _ _ _ h]
  exact terminal x hi j

lemma point_mass {m L : ℕ} (hm : 0 < m) (hL : 0 < L) :
    hub m L + ∑ i : Fin m, ∑ j ∈ Icc 1 L, win L i j = 1 := by
  have h := win_sum hm hL
  have e : range (L+1) = insert 0 (Icc 1 L) := by ext j; simp; omega
  simp only [e,sum_insert (by simp : 0 ∉ Icc 1 L),sum_add_distrib] at h
  exact h

/-- The conjecture at k=1 restricted to equal-arm spiders. -/
def path_claim : Prop :=
  ∀ m L : ℕ, 4 ≤ m*L+1 → 1 ≤ L → branching m L →
    1 - spiderNear m L 1 < 1 - pathNear (m*L) 1

theorem false_even_on_spiders : ¬ path_claim := by
  intro h
  obtain ⟨_,hn,hb,_,_,ht⟩ := refutation (u:=10) le_rfl
  have g := h (10^4) (10^12) (by rw [← pow_add]; exact hn) (by decide) hb
  rw [← pow_add] at g
  exact ht.not_gt g

#print axioms uniform_step
#print axioms sufficient_fuel
#print axioms false_even_on_spiders
end Spider
