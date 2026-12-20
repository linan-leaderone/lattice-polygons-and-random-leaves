import Research.TreeCheck
open Finset Filter Topology
noncomputable section
namespace Spider


def vertices (m L : ℕ) : Finset (Vtx m) :=
  insert none (((univ : Finset (Fin m)) ×ˢ range L).image some)

lemma member {m L : ℕ} (v : Vtx m) :
    v ∈ vertices m L ↔ present (fun _ => L) v := by
  rcases v with _|⟨i,j⟩ <;> simp [vertices,present]

lemma tree_order (m L : ℕ) : #(vertices m L) = m*L+1 := by
  unfold vertices
  rw [card_insert_of_notMem (by simp),card_image_of_injective _ (show Function.Injective (@some (Fin m × ℕ)) from fun _ _ => Option.some.inj),
    card_product,card_range,card_univ,Fintype.card_fin]

/-- At least three distinct neighbours certify that the tree cannot be a path. -/
def branching (m L : ℕ) := ∃ S : Finset (Vtx m), 3 ≤ #S ∧
    ∀ v ∈ S, adjacent (fun _ => L) none v

lemma root_degree {m L : ℕ} (hm : 3 ≤ m) (hL : 0 < L) : branching m L := by
  let f : Fin m → Vtx m := fun i => some (i,0)
  have hf : Function.Injective f := by intro i j e; simpa [f] using e
  refine ⟨univ.image f,by rw [card_image_of_injective _ hf,card_univ,Fintype.card_fin]; exact hm,?_⟩
  intro v hv
  obtain ⟨i,_,rfl⟩ := mem_image.mp hv
  exact (root_neighbors _ i).mpr (live_iff.mpr hL)

/-- Simultaneous certificate of order, branching, admissible threshold,
strict collision reversal, and the corresponding tail inequality. -/
theorem refutation {u : ℕ} (hu : 10 ≤ u) :
    #(vertices (u^4) (u^12)) = u^16+1 ∧ 4 ≤ u^16+1 ∧ branching (u^4) (u^12) ∧
    1 ≤ u^16 ∧ spiderCollision (u^4) (u^12) < pathCollision (u^16) ∧
    1 - pathNear (u^16) 1 < 1 - spiderNear (u^4) (u^12) 1 := by
  obtain ⟨b,e,d⟩ := counterexample hu
  have up : 0 < u := by omega
  have h : 10^16 ≤ u^16 := Nat.pow_le_pow_left hu _
  exact ⟨by rw [tree_order,e],by omega,root_degree b (by positivity),by omega,d,reverse_tail hu⟩
#print axioms refutation
end Spider
