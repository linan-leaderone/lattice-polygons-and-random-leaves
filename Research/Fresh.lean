import Research.Count
open Finset Filter Topology
noncomputable section
namespace Plane
variable {ι : Type} [Fintype ι]
variable {κ : Type} [Fintype κ] {d : Bool} {u : ι → V} {v : κ → V}

omit [Fintype ι] [Fintype κ] in
lemma Allowed.combine (hu : Allowed d u) (hg : ∀ j, Grid (v j)) (hn : ∀ j, v j ≠ 0)
    (h : ∀ j k, j ≠ k → det (v j) (v k) ≠ 0)
    (hm : ∀ i j, det (u i) (v j) ≠ 0) : Allowed d (Sum.elim u v) := by
  have splitD (i j : ι ⊕ κ) (he : i ≠ j)
      (eq : det (Sum.elim u v i) (Sum.elim u v j) = 0) :
      ∃ a b, i = .inl a ∧ j = .inl b ∧ a ≠ b := by
    cases i <;> cases j
    · exact ⟨_,_,rfl,rfl,fun e => he (congrArg Sum.inl e)⟩
    · exact (hm _ _ eq).elim
    · rw [dswap,neg_eq_zero] at eq; exact (hm _ _ eq).elim
    · exact (h _ _ (fun e => he (congrArg Sum.inr e)) eq).elim
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · rintro (i|i)
    · exact hu.rays.nz i
    · exact hn i
  · intro i j ne eq
    obtain ⟨a,b,rfl,rfl,e⟩ := splitD i j ne eq
    exact hu.rays.opp a b e eq
  · rintro (i|i)
    · exact hu.grid i
    · exact hg i
  · intro hd i j ne eq
    have hz : det (Sum.elim u v i) (Sum.elim u v j) = 0 := by rw [eq]; simp [det]; ring
    obtain ⟨a,b,rfl,rfl,e⟩ := splitD i j ne hz
    exact hu.pair hd a b e eq

lemma fresh {S : Finset V} (hS : ∀ x ∈ S, x ≠ 0) {x : V} (hx : Grid x) :
    ∃ y : V, Grid y ∧ y ≠ 0 ∧ misses S y ∧ |x.1-y.1| ≤ (#S:ℝ) ∧ |x.2-y.2| ≤ 1 := by
  obtain ⟨a,b,rfl⟩ := hx
  let c : ℤ := if b = 0 then 1 else b
  have hc : c ≠ 0 := by unfold c; split <;> omega
  obtain ⟨n,hn,e⟩ := row_avoid hS a c hc
  refine ⟨_,⟨a+n,c,by simp⟩,fun eq => hc (by exact_mod_cast
    (show (c:ℝ) = 0 from congrArg Prod.snd eq)),e,?_,?_⟩
  · simpa using (show (n:ℝ) ≤ #S by exact_mod_cast hn)
  · by_cases h : b = 0 <;> simp [c,h]

omit [Fintype κ] in
lemma many_fresh (S : Finset V) (hS : ∀ x ∈ S, x ≠ 0) (w : κ → V)
    (hw : ∀ j, Grid (w j)) (s : Finset κ) :
    ∃ v : κ → V, (∀ j ∈ s, Grid (v j) ∧ v j ≠ 0 ∧ misses S (v j) ∧
      |(w j).1-(v j).1| ≤ (#S:ℝ)+#s ∧ |(w j).2-(v j).2| ≤ 1) ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → det (v i) (v j) ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨w,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨v,hv,e⟩ := ih
    have hs : ∀ x ∈ S ∪ s.image v, x ≠ 0 := by
      intro x hx
      rcases mem_union.mp hx with h|h
      · exact hS x h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      exact (hv j hj).2.1
    obtain ⟨x,hg,hn,hm,hx,hy⟩ := fresh hs (hw i)
    have H : (#(S ∪ s.image v):ℝ) ≤ (#S:ℝ)+#s := by
      exact_mod_cast (card_union_le S (s.image v)).trans (Nat.add_le_add_left card_image_le _)
    refine ⟨Function.update v i x,?_,?_⟩
    · intro j hj
      rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
      rcases mem_insert.mp hj with rfl|h
      · rw [Function.update_self]
        exact ⟨hg,hn,fun z hz => hm z (mem_union_left _ hz),by linarith,hy⟩
      rw [Function.update_of_ne (ne_of_mem_of_not_mem h hi)]
      obtain ⟨a,b,c,d,f⟩ := hv j h
      exact ⟨a,b,c,by linarith,f⟩
    · intro j hj k hk ne
      rcases mem_insert.mp hj with rfl|a <;> rcases mem_insert.mp hk with rfl|b
      · exact (ne rfl).elim
      · rw [Function.update_self,Function.update_of_ne ne.symm,dswap,neg_ne_zero]
        exact hm _ (mem_union_right _ (mem_image_of_mem _ b))
      · rw [Function.update_self,Function.update_of_ne ne]
        exact hm _ (mem_union_right _ (mem_image_of_mem _ a))
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem a hi),
          Function.update_of_ne (ne_of_mem_of_not_mem b hi)]
        exact e _ a _ b ne
end Plane
