import Research.Cycle
open Finset Filter Topology
noncomputable section
namespace Plane
variable {ι : Type} [Fintype ι]
open Classical

namespace Polygon
variable (P : Polygon ι)
lemma closed : ∑ i, P.edge i = 0 := by
  unfold edge
  rw [sum_sub_distrib,Equiv.sum_comp,sub_self]

lemma rays (hp : 0 < P.twice) : Rays P.edge :=
  ⟨fun i => P.edge_ne i hp, fun _ _ h => P.opposite h⟩

lemma next_ne (hp : 0 < P.twice) (i : ι) : i ≠ P.next i := by
  intro e
  exact P.edge_ne i hp (sub_eq_zero.mpr (congrArg P.v e.symm))

lemma next_pos (hp : 0 < P.twice) (i : ι) : 0 < det (P.edge i) (P.edge (P.next i)) := by
  have hs := P.separate i (P.next i) (P.next_ne hp i)
  change 0 < P.ht i (P.v (P.next i)) + P.ht i (P.v (P.next (P.next i))) at hs
  have h : P.ht i (P.v (P.next i)) = 0 := dself _
  linarith [P.delta i (P.next i)]

lemma no_between (hp : 0 < P.twice) (i j : ι) (e : 0 < det (P.edge i) (P.edge j))
    (f : 0 < det (P.edge j) (P.edge (P.next i))) : False := by
  have g := P.next_pos hp i
  have he (z : V) :
      det (P.edge i) (P.edge (P.next i))*det (P.edge j) (z-P.v (P.next i)) =
        det (P.edge j) (P.edge (P.next i))*P.ht i z +
          det (P.edge i) (P.edge j)*P.ht (P.next i) z := by
    simp [edge,ht,tri,det]; ring
  have hz (k) (h : P.ht j (P.v k) = 0) : P.ht i (P.v k) = 0 := by
    have h1 : 0 ≤ P.ht i (P.v k) := P.support _ _
    have h2 : 0 ≤ P.ht (P.next i) (P.v k) := P.support _ _
    have h3 : det (P.edge j) (P.v k-P.v (P.next i)) ≤ 0 := by
      have h0 : 0 ≤ P.ht j (P.v (P.next i)) := P.support _ _
      change det (P.edge j) (P.v k-P.v j) = 0 at h
      change 0 ≤ det (P.edge j) (P.v (P.next i)-P.v j) at h0
      rw [dminus] at h h0 ⊢
      linarith
    have h4 := mul_nonpos_of_nonneg_of_nonpos g.le h3
    rw [he] at h4
    exact le_antisymm (le_of_mul_le_mul_left (by linarith [mul_nonneg e.le h2] :
      det (P.edge j) (P.edge (P.next i))*P.ht i (P.v k) ≤ det (P.edge j) (P.edge (P.next i))*0) f) h1
  have hs : 0 < P.ht i (P.v j)+P.ht i (P.v (P.next j)) :=
    P.separate i j (by intro h; subst j; simp at e)
  rw [hz j (by simp [ht,tri,det]),hz (P.next j) (dself _)] at hs
  linarith

lemma step_corner (hp : 0 < P.twice) {r} (h : Sweep P.edge r) (i : ι) :
    corner P.edge r (P.next i) = corner P.edge r i + P.edge i := by
  have hz : (univ.filter fun j => Arc (r i) (r j) (r (P.next i))) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro j hj
    obtain ⟨e,f⟩ := h.turn i j _ (mem_filter.mp hj).2 (P.next_pos hp i).le
    exact P.no_between hp i j e f
  have hh := h.delta P.closed (P.next_ne hp i)
  rw [hz,sum_empty,add_zero] at hh
  exact (sub_eq_iff_eq_add.mp hh).trans (add_comm _ _)

theorem kernel_area (hp : 0 < P.twice) : eightArea P.edge = 4*P.twice := by
  obtain ⟨r,h⟩ := exists_sweep (P.rays hp)
  rw [sorted_formula h.sort P.closed]
  congr 1
  let c := corner P.edge r
  have h1 (i) : det (P.v (P.next i)) (c (P.next i)) =
      det (P.v i) (c i) + det (P.v i) (P.v (P.next i)) - det (c i) (P.edge i) := by
    rw [show c (P.next i) = c i + P.edge i from P.step_corner hp h i]
    simp [edge,det]; ring
  have g := Equiv.sum_comp P.next (fun i => det (P.v i) (c i))
  simp only [h1,sum_sub_distrib,sum_add_distrib] at g
  change (∑ i, det (c i) (P.edge i)) = ∑ i, det (P.v i) (P.v (P.next i))
  linarith

end Polygon

theorem realize_edges {d : Bool} {u : ι → V} (hu : ∑ i, u i = 0) (hr : Rays u)
    (hg : ∀ i, Grid (u i)) (hn : 3 ≤ Fintype.card ι)
    (hd : d = true → ∀ i j, i ≠ j → u i ≠ -u j) :
    eightArea u / 8 ∈ values d (Fintype.card ι) := by
  obtain ⟨r,h⟩ := exists_sweep hr
  obtain ⟨P,hv,he⟩ := h.realize hu hr hn
  have g (i) : Grid (P.v i) := by rw [hv]; exact sum_grid _ _ fun j _ => hg j
  have hp := P.positive (by omega)
  have ha : eightArea u / 8 = P.twice / 2 := by rw [← he,P.kernel_area hp]; ring
  by_cases hh : d = true
  · obtain ⟨n,h1,h2,h3⟩ := P.distinct_by_shear hp g (by rw [he]; exact hd hh)
    exact ⟨ι,_,_,rfl,h3,fun _ => h1,by rw [ha,h2]⟩
  · exact ⟨ι,_,P,rfl,g,fun e => (hh e).elim,ha⟩
#print axioms Polygon.kernel_area
#print axioms realize_edges
end Plane
