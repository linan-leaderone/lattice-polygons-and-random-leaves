import Research.OrderKey
open Finset Filter Topology
noncomputable section
namespace Plane
variable {ι : Type} [Fintype ι]
open Classical
variable {u : ι → V} {r : ι → ℝ}

def corner (u : ι → V) (r : ι → ℝ) (i : ι) := ∑ j with r j < r i, u j

lemma dswap (x y : V) : det x y = -det y x := by unfold det; ring
@[simp] lemma dself (x : V) : det x x = 0 := by unfold det; ring
lemma dminus (x y z : V) : det x (y-z) = det x y - det x z := by simp [det]; ring
lemma dplus (x y z : V) : det x (y+z) = det x y + det x z := by simp [det]; ring

lemma Sweep.delta (h : Sweep u r) (hu : ∑ i, u i = 0) {i k : ι} (ne : i ≠ k) :
    corner u r k - corner u r i = u i + ∑ j with Arc (r i) (r j) (r k), u j := by
  have e := h.inj.ne ne
  have t (j) : (if r j < r k then u j else 0) - (if r j < r i then u j else 0) +
        (if r k < r i then u j else 0) =
      (if i = j then u j else 0) + (if Arc (r i) (r j) (r k) then u j else 0) := by
    have hh : i = j ↔ r i = r j := h.inj.eq_iff.symm
    rw [if_congr hh rfl rfl]
    unfold Arc
    split_ifs
    all_goals first | (solve | simp) | grind
  have he := sum_congr (show (univ : Finset ι) = univ from rfl) fun j _ => t j
  rw [sum_add_distrib,sum_sub_distrib,sum_add_distrib] at he
  have hz : (∑ j, if r k < r i then u j else 0) = 0 := by
    by_cases he : r k < r i <;> simp [he,hu]
  simp only [hz,add_zero,sum_ite_eq,mem_univ,if_true] at he
  simpa only [corner,sum_filter] using he

lemma Sweep.front (h : Sweep u r) (hu : ∑ i, u i = 0) {i k : ι}
    (ne : i ≠ k) (d : 0 ≤ det (u i) (u k)) :
    0 ≤ det (u i) (corner u r k - corner u r i) := by
  rw [h.delta hu ne,dplus,dself,zero_add,det_sum]
  exact sum_nonneg fun j hj => (h.turn i j k (mem_filter.mp hj).2 d).1.le

lemma Sweep.behind (h : Sweep u r) (hu : ∑ i, u i = 0) {i k : ι}
    (ne : i ≠ k) (d : det (u i) (u k) ≤ 0) :
    0 ≤ det (u i) (corner u r k + u k - corner u r i) := by
  have d' : 0 ≤ det (u k) (u i) := by rw [dswap]; linarith
  have ha : 0 ≤ ∑ j with Arc (r k) (r j) (r i), det (u j) (u i) :=
    sum_nonneg fun j hj => (h.turn k j i (mem_filter.mp hj).2 d').2.le
  have e := congrArg (det (u i)) (h.delta hu ne.symm)
  have ee (j) : det (u i) (u j) = -det (u j) (u i) := dswap _ _
  rw [dminus,dplus,det_sum] at e
  rw [dminus,dplus]
  simp_rw [ee,sum_neg_distrib] at e
  simp_rw [ee]
  linarith

lemma Sweep.support (h : Sweep u r) (hu : ∑ i, u i = 0) (i k : ι) :
    0 ≤ det (u i) (corner u r k - corner u r i) := by
  by_cases e : i = k
  · simp [e,det]
  rcases le_total 0 (det (u i) (u k)) with d|d
  · exact h.front hu e d
  · have g := h.behind hu e d
    rw [dminus,dplus] at g
    rw [dminus]; linarith

lemma Sweep.strict (h : Sweep u r) (hu : ∑ i, u i = 0) {i j k : ι}
    (ne : i ≠ k) (d : 0 ≤ det (u i) (u k)) (hj : Arc (r i) (r j) (r k)) :
    0 < det (u i) (corner u r k - corner u r i) := by
  rw [h.delta hu ne,dplus,dself,zero_add,det_sum]
  exact sum_pos' (fun l hl => (h.turn i l k (mem_filter.mp hl).2 d).1.le)
    ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩,(h.turn i j k hj d).1⟩

lemma Sweep.realize (h : Sweep u r) (hu : ∑ i, u i = 0) (hr : Rays u)
    (hn : 3 ≤ Fintype.card ι) :
    ∃ P : Polygon ι, P.v = corner u r ∧ P.edge = u := by
  obtain ⟨σ,hσ⟩ := close_perm (corner u r) (fun i => corner u r i + u i) (by
    intro f
    have e := telescope univ r u h.inj f
    rw [hu,sub_self,sum_sub_distrib,sub_eq_zero] at e
    exact e.symm)
  have ee (i j) : tri (corner u r i) (corner u r (σ i)) (corner u r j) =
      det (u i) (corner u r j - corner u r i) := by rw [tri,hσ,add_sub_cancel_left]
  refine ⟨⟨corner u r,σ,fun i j => (ee i j).symm ▸ h.support hu i j,?_⟩,rfl,?_⟩
  · intro i k ne
    rw [ee,ee]
    have e1 := h.support hu i k
    have e2 := h.support hu i (σ k)
    by_contra! hh
    have zero : det (u i) (corner u r k - corner u r i) = 0 := by linarith
    simp only [hσ,dminus,dplus] at e2 hh
    rw [dminus] at zero e1
    have d : det (u i) (u k) = 0 := by linarith
    obtain ⟨a,ha,eq⟩ := hr.opp i k ne d
    obtain ⟨j,ji,jk⟩ : ∃ j : ι, j ≠ i ∧ j ≠ k := by
      by_contra! hn'
      have bound : (univ : Finset ι) ⊆ {i,k} := by
        intro j _
        simp only [mem_insert,mem_singleton]
        exact or_iff_not_imp_left.mpr (hn' j)
      have := card_le_card bound
      simp [ne] at this
      omega
    rcases arcs (h.inj.ne ne) (h.inj.ne ji) (h.inj.ne jk) with hj|hj
    · have g := h.strict hu ne d.ge hj
      rw [dminus] at g; linarith
    · have g := h.strict hu ne.symm (by rw [dswap,d]; simp) (show Arc (r k) (r j) (r i) by
        unfold Arc at hj ⊢; tauto)
      have he : det (u k) (corner u r i - corner u r k) =
          a*det (u i) (corner u r k - corner u r i) := by rw [eq]; simp [det]; ring
      rw [he,dminus,zero,mul_zero] at g
      exact (lt_irrefl _ g)
  · funext i
    change corner u r (σ i) - corner u r i = u i
    rw [hσ,add_sub_cancel_left]

