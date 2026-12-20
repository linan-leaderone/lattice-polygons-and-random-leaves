import Research.PolygonGap
open Finset Filter Topology
noncomputable section
namespace Plane
variable {ι : Type} [Fintype ι]

def Arc (x y z : ℝ) : Prop :=
  x < y ∧ y < z ∨ y < z ∧ z < x ∨ z < x ∧ x < y
lemma arcs {x y z : ℝ} (h : x ≠ z) (h1 : y ≠ x) (h2 : y ≠ z) :
    Arc x y z ∨ Arc x z y := by unfold Arc; grind

/-- No zero vector and no duplicated oriented ray. -/
structure Rays (u : ι → V) : Prop where
  nz (i : ι) : u i ≠ 0
  opp (i j : ι) : i ≠ j → det (u i) (u j) = 0 →
    ∃ a : ℝ, 0 < a ∧ u j = (-a) • u i

structure Sweep (u : ι → V) (r : ι → ℝ) : Prop where
  inj : Function.Injective r
  sort : Sorted u r
  turn (i j k : ι) : Arc (r i) (r j) (r k) → 0 ≤ det (u i) (u k) →
    0 < det (u i) (u j) ∧ 0 < det (u j) (u k)

/-- A cut just below the horizontal. Horizontal left still precedes all downward edges. -/
lemma axis {u : ι → V} (h : Rays u) :
    ∃ t : ℝ, ∀ i, project t (u i) ≠ 0 ∧
    (0 < (u i).2 → 0 < project t (u i)) ∧ ((u i).2 < 0 → project t (u i) < 0) := by
  obtain ⟨b,hb⟩ := (Set.finite_range (fun i => -(u i).1/(u i).2)).bddAbove
  refine ⟨b+1,fun i => ?_⟩
  have H : -(u i).1/(u i).2 < b+1 :=
    lt_of_le_of_lt (hb (Set.mem_range_self i)) (by linarith)
  have p (hy : 0 < (u i).2) : 0 < project (b+1) (u i) := by
    unfold project; linarith [(div_lt_iff₀ hy).mp H]
  have q (hy : (u i).2 < 0) : project (b+1) (u i) < 0 := by
    unfold project; linarith [(div_lt_iff_of_neg hy).mp H]
  refine ⟨?_,p,q⟩
  rcases lt_trichotomy (u i).2 0 with hy|hy|hy
  · exact (q hy).ne
  · simp only [project,hy,mul_zero,add_zero]
    exact fun e => h.nz i (Prod.ext e hy)
  · exact (p hy).ne'

def goes (a b : Prop) (x y : ℝ) := (a ∧ ¬ b) ∨ ((a ↔ b) ∧ x < y)
def leftTurn (a b : Prop) (x y : ℝ) := ((a ↔ b) ∧ x < y) ∨ (¬(a ↔ b) ∧ y < x)
def weakTurn (a b : Prop) (x y : ℝ) := ((a ↔ b) ∧ x ≤ y) ∨ (¬(a ↔ b) ∧ y ≤ x)

lemma angular {a b c : Prop} {x y z p q r : ℝ}
    (hpq : p < q ↔ goes a b x y) (hqr : q < r ↔ goes b c y z)
    (hrp : r < p ↔ goes c a z x)
    (h : Arc p q r) (w : weakTurn a c x z) :
    leftTurn a b x y ∧ leftTurn b c y z := by
  unfold goes at *
  unfold Arc at h
  unfold leftTurn
  unfold weakTurn at w
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> simp [ha,hb,hc] at * <;> grind

lemma turn_equiv {A B d x y : ℝ} (ha : A ≠ 0) (hb : B ≠ 0) (e : d = A*B*(y-x)) :
    (0 < d ↔ leftTurn (0 < A) (0 < B) x y) ∧
    (0 ≤ d ↔ weakTurn (0 < A) (0 < B) x y) := by
  rw [e]
  unfold leftTurn weakTurn
  rcases ha.lt_or_gt with p|p <;> rcases hb.lt_or_gt with q|q
  · simp [p.not_gt,q.not_gt,mul_pos_iff_of_pos_left (mul_pos_of_neg_of_neg p q),
      mul_nonneg_iff_of_pos_left (mul_pos_of_neg_of_neg p q)]
  · have hn := mul_neg_of_neg_of_pos p q
    rw [show A*B*(y-x) = -(A*B)*(x-y) by ring]
    rw [mul_pos_iff_of_pos_left (neg_pos.mpr hn),mul_nonneg_iff_of_pos_left (neg_pos.mpr hn)]
    simp [p.not_gt,q]
  · have hn := mul_neg_of_pos_of_neg p q
    rw [show A*B*(y-x) = -(A*B)*(x-y) by ring]
    rw [mul_pos_iff_of_pos_left (neg_pos.mpr hn),mul_nonneg_iff_of_pos_left (neg_pos.mpr hn)]
    simp [p,q.not_gt]
  · simp [p,q,mul_pos_iff_of_pos_left (mul_pos p q),mul_nonneg_iff_of_pos_left (mul_pos p q)]

lemma exists_sweep {u : ι → V} (h : Rays u) : ∃ r, Sweep u r := by
  obtain ⟨t,ht⟩ := axis h
  let z i := project t (u i)
  let q i := (u i).2 / z i
  have hn (i) : z i ≠ 0 := (ht i).1
  have hq (i) : 0 ≤ q i := by
    rcases lt_trichotomy (u i).2 0 with e|e|e
    · exact div_nonneg_of_nonpos e.le ((ht i).2.2 e).le
    · simp [q,e]
    · exact div_nonneg e.le ((ht i).2.1 e).le
  obtain ⟨b,hb⟩ := (Set.finite_range q).bddAbove
  let r i := if 0 < z i then q i else b+1+q i
  have go (i j) : r i < r j ↔ goes (0 < z i) (0 < z j) (q i) (q j) := by
    have hi : q i ≤ b := hb (Set.mem_range_self i)
    have hj : q j ≤ b := hb (Set.mem_range_self j)
    have ei := hq i
    have ej := hq j
    by_cases a : 0 < z i <;> by_cases c : 0 < z j <;> simp [r,goes,a,c] <;> linarith
  have he (i j) : det (u i) (u j) = z i * z j * (q j-q i) := by
    unfold q
    field_simp [hn i,hn j]
    unfold z project det
    ring
  have eq (i j) := turn_equiv (hn i) (hn j) (he i j)
  have inj : Function.Injective r := by
    intro i j e
    by_contra ne
    have hij := (go i j).not.mp (not_lt_of_ge e.ge)
    have hji := (go j i).not.mp (not_lt_of_ge e.le)
    unfold goes at hij hji
    have same : 0 < z i ↔ 0 < z j := by tauto
    have qe : q i = q j := le_antisymm (le_of_not_gt fun h' => hji (.inr ⟨same.symm,h'⟩))
      (le_of_not_gt fun h' => hij (.inr ⟨same,h'⟩))
    obtain ⟨a,ha,hj⟩ := h.opp i j ne (by rw [he,qe,sub_self,mul_zero])
    have hz : z j = -a*z i := by simp [z,project,hj]; ring
    rcases (hn i).lt_or_gt with d|d
    · exact d.not_gt (same.mpr (by rw [hz]; exact mul_pos_of_neg_of_neg (neg_neg_of_pos ha) d))
    · exact (show z j < 0 by rw [hz]; exact mul_neg_of_neg_of_pos (neg_neg_of_pos ha) d).not_gt
        (same.mp d)
  refine ⟨r,inj,⟨?_,?_⟩,?_⟩
  · intro i j e
    unfold signY at e
    split_ifs at e with hj hi hi <;> try linarith
    have hneg := (ht j).2.2 (lt_of_not_ge hj)
    have hpos : 0 < q j := div_pos_of_neg_of_neg (lt_of_not_ge hj) hneg
    apply (go i j).mpr
    rcases hi.eq_or_lt with h0|hp
    · by_cases hp : 0 < z i
      · exact .inl ⟨hp,hneg.not_gt⟩
      · exact .inr ⟨iff_of_false hp hneg.not_gt,by simpa [q,← h0] using hpos⟩
    · exact .inl ⟨(ht i).2.1 hp,hneg.not_gt⟩
  · intro i j hsign hij
    apply (eq i j).2.mpr
    rcases hij.eq_or_lt with e|e
    · cases inj e; exact .inl ⟨Iff.rfl,le_rfl⟩
    rcases (go i j).mp e with ⟨hi,hj⟩|h'
    · right
      refine ⟨fun e => hj (e.mp hi),?_⟩
      · have yi : 0 ≤ (u i).2 := le_of_not_gt fun hh => ((ht i).2.2 hh).not_gt hi
        have yj : (u j).2 ≤ 0 := le_of_not_gt fun hh => hj ((ht j).2.1 hh)
        have e0 : (u j).2 = 0 := by
          unfold signY at hsign
          split_ifs at hsign <;> linarith
        simpa [q,e0] using hq i
    · exact .inl ⟨h'.1,h'.2.le⟩
  · intro i j k h' d
    exact ⟨(eq i j).1.mpr (angular (go i j) (go j k) (go k i) h' ((eq i k).2.mp d)).1,
      (eq j k).1.mpr (angular (go i j) (go j k) (go k i) h' ((eq i k).2.mp d)).2⟩
end Plane
