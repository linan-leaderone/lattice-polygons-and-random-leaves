import Research.DistanceLaw
open Finset Filter Topology
noncomputable section
namespace Spider

variable {m : ℕ}

/-- Rooted tree representation. The center is none, all other labels have
one parent, one step closer to none. The index on an arm is zero-based. -/
abbrev Vtx (m : ℕ) := Option (Fin m × ℕ)
def node (i : Fin m) : ℕ → Vtx m
  | 0 => none
  | j+1 => some (i,j)
def parent : Vtx m → Vtx m
  | none => none
  | some (i,j) => node i j
def present (x : Fin m → ℕ) : Vtx m → Prop
  | none => True
  | some (i,j) => j < x i
def adjacent (x : Fin m → ℕ) (v w : Vtx m) :=
  present x v ∧ present x w ∧ v ≠ w ∧ (parent v = w ∨ parent w = v)
def leaf (x : Fin m → ℕ) (v : Vtx m) := ∃! w, adjacent x v w

lemma rooted (i : Fin m) (j : ℕ) : parent^[j] (node i j) = none := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply]; exact ih

lemma node_ok (i : Fin m) (j) (x : Fin m → ℕ) : present x (node i j) ↔ j ≤ x i := by
  cases j <;> simp [present,node]; omega

lemma parent_inside {x : Fin m → ℕ} {v : Vtx m} (h : present x v) : present x (parent v) := by
  rcases v with _|⟨i,j⟩
  · trivial
  exact (node_ok _ _ _).mpr (Nat.le_of_lt h)

lemma forward {x : Fin m → ℕ} {i : Fin m} {j : ℕ} (h : j < x i) :
    adjacent x (some (i,j)) (node i j) := by
  refine ⟨h,parent_inside (v:=some (i,j)) h,?_,.inl rfl⟩
  cases j <;> simp [node]

lemma arm_leaf (x : Fin m → ℕ) (i : Fin m) (j : ℕ) :
    leaf x (some (i,j)) ↔ j+1 = x i := by
  constructor
  · rintro ⟨w,h,unique⟩
    have h' : j < x i := h.1
    by_contra hn
    have he : adjacent x (some (i,j)) (some (i,j+1)) :=
      ⟨h',show j+1 < x i by omega,by simp,.inr rfl⟩
    have e := (unique _ (forward h')).trans (unique _ he).symm
    cases j <;> simp [node] at e; omega
  · intro e
    refine ⟨node i j,forward (by omega),?_⟩
    rintro w ⟨_,hw,_,g|g⟩
    · exact g.symm
    rcases w with _|⟨a,_|b⟩
    · cases g
    · cases g
    · simp [parent,node] at g
      simp [present,g] at hw
      omega

lemma root_neighbors (x : Fin m → ℕ) (i : Fin m) :
    adjacent x none (some (i,0)) ↔ i ∈ live x := by simp [adjacent,present,parent,node]

lemma root_not_leaf {x : Fin m → ℕ} (h : 2 ≤ #(live x)) : ¬ leaf x none := by
  rintro ⟨w,_,hw⟩
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp h
  have e := (hw _ ((root_neighbors _ _).mpr hi)).trans (hw _ ((root_neighbors _ _).mpr hj)).symm
  simp [ne] at e

lemma all_leaves {x : Fin m → ℕ} (h : 2 ≤ #(live x)) (v : Vtx m) :
    leaf x v ↔ ∃! i, i ∈ live x ∧ v = some (i,x i-1) := by
  rcases v with _|⟨a,j⟩
  · simp [root_not_leaf h,ExistsUnique]
  rw [arm_leaf]
  constructor
  · intro e
    refine ⟨a,by simp; omega,?_⟩
    intro b hb
    exact (Prod.mk.inj (Option.some.inj hb.2)).1.symm
  · rintro ⟨i,⟨hi,eq⟩,_⟩
    simp at hi eq
    obtain ⟨rfl,h⟩ := eq
    omega

lemma delete_tip {x : Fin m → ℕ} {i : Fin m} (hi : i ∈ live x) (v : Vtx m) :
    present (trim x i) v ↔ present x v ∧ v ≠ some (i,x i-1) := by
  simp at hi
  rcases v with _|⟨a,j⟩
  · simp [present]
  by_cases h : a = i
  · subst a; simp [present,trim]; omega
  · simp [present,trim,h]

lemma last_path {x : Fin m → ℕ} (h : #(live x) ≤ 1) {i : Fin m}
    (hi : i ∈ live x) (v : Vtx m) :
    present x v ↔ ∃ j ≤ x i, v = node i j := by
  constructor
  · rcases v with _|⟨a,j⟩
    · exact fun _ => ⟨0,Nat.zero_le _,rfl⟩
    intro hv
    have ha : a ∈ live x := live_iff.mpr (lt_of_le_of_lt (Nat.zero_le j) hv)
    have eq := card_le_one.mp h a ha i hi
    subst a
    exact ⟨j+1,hv,rfl⟩
  · rintro ⟨j,hj,rfl⟩; exact (node_ok ..).mpr hj

lemma path_edges (x : Fin m → ℕ) (i : Fin m) {j b : ℕ} (hj : j ≤ x i) (hb : b ≤ x i) :
    adjacent x (node i j) (node i b) ↔ j+1=b ∨ b+1=j := by
  rw [adjacent,(node_ok ..),(node_ok ..),and_iff_right hj,and_iff_right hb]
  rcases j with _|_|j <;> rcases b with _|_|b <;> simp [node,parent]; omega

lemma terminal (x : Fin m → ℕ) {i : Fin m} {L : ℕ} (h : x i ≤ L) (j : ℕ) :
    ∑ r ∈ Icc 1 L, mark i r x * coin r j =
      if x i = 0 then 0 else coin (x i) j := by
  simp only [mark,ite_mul,zero_mul,one_mul,sum_ite_eq,mem_Icc]
  split_ifs <;> first | rfl | omega

#print axioms all_leaves
#print axioms delete_tip
#print axioms last_path
#print axioms path_edges
end Spider
