import Research.Limits
open Finset Filter Topology
noncomputable section
namespace Plane
variable {ι : Type} [Fintype ι]
namespace Strip

structure Row where
  h : ℕ
  t : ℕ
  residues : List ℕ
  deriving DecidableEq

def rows : List Row :=
  [⟨1,2081,[0]⟩,
   ⟨2,1037,[1,2]⟩,
   ⟨3,687,[1,2]⟩,
   ⟨4,511,[1,3,6]⟩,
   ⟨5,404,[1,2,3,4]⟩,
   ⟨6,332,[1,5,8,10]⟩,
   ⟨7,280,[1,2,3,4,5,6]⟩,
   ⟨8,240,[1,3,5,7,10,14]⟩,
   ⟨9,209,[1,2,4,5,7,8]⟩,
   ⟨10,183,[1,3,7,9,12,14,16,18]⟩,
   ⟨11,161,[1,2,3,4,5,6,7,8,9,10]⟩,
   ⟨12,142,[1,5,7,11,14,22]⟩,
   ⟨13,125,[1,2,3,4,5,6,7,8,9,10,11,12]⟩,
   ⟨14,110,[1,3,5,9,11,13,16,18,20,22,24,26]⟩,
   ⟨15,96,[1,2,4,7,8,11,13,14]⟩,
   ⟨16,83,[1,3,5,7,9,11,13,15,18,22,26,30]⟩,
   ⟨17,71,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16]⟩,
   ⟨18,58,[1,5,7,11,13,17,20,22,26,28,32,34]⟩,
   ⟨19,45,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]⟩,
   ⟨20,29,[1,3,7,9,11,13,17,19,22,26,34,38]⟩]

def ok (i : Row) : Bool :=
  decide (0 < i.h ∧ i.h ≤ 20 ∧ i.t ≤ 2100 ∧ i.residues.Nodup) &&
  i.residues.all (fun a => decide (a < 2*i.h) &&
    i.residues.all (fun b => decide (a ≠ b + i.h)))

def separated (i j : Row) : Bool :=
  decide (i.h ≠ j.h) && i.residues.all (fun a =>
    j.residues.all (fun b => decide (a*j.h ≠ b*i.h)))

def cubic (a b : ℕ) := 2*min a b*(3*(max a b)^2+(min a b)^2)
def count (i : Row) := 4*i.residues.length*i.t
def entry (i j : Row) :=
  i.residues.length*j.residues.length*i.h*j.h*cubic i.t j.t

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
lemma nodup : rows.Nodup := by decide +kernel
lemma valid : rows.all ok = true := by decide +kernel
lemma distinct : rows.Pairwise (fun i j => separated i j = true) := by decide +kernel
lemma size_test : (rows.map count).sum = 103520 := by decide +kernel
lemma area_test : (rows.map (fun i => (rows.map (entry i)).sum)).sum =
    98598014912408 := by decide +kernel

abbrev Rows := ↥rows.toFinset
def res (i : Rows) := i.val.residues.toFinset
lemma info (i : Rows) : 0 < i.val.h ∧ i.val.h ≤ 20 ∧ i.val.t ≤ 2100 ∧
    #(res i) = i.val.residues.length ∧ ∀ a ∈ res i, a < 2*i.val.h ∧
    ∀ b ∈ res i, a ≠ b+i.val.h := by
  have h := List.all_eq_true.mp valid _ (List.mem_toFinset.mp i.property)
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  rcases h with ⟨⟨a,b,c,d⟩,e⟩
  exact ⟨a,b,c,List.toFinset_card_of_nodup d,by simpa [res] using e⟩

lemma apart (i j : Rows) (h : i ≠ j) :
    i.val.h ≠ j.val.h ∧ ∀ a ∈ res i, ∀ b ∈ res j, a*j.val.h ≠ b*i.val.h := by
  let p (x y : Row) := x = y ∨ separated x y = true ∨ separated y x = true
  have h' := List.Pairwise.forall_of_forall_of_flip (R:=p) (l:=rows)
    (fun _ _ => Or.inl rfl) (distinct.imp (fun e => Or.inr (Or.inl e)))
    (distinct.imp (fun e => Or.inr (Or.inr e)))
    (List.mem_toFinset.mp i.property) (List.mem_toFinset.mp j.property)
  rcases h' with e|e|e
  · exact (h (Subtype.ext e)).elim
  · simpa [separated,res] using e
  · simp only [separated,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at e
    exact ⟨Ne.symm e.1,fun a ha b hb => Ne.symm
      (e.2 b (List.mem_toFinset.mp hb) a (List.mem_toFinset.mp ha))⟩

lemma rows_sum (f : Row → ℕ) : (∑ i : Rows, f i.val) = ∑ i ∈ rows.toFinset, f i :=
  sum_attach rows.toFinset f

lemma checked_count : ∑ i : Rows, count i.val = 103520 := by
  rw [rows_sum count,List.sum_toFinset _ nodup]
  exact size_test

lemma checked_area : ∑ i : Rows, ∑ j : Rows, entry i.val j.val = 98598014912408 := by
  have e (i : Row) : ∑ j : Rows, entry i j.val = (rows.map (entry i)).sum := by
    rw [rows_sum (entry i),List.sum_toFinset _ nodup]
  simp_rw [e]
  rw [rows_sum (fun i => (rows.map (entry i)).sum),List.sum_toFinset _ nodup]
  exact area_test

#print axioms area_test
end Strip
end Plane
