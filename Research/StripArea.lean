import Research.Strips
open Finset Filter Topology
noncomputable section
namespace Plane
variable {ι : Type} [Fintype ι]
namespace Strip
variable {m : ℕ}

lemma coeff (m n p : ℕ) :
    3*double (m*n) (m*p) ≤ (m:ℝ)^3*cubic n p := by
  rcases le_total p n with h|h
  · refine le_trans (sum_le _ _ (Nat.mul_le_mul_left m h)) ?_
    rw [cubic,min_eq_right h,max_eq_left h]
    push_cast; exact le_of_eq (by ring)
  · rw [double_comm]
    refine le_trans (sum_le _ _ (Nat.mul_le_mul_left m h)) ?_
    rw [cubic,min_eq_left h,max_eq_right h]
    push_cast; exact le_of_eq (by ring)

lemma pair (p q : Ix m) :
    K (raw p) (raw q) = 4*h p*h q*|(k p:ℝ)-k q| := by
  have e : det (raw p) (raw q) = 2*h p*h q*((k p:ℝ)-k q) := by
    simp [det,raw]; ring
  have h' (x : Ix m) : signY (raw x) = 1 := if_pos (hp x).le
  rw [K,h',h',e,abs_mul,abs_of_pos (mul_pos (mul_pos (by norm_num) (hp p)) (hp q))]
  ring

lemma posneg (x y : V) (p : 0 < x.2) (q : 0 < y.2) :
    K (-x) y = 0 ∧ K x (-y) = 0 ∧ K (-x) (-y) = K x y := by
  simp [K,signY,p.le,q.le,p.not_ge,q.not_ge,det]

def rowcost (m : ℕ) (i j : Rows) :=
  ∑ v : Col m i, ∑ w : Col m j, K (raw (m:=m) ⟨i,v⟩) (raw (m:=m) ⟨j,w⟩)

lemma rowcost_eq (i j : Rows) (m : ℕ) :
    rowcost m i j = (i.val.residues.length:ℝ)*j.val.residues.length*
      (4*i.val.h*j.val.h)*double (m*i.val.t) (m*j.val.t) := by
  have attach (l : ℕ) (f : ℤ → ℝ) : ∑ p : ↥(win l), f p.val = ∑ p ∈ win l, f p := sum_attach _ _
  simp only [rowcost,Col,Fintype.sum_prod_type,pair,h,k,sum_const,card_univ,
    Fintype.card_coe,(info i).2.2.2.1,(info j).2.2.2.1,nsmul_eq_mul,← mul_sum]
  rw [double_comm,double]
  have e (l n : ℕ) : (∑ x ∈ win l, ∑ y ∈ win n, |(x:ℝ)-y|) = ∑ x ∈ win l, ∑ y ∈ win n, |(y:ℝ)-x| :=
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => abs_sub_comm _ _
  rw [← e (m*i.val.t) (m*j.val.t)]
  simp_rw [← attach]
  ring

lemma rowcost_le (m : ℕ) (i j : Rows) :
    3*rowcost m i j ≤ 4*(m:ℝ)^3*entry i.val j.val := by
  have g := mul_le_mul_of_nonneg_left (coeff m i.val.t j.val.t)
    (show 0 ≤ (i.val.residues.length:ℝ)*j.val.residues.length*(4*i.val.h*j.val.h) by positivity)
  rw [rowcost_eq,entry]
  push_cast
  linarith only [g]

lemma ref_closed (m) : ∑ i : Idx m, refV i = 0 := by
  simp [Fintype.sum_prod_type,refV]

lemma ref_area (m : ℕ) : 3*eightArea (refV (m:=m)) ≤ 8*(m:ℝ)^3*98598014912408 := by
  have key (p q : Ix m) := posneg (raw p) (raw q) (hp p) (hp q)
  have e : eightArea (refV (m:=m)) =
      2*(∑ i : Rows, ∑ j : Rows, rowcost m i j) := by
    unfold eightArea
    have z (p q : Ix m) : K (raw p) (-raw q) = 0 := (key p q).2.1
    have z' (p q : Ix m) : K (-raw p) (raw q) = 0 := (key p q).1
    have zz (p q : Ix m) : K (-raw p) (-raw q) = K (raw p) (raw q) := (key p q).2.2
    simp only [Idx,Fintype.sum_prod_type,Fintype.sum_bool,refV,if_true,Bool.false_eq_true,if_false,
      z,z',zz,sum_const_zero,add_zero,zero_add,← two_mul]
    congr 1
    simp only [Ix,Fintype.sum_sigma,rowcost]
    exact sum_congr rfl fun _ _ => sum_comm
  have z : (∑ i : Rows, ∑ j : Rows, (entry i.val j.val:ℝ)) = 98598014912408 := by
    exact_mod_cast checked_area
  have g := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ => rowcost_le m i j
  rw [e]
  simp only [← mul_sum,z] at g
  linarith only [g]
#print axioms ref_area
end Strip
end Plane
