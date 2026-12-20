import Research.Limits
open Finset Filter Topology
noncomputable section
namespace Plane
variable {ι : Type} [Fintype ι]
namespace Strip
def win (n : ℕ) := Ico (-(n:ℤ)) (n:ℤ)
lemma size_win (n) : #(win n) = 2*n := by rw [win,Int.card_Ico]; omega

lemma tel (f : ℤ → ℝ) (n : ℕ) :
    ∑ i ∈ win n, (f (i+1) - f i) = f n - f (-n) := by
  induction n with
  | zero => simp [win]
  | succ n ih =>
    have e : win (n+1) = insert (-((n:ℤ)+1)) (insert (n:ℤ) (win n)) := by
      ext i; simp [win]; omega
    rw [e,sum_insert (by simp [win]),sum_insert (by simp [win]),ih]
    push_cast
    rw [show -((n:ℤ)+1)+1 = -n by omega]
    ring

def prim (x : ℝ) := x*(x-1)/2
def anti (x : ℤ) := if 0 ≤ x then prim x else -prim x

lemma dAnti (i : ℤ) : anti (i+1) - anti i = |(i:ℝ)| := by
  rcases le_or_gt 0 i with h|h
  · rw [abs_of_nonneg (by exact_mod_cast h : (0:ℝ) ≤ i)]
    simp [anti,prim,h,show 0 ≤ i+1 by omega]; ring
  rw [abs_of_neg (by exact_mod_cast h : (i:ℝ) < 0)]
  by_cases e : i+1 = 0
  · rw [show i = -1 by omega]; norm_num [anti,prim]
  simp [anti,prim,h.not_ge,show ¬0 ≤ i+1 by omega]; ring

lemma one_sum (m : ℕ) (j : ℤ) (h : j ∈ win m) :
    ∑ i ∈ win m, |(i:ℝ)-j| = (m:ℝ)^2 + (j:ℝ)^2+j := by
  have f (i : ℤ) : |(i:ℝ)-j| = anti (i+1-j) - anti (i-j) := by
    rw [show i+1-j=i-j+1 by omega,dAnti,Int.cast_sub]
  simp_rw [f]
  rw [tel (fun i => anti (i-j)) m]
  have hj := mem_Ico.mp h
  have q : anti (-(m:ℤ)-j) = -prim ((-(m:ℤ)-j:ℤ):ℝ) := by
    unfold anti; split
    · rw [show -(m:ℤ)-j = 0 by omega]; norm_num [prim]
    · rfl
  rw [q,anti,if_pos (by omega)]
  simp [prim]; ring

def double (m n : ℕ) := ∑ j ∈ win n, ∑ i ∈ win m, |(i:ℝ)-j|

lemma sum_le (m n : ℕ) (h : n ≤ m) :
    3*double m n ≤ 2*(n:ℝ)*(3*(m:ℝ)^2+(n:ℝ)^2) := by
  let f (j : ℤ) := ((j:ℝ)^3-j)/3
  have he (j : ℤ) (hj : j ∈ win n) :
      ∑ i ∈ win m, |(i:ℝ)-j| = (m:ℝ)^2+(f (j+1)-f j) := by
    rw [one_sum m j (by simp [win] at *; omega)]
    simp [f]; ring
  rw [double,sum_congr rfl he,sum_add_distrib,tel,sum_const,size_win,nsmul_eq_mul]
  simp [f]; linarith [show 0 ≤ (n:ℝ) by positivity]

lemma double_comm (m n) : double m n = double n m := by
  unfold double
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => abs_sub_comm _ _
end Strip
end Plane
