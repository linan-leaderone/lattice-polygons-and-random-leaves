import Research.WeightsP
open Finset Filter Topology
noncomputable section
namespace Spider


/-- Path with n edges. j counts edges from the left end. Each deletion removes
one of the two endpoints with probability 1/2. -/
def coin : ℕ → ℕ → ℝ
  | 0, j => if j = 0 then 1 else 0
  | n+1, 0 => coin n 0 / 2
  | n+1, j+1 => (coin n (j+1) + coin n j) / 2

lemma coin_eq (n j : ℕ) : coin n j = (n.choose j : ℝ) / 2^n := by
  induction n generalizing j with
  | zero => cases j <;> simp [coin]
  | succ n ih =>
    cases j <;> simp [coin, ih, Nat.choose_succ_succ, pow_succ] <;> field_simp <;> ring

lemma coin_nn (n j : ℕ) : 0 ≤ coin n j := by rw [coin_eq]; positivity

lemma sum_div {α : Type} (s : Finset α) (f : α → ℝ) (c : ℝ) :
    (∑ i ∈ s, f i)/c = ∑ i ∈ s, f i/c := by simp only [div_eq_mul_inv,sum_mul]

lemma coin_sum {n L : ℕ} (h : n ≤ L) : ∑ j ∈ range (L+1), coin n j = 1 := by
  rw [← sum_subset (range_mono (Nat.succ_le_succ h)) (by
    intro j _ hj
    rw [coin_eq,Nat.choose_eq_zero_of_lt (by simp at hj; omega)]
    simp)]
  simp_rw [coin_eq]
  rw [← sum_div,← Nat.cast_sum,Nat.sum_range_choose]
  simp

lemma column (L j : ℕ) : ∑ r ∈ range (L+1), coin r j ≤ 2 := by
  induction L generalizing j with
  | zero => simp [coin]; split <;> norm_num
  | succ L ih =>
    rw [sum_range_succ']
    cases j with
    | zero =>
      simp only [coin,if_true,← sum_div]
      linarith [ih 0]
    | succ j =>
      simp only [coin,Nat.succ_ne_zero,if_false,← sum_div,sum_add_distrib]
      linarith [ih (j+1),ih j]

lemma col_pos (L j : ℕ) :
    ∑ r ∈ Icc 1 L, coin r j ≤ if j = 0 then 1 else 2 := by
  have h := column L j
  have e : range (L+1) = insert 0 (Icc 1 L) := by ext r; simp; omega
  rw [e,sum_insert (by simp),coin] at h
  split_ifs at * <;> linarith

def pathCollision (n : ℕ) := ∑ j ∈ range (n+1), (coin n j)^2

lemma path_eq (n : ℕ) : pathCollision n = (n.centralBinom : ℝ) / 4^n := by
  have e : n.centralBinom = ∑ i ∈ range (n+1), n.choose i ^ 2 := by
    rw [Nat.centralBinom_eq_two_mul_choose,two_mul,Nat.add_choose_eq,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => n.choose i * n.choose j)]
    refine sum_congr rfl fun i hi => ?_
    rw [Nat.choose_symm (show i ≤ n from Nat.le_of_lt_succ (mem_range.mp hi)),sq]
  rw [pathCollision, e,Nat.cast_sum, sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [coin_eq,div_pow,← pow_mul,mul_comm n, pow_mul]; norm_num

lemma path_rec (n : ℕ) : 2*((n:ℝ)+1)*pathCollision (n+1) =
    (2*(n:ℝ)+1)*pathCollision n := by
  have h : ((n:ℝ)+1)*((n+1).centralBinom:ℝ) = 2*(2*(n:ℝ)+1)*(n.centralBinom:ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  rw [path_eq,path_eq,pow_succ]
  field_simp
  linarith [congrArg (fun x : ℝ => x*4^n) h]

lemma path_sq (n : ℕ) (hn : 0 < n) : 1 ≤ 4*(n:ℝ)*(pathCollision n)^2 := by
  induction n,hn using Nat.le_induction with
  | base => norm_num [path_eq, Nat.centralBinom, Nat.choose]
  | succ n _ ih =>
    rw [Nat.cast_succ]
    apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)+1 by positivity)
    have e := congrArg (fun x : ℝ => x^2) (path_rec n)
    dsimp at e
    nlinarith only [e, sq_nonneg (pathCollision n),
      mul_le_mul_of_nonneg_left ih (show 0 ≤ (n:ℝ)+1 by positivity)]

lemma path_lo {u : ℕ} (hu : 0 < u) :
    1/(2*(u:ℝ)^8) ≤ pathCollision (u^16) := by
  have h := path_sq (u^16) (by positivity)
  rw [Nat.cast_pow] at h
  have hp : 0 ≤ pathCollision (u^16) := by rw [path_eq]; positivity
  rw [div_le_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith only [h]
#print axioms path_lo
end Spider
