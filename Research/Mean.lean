import Research.Sieve
open Finset Filter Topology
noncomputable section
namespace Plane.Sieve

def frac (s : List ℕ) (b : ℕ) := (wt s b:ℝ)/(s.prod:ℝ)
def mean : List ℕ → ℝ
  | [] => 1
  | p :: s => (1-1/(p:ℝ)^2)*mean s
def drift : List ℕ → ℝ
  | [] => 1
  | p :: s => (1+1/(p:ℝ))*drift s

def Valid (s : List ℕ) := s.Nodup ∧ ∀ p ∈ s, Nat.Prime p
lemma ready : Valid primes := by
  unfold Valid primes
  constructor
  · decide
  · simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
    decide
lemma sublist {p s} (h : Valid (p::s)) : p.Prime ∧ p ∉ s ∧ Valid s :=
  ⟨h.2 p (by simp),(List.nodup_cons.mp h.1).1,(List.nodup_cons.mp h.1).2,
    fun q hq => h.2 q (List.mem_cons_of_mem _ hq)⟩

lemma factor {p : ℕ} (hp : p.Prime) (s : List ℕ) (b) :
    frac (p::s) b = (if p ∣ b then 1-1/(p:ℝ) else 1)*frac s b := by
  have h := hp.one_lt
  have hp' : (p:ℝ) ≠ 0 := by positivity
  rw [frac,frac,wt,List.prod_cons,Nat.cast_mul,Nat.cast_mul,mul_div_mul_comm]
  congr 1
  by_cases e : p ∣ b
  · rw [if_pos e,if_pos (Nat.mod_eq_zero_of_dvd e),Nat.cast_sub (by omega : 1 ≤ p),
      Nat.cast_one,sub_div,div_self hp']
  · rw [if_neg e,if_neg (fun h => e (Nat.dvd_of_mod_eq_zero h)),div_self hp']

lemma skip_prime {p : ℕ} (hp : p.Prime) {s} (h : Valid s) (he : p ∉ s) (b) :
    frac s (b*p) = frac s b := by
  induction s with
  | nil => simp [frac,wt]
  | cons q s ih =>
    obtain ⟨hq,_,hs⟩ := sublist h
    have hne : q ≠ p := fun e => he (by simp [e])
    simp only [factor hq,hq.dvd_mul,Nat.prime_dvd_prime_iff_eq hq hp,
      or_iff_left hne,ih hs (fun g => he (List.mem_cons_of_mem _ g))]

lemma step_sum {p : ℕ} {s : List ℕ} (h : Valid (p::s)) (n : ℕ) :
    sum1 (frac (p::s)) n = sum1 (frac s) n - sum1 (frac s) (n/p)/(p:ℝ) := by
  obtain ⟨hp,ne,hs⟩ := sublist h
  have h0 := hp.pos
  have aux (b) : frac (p::s) b =
      frac s b - (if p ∣ b then frac s b else 0)/(p:ℝ) := by
    rw [factor hp]; split <;> ring
  have g : (∑ i ∈ range n with p ∣ i+1, frac s (i+1)) = sum1 (frac s) (n/p) := by
    symm
    unfold sum1
    apply sum_bij' (fun i _ => (i+1)*p-1) (fun j _ => (j+1)/p-1)
    · intro i hi
      have a := (Nat.le_div_iff_mul_le h0).mp (Nat.succ_le_of_lt (mem_range.mp hi))
      have b : 0 < (i+1)*p := by positivity
      exact mem_filter.mpr ⟨mem_range.mpr ((Nat.sub_lt b Nat.one_pos).trans_le a),by rw [Nat.sub_add_cancel b]; exact dvd_mul_left _ _⟩
    · intro j hj
      obtain ⟨a,b⟩ := mem_filter.mp hj
      have e := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos j) b) h0
      exact mem_range.mpr ((Nat.sub_lt e Nat.one_pos).trans_le (Nat.div_le_div_right (mem_range.mp a : j+1 ≤ n)))
    · intro i _
      rw [Nat.sub_add_cancel (by exact Nat.mul_pos (Nat.succ_pos i) h0),Nat.mul_div_cancel _ h0,
        Nat.add_sub_cancel]
    · intro j hj
      have b := (mem_filter.mp hj).2
      have e := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos j) b) h0
      rw [Nat.sub_add_cancel e,Nat.div_mul_cancel b,Nat.add_sub_cancel]
    · intro i _
      rw [Nat.sub_add_cancel (by exact Nat.mul_pos (Nat.succ_pos i) h0),skip_prime hp hs ne]
  simp only [sum1,aux,sum_sub_distrib,div_eq_mul_inv,← sum_mul,← sum_filter]
  rw [g]; rfl

lemma avg {s} (h : Valid s) : 0 ≤ mean s ∧ mean s ≤ 1 ∧
    ∀ n, |sum1 (frac s) n - mean s*n| ≤ drift s-1 := by
  induction s with
  | nil => simp [mean,sum1,frac,wt,drift]
  | cons p s ih =>
    obtain ⟨hp,_,hs⟩ := sublist h
    obtain ⟨a,b,c⟩ := ih hs
    have hp1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
    have hp0 : 0 < (p:ℝ) := by linarith
    have h1 : 1/(p:ℝ)^2 ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
    rw [mean]
    refine ⟨mul_nonneg (sub_nonneg.mpr h1) a,
      mul_le_one₀ (by linarith [show 0 ≤ 1/(p:ℝ)^2 by positivity]) a b,?_⟩
    intro n
    let y := sum1 (frac s) (n/p) - mean s*((n:ℝ)/p)
    have d : |y| ≤ drift s := by
      have f : (↑(n/p):ℝ) ≤ (n:ℝ)/p := (le_div_iff₀ hp0).mpr
        (by exact_mod_cast Nat.div_mul_le_self n p)
      have g : (n:ℝ)/p ≤ (↑(n/p):ℝ)+1 := (div_le_iff₀ hp0).mpr (by
        have lt : n/p < n/p+1 := by omega
        exact_mod_cast ((Nat.div_lt_iff_lt_mul hp.pos).mp lt).le)
      unfold y
      rw [abs_le]
      constructor <;> linarith [(abs_le.mp (c (n/p))).1,(abs_le.mp (c (n/p))).2,
        mul_le_mul_of_nonneg_left f a,mul_le_mul_of_nonneg_left g a]
    rw [step_sum h,drift]
    have e : sum1 (frac s) n - sum1 (frac s) (n/p)/(p:ℝ) - (1-1/(p:ℝ)^2)*mean s*n =
        sum1 (frac s) n - mean s*n - y/p := by unfold y; ring
    rw [e]
    apply (abs_sub _ _).trans
    rw [abs_div,abs_of_pos hp0]
    linarith [c n,div_le_div_of_nonneg_right d hp0.le,show drift s/(p:ℝ) = 1/p*drift s by ring]

lemma avg_bound (n : ℕ) : S n ≤ 611/1000*(n:ℝ) + 7/2 := by
  have a : mean primes ≤ 611/1000 := by norm_num [primes,mean]
  have b : drift primes ≤ 1+7/2 := by norm_num [primes,drift]
  have c : |S n - mean primes*n| ≤ drift primes-1 := (avg ready).2.2 n
  linarith [(abs_le.mp c).2,mul_le_mul_of_nonneg_right a (Nat.cast_nonneg n)]
end Plane.Sieve
