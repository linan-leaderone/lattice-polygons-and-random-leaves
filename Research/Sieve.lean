import Research.PolygonTools
open Finset Filter Topology
noncomputable section
namespace Plane.Sieve

def primes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47]
def wt : List ℕ → ℕ → ℕ
  | [], _ => 1
  | p :: s, b => (if b%p = 0 then p-1 else p) * wt s b

def D := primes.prod
def v (b : ℕ) := (wt primes b:ℝ)/D
def sum1 (f : ℕ → ℝ) (n : ℕ) := ∑ b ∈ range n, f (b+1)
def S := sum1 v
def U := sum1 (fun b => (b:ℝ)^2*v b)
def check (a b : ℕ) : Bool := decide (40000*a^3 ≤ 27*41^2*D^2*b)
def test : ℕ → ℕ × ℕ × Bool
  | 0 => (0,0,true)
  | n+1 =>
    let t := test n
    let w := wt primes (n+1)
    let a := t.1 + w
    let b := t.2.1 + (n+1)^2*w
    (a,b,t.2.2 && check a b)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma certificate : (test 1500).2.2 = true := by decide +kernel

lemma Dpos : 0 < D := by decide +kernel
lemma vnn (b) : 0 ≤ v b := by unfold v; positivity
lemma snn (n) : 0 ≤ S n := by unfold S sum1; exact sum_nonneg fun i _ => vnn (i+1)
set_option maxHeartbeats 600000 in
lemma t_spec (n) : ((test n).1:ℝ) = D*S n ∧ ((test n).2.1:ℝ) = D*U n := by
  have hd : (D:ℝ) ≠ 0 := by exact_mod_cast Dpos.ne'
  induction n with
  | zero => simp [test,S,U,sum1]
  | succ n ih =>
    simp only [test,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,ih.1,ih.2,S,U,sum1,sum_range_succ,
      Nat.cast_one,mul_add]
    have h (n : ℕ) : (D:ℝ)*v n = wt primes n := mul_div_cancel₀ _ hd
    constructor
    · rw [h]
    · rw [mul_left_comm (D:ℝ) _ (v _),h]

lemma step (n) : (test (n+1)).2.2 = true ↔ (test n).2.2 = true ∧
    check (test (n+1)).1 (test (n+1)).2.1 = true := by
  simp [test]

lemma cert_prefix {n : ℕ} (hn : n ≤ 1500) : (test n).2.2 = true := by
  suffices ∀ k ≥ n, (test k).2.2 = true → (test n).2.2 = true from this 1500 hn certificate
  intro k h
  induction k,h using Nat.le_induction with
  | base => exact id
  | succ k _ ih => exact fun e => ih ((step k).mp e).1

set_option maxHeartbeats 800000 in
lemma checked {n : ℕ} (hn : n ≤ 1500) : 40000*S n^3 ≤ 27*41^2*U n := by
  have h : check (test n).1 (test n).2.1 = true := by
    cases n with
    | zero => rfl
    | succ n => exact ((step _).mp (cert_prefix hn)).2
  have g : 40000*((test n).1:ℝ)^3 ≤ 27*41^2*(D:ℝ)^2*(test n).2.1 := by
    exact_mod_cast of_decide_eq_true h
  rw [(t_spec n).1,(t_spec n).2] at g
  have hd : 0 < (D:ℝ) := by exact_mod_cast Dpos
  apply le_of_mul_le_mul_left _ (pow_pos hd 3)
  linarith only [g]

lemma small {n : ℕ} (hn : n ≤ 1500) {T : ℝ} (ht : 0 ≤ T) :
    S n*T^2 - U n ≤ 41/100*T^3 := by
  have h := checked hn
  have e := mul_nonneg (sq_nonneg (3*41*T-200*S n)) (by linarith [snn n] :
    0 ≤ 2*3*41*T+200*S n)
  linarith only [h,e]

#print axioms certificate
end Plane.Sieve
