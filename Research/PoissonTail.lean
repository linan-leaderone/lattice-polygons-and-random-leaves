import Research.WeightsP
open Finset Filter Topology
noncomputable section
namespace Spider

lemma facMoment (r : ℕ) (t : ℝ) :
    HasSum (fun n : ℕ => (n.descFactorial r:ℝ)*p n t) (t^r) := by
  induction r with
  | zero => simpa using total_p t
  | succ r ih =>
    rw [← add_zero (t ^ (r+1)), ← show (∑ i ∈ range 1, (i.descFactorial (r+1):ℝ)*p i t) = 0 by simp,
      ← hasSum_nat_add_iff (f := fun n : ℕ => (n.descFactorial (r+1):ℝ)*p n t)]
    have h (n : ℕ) : ((n+1).descFactorial (r+1):ℝ)*p (n+1) t =
        (n.descFactorial r:ℝ)*p n t*t := by
      rw [Nat.succ_descFactorial_succ]
      push_cast
      linarith [congrArg (fun y => (n.descFactorial r:ℝ)*y) (p_next n t)]
    simpa only [h,pow_succ] using ih.mul_right t

lemma fourth (t : ℝ) : HasSum (fun n : ℕ => (t-(n:ℝ))^4*p n t) (t+3*t^2) := by
  have h := ((((facMoment 4 t).add ((facMoment 3 t).mul_left (6-4*t))).add
    ((facMoment 2 t).mul_left (7-12*t+6*t^2))).add
    ((facMoment 1 t).mul_left (1-4*t+6*t^2-4*t^3))).add ((total_p t).mul_left (t^4))
  convert h using 1
  · funext n
    obtain _|_|_|_|n := n <;> norm_num [Nat.descFactorial_succ] <;> ring
  · ring

lemma small_W {t : ℝ} (ht : 0 ≤ t) (L : ℕ) : L * W L t ≤ t := by
  have h : HasSum (fun n : ℕ => (n:ℝ)*p n t) t := by simpa using facMoment 1 t
  have e : HasSum (fun n : ℕ => p (n+L) t) (W L t) := by
    rw [hasSum_nat_add_iff (f:=fun n => p n t),W,sub_add_cancel]
    exact total_p t
  let s := ∑ i ∈ range L, (i:ℝ)*p i t
  have f : HasSum (fun n : ℕ => ((n+L:ℕ):ℝ)*p (n+L) t) (t-s) := by
    rw [hasSum_nat_add_iff (f:=fun n : ℕ => (n:ℝ)*p n t)]
    simpa [s] using h
  have hh : 0 ≤ s := sum_nonneg (fun i _ => mul_nonneg (by positivity) (p_nn i ht))
  exact le_trans (hasSum_le (fun n => mul_le_mul_of_nonneg_right
    (by exact_mod_cast Nat.le_add_left L n : (L:ℝ) ≤ ↑(n+L:ℕ)) (p_nn _ ht))
    (e.mul_left (L:ℝ)) f) (by linarith)

lemma telescope_p (k : ℕ) (t : ℝ) :
    ∑ n ∈ range (k+1), (t-(n:ℝ))*p n t = t*p k t := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,← p_next n]
    push_cast
    ring

lemma young (x y : ℝ) : 8*x^3*y ≤ 8*x^4 + y^4 := by
  linarith [sq_nonneg (y^2-2*x^2),sq_nonneg (2*x*(y-x))]

lemma point {L k : ℕ} (hk : k < L) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    8*x^3*(t*p k t) ≤ 8*x^4*(1-W L t) + (t+3*t^2) := by
  have h4 := (fourth t).summable.sum_le_tsum (range (k+1)) fun n _ =>
    mul_nonneg (by positivity) (p_nn _ ht)
  rw [(fourth t).tsum_eq] at h4
  rw [W,sub_sub_cancel,← telescope_p,mul_sum]
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
    (range_mono hk) (fun i _ _ => p_nn i ht)) (by positivity : 0 ≤ 8*x^4)) h4)
  rw [mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro n _
  rw [← mul_assoc, ← add_mul]
  exact mul_le_mul_of_nonneg_right (young _ _) (p_nn _ ht)

lemma late_bound {u : ℕ} (hu : 10 ≤ u) {k : ℕ} (hk : k < u^12)
    {t : ℝ} (ht : 3*(u:ℝ)^12 / 4 ≤ t) :
    p k t ≤ 3/(4*(u:ℝ)^9) + (1/(u:ℝ)^5)*(1-W (u^12) t) := by
  have hu' : (10:ℝ) ≤ u := by exact_mod_cast hu
  have up : 0 < (u:ℝ) := by linarith
  have t0 : 3 ≤ t := by
    have h1 : (10:ℝ)^12 ≤ (u:ℝ)^12 := by gcongr
    linarith
  have tp : 0 < t := by linarith
  let x := t/(u:ℝ)^5
  have xp : 0 < x := by unfold x; positivity
  have f : t+3*t^2 ≤ 8*x^3*t*(3/(4*(u:ℝ)^9)) := by
    have e : 8*x^3*t*(3/(4*(u:ℝ)^9)) = t^2 * (6*t^2/(u:ℝ)^24) := by
      unfold x; field_simp; ring
    rw [e]
    apply le_trans (b := t^2 * (27/8:ℝ))
    · nlinarith
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply (le_div_iff₀ (by positivity)).mpr
    linarith [pow_le_pow_left₀ (by positivity) ht 2]
  apply le_of_mul_le_mul_left _ (show 0 < 8*x^3*t by positivity)
  have he : 8*x^3*t*(1/(u:ℝ)^5) = 8*x^4 := by unfold x;ring
  rw [mul_add,← mul_assoc _ (1/_),he,mul_assoc _ t]
  linarith [point hk tp.le x]

lemma early_bound {u : ℕ} (hu : 10 ≤ u) :
    W (u^12) (3*(u:ℝ)^12/4)^(u^4-1) ≤ 1/(4*(u:ℝ)^9) := by
  let t := 3*(u:ℝ)^12/4
  have up : (0:ℝ) < u := by exact_mod_cast (show 0 < u by omega)
  have ht : 0 ≤ t := by unfold t;positivity
  have h : W (u^12) t ≤ 3/4 := by
    apply le_of_mul_le_mul_left _ (show 0 < ((u^12:ℕ):ℝ) by positivity)
    apply (small_W ht _).trans
    unfold t
    push_cast
    exact le_of_eq (by ring)
  have hpow : 4*(u:ℝ)^9 ≤ (4/3:ℝ)^(u^4-1) := by
    have e : (u:ℝ)^3/3 ≤ (4/3:ℝ)^(u^3) := by
      have hh := one_add_mul_le_pow (show (-2:ℝ) ≤ 1/3 by norm_num) (u^3)
      rw [show (1:ℝ)+1/3=4/3 by norm_num] at hh
      push_cast at hh
      linarith
    calc
      _ ≤ ((u:ℝ)^3/3)^4 := by
        have h1 : (10:ℝ)^3 ≤ (u:ℝ)^3 := by gcongr;exact_mod_cast hu
        linarith [show 0 ≤ (u:ℝ)^9 by positivity,mul_le_mul_of_nonneg_left h1 (show 0 ≤ (u:ℝ)^9 by positivity)]
      _ ≤ ((4/3:ℝ)^(u^3))^4 := by gcongr
      _ ≤ _ := by
        rw [← pow_mul]
        apply pow_le_pow_right₀ (by norm_num)
        have hz : 0 < u^3 := by positivity
        rw [show u^4=u^3*u by ring]
        have := Nat.mul_le_mul_left (u^3) hu
        omega
  apply (pow_le_pow_left₀ (W_box _ ht).1 h (u^4-1)).trans
  rw [show (3/4:ℝ)=(4/3:ℝ)⁻¹ by norm_num,inv_pow,← one_div]
  exact one_div_le_one_div_of_le (by positivity) hpow

end Spider
