import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
open Finset Filter Topology
noncomputable section
namespace Spider

/-- Poisson weights, used as analytic test functions for the finite recursion. -/
def p (n : ℕ) (t : ℝ) := t^n / (n.factorial : ℝ) * Real.exp (-t)
def W (c : ℕ) (t : ℝ) := 1 - ∑ j ∈ range c, p j t

lemma p_nn (k : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ p k t := by
  unfold p
  positivity

lemma total_p (t : ℝ) : HasSum (fun n => p n t) 1 := by
  have he : HasSum (fun n => t^n / (n.factorial:ℝ)) (Real.exp t) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp ℝ t
  simpa only [← Real.exp_add,add_neg_cancel,Real.exp_zero] using he.mul_right (Real.exp (-t))

lemma W_box (n : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ W n t ∧ W n t ≤ 1 := by
  have h := (total_p t).summable.sum_le_tsum (range n) (fun j _ => p_nn j ht)
  rw [(total_p t).tsum_eq] at h
  exact ⟨sub_nonneg.mpr h,sub_le_self _ (sum_nonneg fun j _ => p_nn j ht)⟩

lemma p_le (n : ℕ) {t : ℝ} (ht : 0 ≤ t) : p n t ≤ 1 := by
  exact (single_le_sum (f:=fun j => p j t) (fun j _ => p_nn j ht)
    (mem_range.mpr (Nat.lt_succ_self n))).trans (sub_nonneg.mp (W_box (n+1) ht).1)

lemma p_init (n : ℕ) : p n 0 = if n = 0 then 1 else 0 := by
  cases n <;> simp [p]

@[simp] lemma W_zero (t : ℝ) : W 0 t = 1 := by simp [W]
lemma W_init {n : ℕ} (hn : 0 < n) : W n 0 = 0 := by simp [W,p_init,hn]

lemma p_lim (n : ℕ) : Tendsto (p n) atTop (𝓝 0) := by
  unfold p
  simpa [div_mul_eq_mul_div] using
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).div_const (n.factorial:ℝ)

lemma W_lim (n : ℕ) : Tendsto (W n) atTop (𝓝 1) := by
  have h := tendsto_finset_sum (range n) (fun i _ => p_lim i)
  simpa [W] using (tendsto_const_nhds (x := (1:ℝ))).sub h

lemma p_next (n : ℕ) (t : ℝ) : ((n:ℝ)+1)*p (n+1) t = t*p n t := by
  unfold p
  rw [Nat.factorial_succ,pow_succ]
  push_cast
  have : 0 < (n.factorial:ℝ) := by positivity
  field_simp
  ring

lemma dp0 (t : ℝ) : HasDerivAt (p 0) (-p 0 t) t := by
  unfold p
  simpa using ((hasDerivAt_id' t).neg.exp)

lemma dp (n : ℕ) (t : ℝ) : HasDerivAt (p (n+1)) (p n t - p (n+1) t) t := by
  have dh := (((hasDerivAt_id' t).pow (n+1)).div_const ((n+1).factorial:ℝ)).fun_mul
    ((hasDerivAt_id' t).neg.exp)
  convert dh using 1
  simp [p,Nat.factorial_succ]
  have : 0 < (n.factorial:ℝ) := by positivity
  field_simp
  ring

lemma dW (n : ℕ) (t : ℝ) : HasDerivAt (W (n+1)) (p n t) t := by
  induction n with
  | zero => unfold W; simpa using (dp0 t).const_sub 1
  | succ n ih =>
    have e : W (n+1+1) = fun x => W (n+1) x - p (n+1) x := by
      ext x
      simp only [W,sum_range_succ]
      ring
    rw [e]
    convert ih.sub (dp n t) using 1
    ring

/-- An expectation is certified by an antiderivative and two endpoints. -/
def Total (f : ℝ → ℝ) (z : ℝ) : Prop :=
  ∃ A : ℝ → ℝ, A 0 = 0 ∧ Tendsto A atTop (𝓝 z) ∧ ∀ t, HasDerivAt A (f t) t

lemma mono {f g : ℝ → ℝ} {a b : ℝ} (h : ∀ t, HasDerivAt f (g t) t)
    (hn : ∀ t ≥ a, 0 ≤ g t) (hab : a ≤ b) : f a ≤ f b := by
  have hm : MonotoneOn f (Set.Ici a) := monotoneOn_of_hasDerivWithinAt_nonneg
    (convex_Ici a) (continuous_iff_continuousAt.mpr (fun x => (h x).continuousAt)).continuousOn
    (fun x _ => (h x).hasDerivWithinAt) (fun x hx => hn x (interior_subset hx))
  exact hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hab) hab

