import Research.RowsBound
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
open Finset Filter Topology Real
noncomputable section
namespace Plane
variable {ι : Type} [Fintype ι]

structure Cloud (ι : Type) where
  b : ι → ℕ
  x : ι → ℝ
  hb (i) : 0 < b i
  inj : Function.Injective x
  grid (i) : ∃ a : ℤ, (b i).Coprime a.natAbs ∧ (a:ℝ) = b i*x i

namespace Cloud
variable (P : Cloud ι)
def w (i : ι) : ℝ := P.b i
omit [Fintype ι] in
lemma wp (i) : 0 < P.w i := by unfold w; exact_mod_cast P.hb i
def W := ∑ i, P.w i
def μ := ∑ i, P.w i*P.x i
def r (s : ℝ) := ∑ i, P.w i*|P.x i-s|
def area := ∑ i, ∑ j, P.w i*P.w j*|P.x i-P.x j|
def part (s : ℝ) := ∑ i, ∑ j, P.w i*P.w j*|min (P.x i) s-min (P.x j) s|
def pot (s θ : ℝ) := 2*P.part s-2*P.W^2*s-2*P.W*P.r s*cos θ

lemma wn : 0 ≤ P.W := sum_nonneg fun i _ => (P.wp i).le
lemma rn (s) : 0 ≤ P.r s := sum_nonneg fun i _ => mul_nonneg (P.wp i).le (abs_nonneg _)

lemma basic (s) : P.area ≤ 2*P.W*P.r s := by
  unfold area
  calc
    _ ≤ ∑ i, ∑ j, P.w i*P.w j*(|P.x i - s|+|P.x j-s|) := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_
        (mul_nonneg (P.wp _).le (P.wp _).le)
      simpa [abs_sub_comm s] using abs_sub_le (P.x i) s (P.x j)
    _ = _ := by
      have e (i j) : P.w i*P.w j*(|P.x i-s|+|P.x j-s|) =
          (P.w i*|P.x i-s|)*P.w j + P.w i*(P.w j*|P.x j-s|) := by ring
      simp only [e,sum_add_distrib,← mul_sum,← sum_mul,W,r]
      ring

set_option maxHeartbeats 1200000 in
lemma endpoints (s : ℝ) :
    P.part s ≤ P.W*(P.W*s-P.μ+P.r s) ∧
    P.area-P.part s ≤ P.W*(P.μ-P.W*s+P.r s) := by
  have aux (x y : ℝ) :
      2*|min x s-min y s| ≤ (s-x+|x-s|)+(s-y+|y-s|) ∧
      2*(|x-y|-|min x s-min y s|) ≤ (x-s+|x-s|)+(y-s+|y-s|) := by
    simp only [min_def,abs_eq_max_neg,max_def]
    split_ifs <;> constructor <;> linarith
  have sum2 (f : ι → ℝ) :
      (∑ i, ∑ j, P.w i*P.w j*(f i+f j)) = 2*P.W*(∑ i, P.w i*f i) := by
    have e (i j) : P.w i*P.w j*(f i+f j) = P.w i*f i*P.w j + P.w i*(P.w j*f j) := by ring
    simp only [e,sum_add_distrib,← mul_sum,← sum_mul,W]
    ring
  constructor
  · have g := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ =>
      mul_le_mul_of_nonneg_left (aux (P.x i) (P.x j)).1 (mul_nonneg (P.wp i).le (P.wp j).le)
    rw [sum2 (fun i => s-P.x i+|P.x i-s|)] at g
    simp only [mul_left_comm _ (2:ℝ),← mul_sum] at g
    have e : ∑ i, P.w i*(s-P.x i+|P.x i-s|) = P.W*s-P.μ+P.r s := by
      simp [W,μ,r,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,sum_mul]
    unfold part
    linarith only [g,congrArg (fun t => P.W*t) e]
  · have g := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ =>
      mul_le_mul_of_nonneg_left (aux (P.x i) (P.x j)).2 (mul_nonneg (P.wp i).le (P.wp j).le)
    rw [sum2 (fun i => P.x i-s+|P.x i-s|)] at g
    simp only [mul_left_comm _ (2:ℝ),← mul_sum] at g
    have e : ∑ i, P.w i*(P.x i-s+|P.x i-s|) = P.μ-P.W*s+P.r s := by
      simp [W,μ,r,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,sum_mul]
    rw [e] at g
    unfold area part
    simp only [← sum_sub_distrib,← mul_sub]
    linarith only [g]
end Cloud
end Plane
