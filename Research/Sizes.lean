import Research.Budget
open Finset Filter Topology
noncomputable section
namespace Plane
variable {ι : Type} [Fintype ι]

def cutoff (R : ℕ) : ℝ := (2*(128*(R:ℝ)^2)*R)^8 * (((4:ℝ)^4)^(4^4))^2

lemma small_rank {n R : ℕ} {H : ℝ} (hp : 0 < H)
    (hc : cutoff R ≤ n) (hw : (n:ℝ)^3 ≤ H^2)
    (c : Digit) (hm : c.m ≤ 128*R^2) (hb : (c.b:ℝ) ≤ H) :
    2*(c.m:ℝ)*4^#c.b.primeFactors * n * R ≤ H := by
  let a := 2*(128*(R:ℝ)^2)*R
  let C := ((4:ℝ)^4)^(4^4)
  let D := (4:ℝ)^#c.b.primeFactors
  have hC : 0 ≤ C := by unfold C; positivity
  have hD : 0 ≤ D := by unfold D; positivity
  have h : D^4 ≤ C*(c.b:ℝ) := by
    unfold C D
    exact_mod_cast Lattice.omega_power c.pb 4
  have h1 : D^4 ≤ C*H := h.trans (mul_le_mul_of_nonneg_left hb hC)
  have h2 : a^8*C^2 ≤ n := hc
  have m' : (c.m:ℝ) ≤ 128*(R:ℝ)^2 := by exact_mod_cast hm
  calc
    _ ≤ 2*(128*(R:ℝ)^2)*D*n*R := by change 2*(c.m:ℝ)*D*n*R ≤ _; gcongr
    _ = a*D*n := by unfold a; ring
    _ ≤ H := by
      apply le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) hp.le
      calc
        _ = a^8*(D^4)^2*(n:ℝ)^8 := by ring
        _ ≤ a^8*(C*H)^2*(n:ℝ)^8 := by gcongr
        _ = a^8*C^2*(n:ℝ)^8*H^2 := by ring
        _ ≤ (n:ℝ)*(n:ℝ)^8*H^2 := by gcongr
        _ = ((n:ℝ)^3)^3*H^2 := by ring
        _ ≤ (H^2)^3*H^2 := by gcongr
        _ = _ := by ring

lemma copy_error {l : ℕ} (c : Digit) (r : Fin l) {R n : ℕ} {H Y : ℝ}
    (hr : 0 < R) (hn : 0 < n) (hh : 0 < H)
    (hc : 2*(c.m:ℝ)*4^#c.b.primeFactors*n*R ≤ H) :
    fee ((l:ℝ)^2*H) (l*Y) (diag l 1 c.base - c.copy r) ≤ 1/((n:ℝ)*l*R) := by
  have hl : 0 < l := Nat.zero_lt_of_lt r.isLt
  have e : (diag l 1 c.base - c.copy r).1 =
      -(c.w*Digit.sg c.s)*((c.code r:ℝ)-l*c.a) := by
    simp [diag,Digit.copy,Digit.base,Digit.vec]; ring
  have e0 : (diag l 1 c.base - c.copy r).2 = 0 := by
    simp [diag,Digit.copy,Digit.base,Digit.vec]
  rw [fee,e0,abs_zero,zero_div,add_zero,e,abs_mul,abs_neg,abs_mul,c.wabs,Digit.sg_abs,mul_one]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ (c.m:ℝ)*(2*l*4^#c.b.primeFactors)*(n*l*R) := by
      gcongr
      exact (c.spec r).2.2.2
    _ = (l:ℝ)^2*(2*(c.m:ℝ)*4^#c.b.primeFactors*n*R) := by ring
    _ ≤ _ := by rw [one_mul]; gcongr

def liftMin (R n : ℕ) := (4*n+10)^2*R
lemma extra_bounds {l n R : ℕ} (hl : 0 < l) (hr : 0 < R)
    (h : liftMin R n ≤ l) {A B c k : ℝ} (ha : (l:ℝ)^2 ≤ A) (hb : (l:ℝ) ≤ B)
    (hc : 0 ≤ c) (_hk : 0 ≤ k) (hm : c ≤ 2*n*l) (ht : k ≤ 2*n) :
    k*(c/A+1/B) ≤ 1/(R:ℝ) ∧ (3*c+4)/A+3/B ≤ 1/(R:ℝ) := by
  have a : 0 < A := lt_of_lt_of_le (by positivity) ha
  have b : 0 < B := lt_of_lt_of_le (by positivity) hb
  have h' : (4*(n:ℝ)+10)^2*R ≤ l := by exact_mod_cast h
  have g : (4*(n:ℝ)+10)^2/l ≤ 1/(R:ℝ) :=
    (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by simpa using h')
  have h1 : (1:ℝ) ≤ l := by exact_mod_cast hl
  constructor
  · refine le_trans ?_ g
    calc
      _ ≤ 2*(n:ℝ)*(2*n*l/(l:ℝ)^2+1/l) := by gcongr
      _ = 2*(n:ℝ)*(2*n+1)/l := by field_simp; ring
      _ ≤ _ := div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  · refine le_trans ?_ g
    calc
      _ ≤ (3*(2*(n:ℝ)*l)+4*l)/(l:ℝ)^2 + 3/l := by
        refine add_le_add (div_le_div₀ (by positivity) (by linarith) (by positivity) ha)
          (by gcongr)
      _ = (6*(n:ℝ)+7)/l := by field_simp; ring
      _ ≤ _ := div_le_div_of_nonneg_right (by nlinarith) (by positivity)
end Plane
