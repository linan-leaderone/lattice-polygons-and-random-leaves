import Research.Geometry
import Research.PolygonTools
open Finset Filter Topology
noncomputable section
namespace Plane
variable {ι : Type} [Fintype ι]

structure Digit where
  a : ℕ
  b : ℕ
  m : ℕ
  s : Bool
  t : Bool
  pa : 0 < a
  pb : 0 < b
  pm : 0 < m
  co : b.Coprime a

namespace Digit
def sg (s : Bool) : ℝ := if s then 1 else -1
@[simp] lemma sg_abs (s) : |sg s| = 1 := by unfold sg; split <;> norm_num
lemma sg_ne (s) : sg s ≠ 0 := by unfold sg; split <;> norm_num
lemma sg_grid (s) : ∃ x : ℤ, sg s = x := by
  unfold sg
  split
  · exact ⟨1,by simp⟩
  · exact ⟨-1,by simp⟩

variable (c : Digit)
def w := sg c.t * c.m
def vec (z : ℕ) : V := (c.w * sg c.s * z,c.w*c.b)
def base := c.vec c.a
lemma wabs : |c.w| = c.m := by simp [w,abs_mul]
lemma wne : c.w ≠ 0 := mul_ne_zero (sg_ne _) (Nat.cast_ne_zero.mpr c.pm.ne')
lemma vx : |c.base.1| = (c.m:ℝ)*c.a := by simp [base,vec,abs_mul,wabs]
lemma vy : |c.base.2| = (c.m:ℝ)*c.b := by simp [base,vec,abs_mul,wabs]
lemma vg (z : ℕ) : Grid (c.vec z) := by
  obtain ⟨i,hi⟩ := sg_grid c.t
  obtain ⟨j,hj⟩ := sg_grid c.s
  exact ⟨i*c.m*j*z,i*c.m*c.b,by simp [vec,w,hi,hj]⟩

lemma signed (x : ℤ) : ∃ s, (x:ℝ) = sg s * x.natAbs := by
  by_cases h : 0 ≤ x
  · exact ⟨true,by simp [sg,abs_of_nonneg h]⟩
  · exact ⟨false,by simp [sg,abs_of_neg (lt_of_not_ge h)]⟩

lemma of_grid {v : V} (g : Grid v) (hx : v.1 ≠ 0) (hy : v.2 ≠ 0) :
    ∃ c : Digit, v = c.base := by
  obtain ⟨x,y,rfl⟩ := g
  simp at hx hy
  have xp := Int.natAbs_pos.mpr hx
  have yp := Int.natAbs_pos.mpr hy
  let m := x.natAbs.gcd y.natAbs
  have pm : 0 < m := Nat.gcd_pos_of_pos_left _ xp
  obtain ⟨s,hs⟩ := signed x
  obtain ⟨t,ht⟩ := signed y
  have ax : (m:ℝ) * (↑(x.natAbs/m):ℝ) = x.natAbs := by
    exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_left x.natAbs y.natAbs)
  have ay : (m:ℝ) * (↑(y.natAbs/m):ℝ) = y.natAbs := by
    exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_right x.natAbs y.natAbs)
  have si : sg (s == t) * sg t = sg s := by cases s <;> cases t <;> norm_num [sg]
  refine ⟨⟨x.natAbs/m,y.natAbs/m,m,s == t,t,Nat.div_pos (Nat.le_of_dvd xp
      (Nat.gcd_dvd_left _ _)) pm,Nat.div_pos (Nat.le_of_dvd yp (Nat.gcd_dvd_right _ _)) pm,
      pm,(Nat.coprime_div_gcd_div_gcd pm).symm⟩,?_⟩
  apply Prod.ext
  · change (x:ℝ) = sg t*m*sg (s == t)*(↑(x.natAbs/m):ℝ)
    rw [hs,← ax,← si]; ring
  · change (y:ℝ) = sg t*m*(↑(y.natAbs/m):ℝ)
    rw [ht,← ay]; ring

open Lattice
def code {l : ℕ} (r : Fin l) := (chosen c.pb c.pa c.co r.isLt).choose
lemma spec {l : ℕ} (r : Fin l) :
    0 < c.code r ∧ c.b.Coprime (c.code r) ∧
    rank c.b.primeFactors (c.code r) = assign c.b.primeFactors l c.a r.val ∧
    |(c.code r:ℝ)-l*c.a| ≤ 2*l*4^#c.b.primeFactors :=
  (chosen c.pb c.pa c.co r.isLt).choose_spec

def copy {l : ℕ} (r : Fin l) := c.vec (c.code r)

lemma recover {d : Digit} {l : ℕ} {r q : Fin l} (h : det (c.copy r) (d.copy q) = 0) :
    c.a = d.a ∧ c.b = d.b ∧ sg c.s = sg d.s ∧ r = q ∧ c.code r = d.code q := by
  have hc := c.spec r
  have hd := d.spec q
  have e : sg c.s * (c.code r:ℝ)*d.b = sg d.s * (d.code q:ℝ)*c.b := by
    apply mul_left_cancel₀ (mul_ne_zero c.wne d.wne)
    simp only [det,copy,vec] at h
    linarith
  have E : c.code r*d.b = d.code q*c.b := by
    have E' := congrArg abs e
    simp [abs_mul] at E'
    exact_mod_cast E'
  have b : c.b = d.b := by
    apply Nat.dvd_antisymm
    · apply hc.2.1.dvd_of_dvd_mul_left
      rw [E]; exact dvd_mul_left _ _
    · apply hd.2.1.dvd_of_dvd_mul_left
      rw [← E]; exact dvd_mul_left _ _
  have z : c.code r = d.code q := Nat.eq_of_mul_eq_mul_right d.pb (by rw [E,b])
  rw [z,b] at e
  have se := mul_right_cancel₀ (Nat.cast_ne_zero (R:=ℝ) |>.mpr hd.1.ne')
    (mul_right_cancel₀ (Nat.cast_ne_zero (R:=ℝ) |>.mpr d.pb.ne') e)
  have eq := hc.2.2.1
  rw [z,b,hd.2.2.1] at eq
  have co : d.b.Coprime c.a := b ▸ c.co
  obtain ⟨a,rr⟩ := blocks_disjoint q.isLt r.isLt ((ok_iff d.pb _).mpr d.co)
    ((ok_iff d.pb _).mpr co) eq
  exact ⟨a.symm,b,se,Fin.ext rr.symm,z⟩

end Digit
end Plane
