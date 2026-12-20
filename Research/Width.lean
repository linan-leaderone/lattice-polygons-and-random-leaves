import Research.Geometry
open Finset Filter Topology
noncomputable section
namespace Plane
variable {ι : Type} [Fintype ι]

def NoPair (d : Bool) (u : ι → V) :=
  d = true → ∀ i j, i ≠ j → u i ≠ -u j

namespace Polygon
variable (P : Polygon ι)
def X := ∑ i, |(P.edge i).1|
def Y := ∑ i, |(P.edge i).2|
lemma Xnn : 0 ≤ P.X := sum_nonneg fun _ _ => abs_nonneg _
lemma Ynn : 0 ≤ P.Y := sum_nonneg fun _ _ => abs_nonneg _

structure Model (d : Bool) (a : ℝ) : Prop where
  area : P.twice = a
  grid (i) : Grid (P.v i)
  pair : NoPair d P.edge

lemma Model.edge_grid {P : Polygon ι} {d a} (g : P.Model d a) (i : ι) : Grid (P.edge i) := by
  rw [edge,sub_eq_add_neg]
  exact (g.grid _).add (g.grid _).neg

def rot (x : V) : V := (-x.2,x.1)
lemma rot_sub (x y : V) : rot x - rot y = rot (x-y) := by ext <;> simp [rot]; ring
lemma rot_det (x y : V) : det (rot x) (rot y) = det x y := by simp [rot,det]; ring
lemma rot_tri (x y z : V) : tri (rot x) (rot y) (rot z) = tri x y z := by
  rw [tri,rot_sub,rot_sub,rot_det]; rfl
def rotated : Polygon ι where
  v i := rot (P.v i)
  next := P.next
  support i j := by rw [rot_tri]; exact P.support i j
  separate i j h := by rw [rot_tri,rot_tri]; exact P.separate i j h

lemma rot_edge (i) : P.rotated.edge i = rot (P.edge i) := rot_sub _ _
lemma sh_edge (t : ℝ) (i) : (P.sheared t).edge i = shear t (P.edge i) := shear_sub _ _ _
lemma Model.rotate {P : Polygon ι} {d a} (g : P.Model d a) : P.rotated.Model d a := by
  constructor
  · simpa only [twice,rotated,rot_det] using g.area
  · intro i
    change Grid (rot (P.v i))
    obtain ⟨b,c,e⟩ := g.grid i
    exact ⟨-c,b,by rw [e]; simp [rot]⟩
  · intro h i j e eq
    rw [rot_edge,rot_edge] at eq
    apply g.pair h _ _ e
    simp [rot,Prod.ext_iff] at eq ⊢
    exact ⟨eq.2,by linarith [eq.1]⟩

lemma Model.shift {P : Polygon ι} {d a} (g : P.Model d a) (n : ℤ) : (P.sheared n).Model d a := by
  constructor
  · simpa only [twice,sheared,shear_det] using g.area
  · intro i
    change Grid (shear n (P.v i))
    obtain ⟨b,c,e⟩ := g.grid i
    exact ⟨b+n*c,c,by rw [e]; simp [shear]⟩
  · intro h i j e eq
    rw [sh_edge,sh_edge] at eq
    apply g.pair h _ _ e
    simp [shear,Prod.ext_iff] at eq ⊢
    exact ⟨by linarith [eq.1,congrArg (fun x : ℝ => (n:ℝ)*x) eq.2],eq.2⟩

lemma Ynat {d a} (g : P.Model d a) : ∃ n : ℕ, P.Y = n := by
  have ha (i) : ∃ n : ℕ, |(P.edge i).2| = n := by
    obtain ⟨b,c,e⟩ := g.edge_grid i
    exact ⟨c.natAbs,by rw [e,Int.cast_natAbs,Int.cast_abs]⟩
  choose n hn using ha
  exact ⟨∑ i, n i,by simp [Y,hn]⟩

lemma Ypos (hp : 0 < P.twice) : 0 < P.Y := by
  by_contra! hh
  have hz (i : ι) : (P.edge i).2 = 0 := abs_nonpos_iff.mp
    ((single_le_sum (f:=fun j => |(P.edge j).2|) (fun _ _ => abs_nonneg _) (mem_univ i)).trans hh)
  have he : P.twice = 0 := by
    have h0 : ∀ i, det (P.v i) (P.v (P.next i)) =
        (P.v i).1*(P.v i).2 - (P.v (P.next i)).1*(P.v (P.next i)).2 := by
      intro i
      have e : (P.v (P.next i)).2 = (P.v i).2 := sub_eq_zero.mp (hz i)
      rw [det,e]; ring
    simp only [twice,h0,sum_sub_distrib,Equiv.sum_comp P.next (fun i => (P.v i).1*(P.v i).2),
      sub_self]
  exact hp.ne' he

lemma reduce_row (i : ι) :
    ∃ n : ℤ, |(P.edge i).2| * (P.sheared n).X ≤ P.R i + |(P.edge i).2| * P.Y / 2 := by
  let x := (P.edge i).1
  let y := (P.edge i).2
  let t := round (x/y)
  refine ⟨-t,?_⟩
  by_cases hy : y = 0
  · simpa only [show (P.edge i).2 = 0 from hy,abs_zero,zero_mul,zero_div,add_zero] using P.Rnn i
  have he : |x - (t:ℝ)*y| ≤ |y| / 2 := by
    calc
      _ = |x/y - (t:ℝ)| * |y| := by rw [← abs_mul,sub_mul,div_mul_cancel₀ x hy]
      _ ≤ 1/2*|y| := mul_le_mul_of_nonneg_right (abs_sub_round _) (abs_nonneg _)
      _ = _ := by ring
  rw [X,R,Y,mul_sum,mul_sum]
  rw [div_eq_mul_inv,Finset.sum_mul,← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [sh_edge,Int.cast_neg,← abs_mul]
  have eq : (P.edge i).2*(shear (-(t:ℝ)) (P.edge j)).1 =
      -det (P.edge i) (P.edge j) + (x - (t:ℝ)*y)*(P.edge j).2 := by
    simp [det,shear,x,y]; ring
  rw [eq]
  refine le_trans (abs_add_le _ _) ?_
  rw [abs_neg,abs_mul]
  have h := mul_le_mul_of_nonneg_right he (abs_nonneg (P.edge j).2)
  unfold y at h
  linarith


lemma small_width {d a} (g : P.Model d a) (hp : 0 < a) :
    ∃ Q : Polygon ι, Q.Model d a ∧ 0 < Q.Y ∧ Q.Y ≤ Q.X ∧ Q.X*Q.Y ≤ 12*a := by
  classical
  let b (n : ℕ) := ∃ Q : Polygon ι, Q.Model d a ∧ Q.Y = n
  have h : ∃ n, b n := by
    obtain ⟨n,e⟩ := P.Ynat g
    exact ⟨n,P,g,e⟩
  obtain ⟨Q,hQ,e⟩ := Nat.find_spec h
  have h0 : 0 < Q.twice := hQ.area.symm ▸ hp
  have hY := Q.Ypos h0
  have hmin (n : ℤ) : Q.Y ≤ (Q.sheared n).X := by
    let S := (Q.sheared n).rotated
    have hg : S.Model d a := (hQ.shift n).rotate
    obtain ⟨m,em⟩ := S.Ynat hg
    have he : S.Y = (Q.sheared n).X := by simp [S,Y,X,rot_edge,rot]
    rw [e,← he,em]
    exact_mod_cast Nat.find_min' h (show b m from ⟨S,hg,em⟩)
  let K := 6*a+Q.Y^2/2
  have find : ∃ n : ℤ, (Q.sheared n).X*Q.Y ≤ K := by
    by_contra! hh
    have hless (i) (hi : 0 < |(Q.edge i).2|) :
        |(Q.edge i).2| * K < (Q.R i + |(Q.edge i).2| * Q.Y/2)*Q.Y := by
      obtain ⟨n,hn⟩ := Q.reduce_row i
      exact (mul_lt_mul_of_pos_left (hh n) hi).trans_le
        (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hn hY.le)
    have hn (i) : |(Q.edge i).2| * K ≤ (Q.R i + |(Q.edge i).2| * Q.Y/2)*Q.Y := by
      rcases (abs_nonneg (Q.edge i).2).eq_or_lt with u|u
      · simp only [← u,zero_mul,zero_div,add_zero]
        exact mul_nonneg (Q.Rnn _) hY.le
      exact (hless i u).le
    obtain ⟨i,hi'⟩ : ∃ i, 0 < |(Q.edge i).2| := by
      by_contra! hl
      exact hY.not_ge (sum_nonpos fun i _ => hl i)
    have hs := sum_lt_sum (fun i (_ : i ∈ univ) => hn i) ⟨i,mem_univ _,hless i hi'⟩
    simp only [← Finset.sum_mul,sum_add_distrib,div_eq_mul_inv] at hs
    have H : ∑ i, Q.R i ≤ 6*a := hQ.area ▸ Q.difference_bound h0
    unfold K at hs
    unfold Y at hs hY
    linarith [mul_le_mul_of_nonneg_right H hY.le]
  obtain ⟨n,hn⟩ := find
  have hy : (Q.sheared n).Y = Q.Y := by simp [Y,sh_edge,shear]
  refine ⟨_,hQ.shift n,hy.symm ▸ hY,hy.symm ▸ hmin n,?_⟩
  rw [hy]
  unfold K at hn
  nlinarith [mul_le_mul_of_nonneg_right (hmin n) hY.le]

#print axioms small_width
end Polygon
end Plane
