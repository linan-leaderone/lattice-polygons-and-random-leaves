import Research.CubicBound
import Research.Count
open Finset Filter Topology
noncomputable section
namespace Plane
variable {ι : Type} [Fintype ι]
open Classical Real
namespace Polygon
variable (P : Polygon ι)

def partSet (z : ℝ) := univ.filter fun i =>
  (P.edge i).1 ≠ 0 ∧ (P.edge i).2 ≠ 0 ∧ signY (P.edge i) = z

def rowCost (i : ι) := ∑ j, K (P.edge i) (P.edge j)

lemma k_nn (x y) : 0 ≤ K x y := by
  unfold K signY
  apply mul_nonneg _ (abs_nonneg _)
  split_ifs <;> norm_num

lemma row_nn (i) : 0 ≤ P.rowCost i := sum_nonneg fun _ _ => k_nn ..

lemma count_part (_hp : 0 < P.twice) (hg : ∀ i, Grid (P.edge i)) (z : ℝ) :
    (#(P.partSet z):ℝ)^3 ≤ (27*41/3200)*π^2*
      ((∑ i ∈ P.partSet z, P.rowCost i)/2) + 589824*P.Y*#(P.partSet z) + 1 := by
  let s := P.partSet z
  let x (i : ↥s) := (P.edge i).1 / (P.edge i).2
  have prop (i : ↥s) : (P.edge i).1 ≠ 0 ∧ (P.edge i).2 ≠ 0 ∧ signY (P.edge i) = z :=
    (mem_filter.mp i.property).2
  have hn (i : ↥s) := (prop i).2.1
  have e (i j : ↥s) : det (P.edge i) (P.edge j) =
      (P.edge i).2*(P.edge j).2*(x i-x j) := by
    unfold det x;field_simp [hn i,hn j]
  have inj : Function.Injective x := by
    intro i j eq
    by_contra neg
    obtain ⟨t,ht,et⟩ := P.opposite (show i.val ≠ j.val from fun e => neg (Subtype.ext e))
      (by rw [e i j,eq,sub_self,mul_zero])
    have hs := (prop i).2.2.trans (prop j).2.2.symm
    rw [et] at hs
    simp only [signY,Prod.smul_snd,smul_eq_mul] at hs
    have nd := hn i
    rcases nd.lt_or_gt with g|g
    · have hh := mul_pos_of_neg_of_neg (neg_neg_of_pos ht) g
      rw [if_neg g.not_ge, if_pos hh.le] at hs; norm_num at hs
    · have hh := mul_neg_of_neg_of_pos (neg_neg_of_pos ht) g
      rw [if_pos g.le,if_neg hh.not_ge] at hs; norm_num at hs
  have ex (i : ↥s) : ∃ c : Digit, P.edge i = c.base :=
    Digit.of_grid (hg _) (prop i).1 (hn i)
  choose c hc using ex
  have grid (i : ↥s) : ∃ a : ℤ, (c i).b.Coprime a.natAbs ∧ (a:ℝ) = (c i).b*x i := by
    have eh : ((c i).b:ℝ)*x i = Digit.sg (c i).s * (c i).a := by
      unfold x
      rw [hc]
      simp only [Digit.base,Digit.vec]
      have nz := (c i).wne
      have nb : ((c i).b:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (c i).pb.ne'
      field_simp; ring
    by_cases h : (c i).s = true
    · exact ⟨(c i).a,by simpa using (c i).co,by simp [eh,Digit.sg,h]⟩
    exact ⟨-((c i).a:ℤ),by simpa using (c i).co,by simp [eh,Digit.sg,h]⟩
  let Q : Cloud ↥s := ⟨fun i => (c i).b,x,fun i => (c i).pb,inj,grid⟩
  have hw (i : ↥s) : Q.w i ≤ |(P.edge i).2| := by
    rw [hc,Digit.vy]
    exact le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℝ) (c i).b)
      (by exact_mod_cast (show 1 ≤ (c i).m from (c i).pm))
  have qw : Q.W ≤ P.Y := by
    refine (sum_le_sum fun i _ => hw i).trans ?_
    exact (sum_attach s (fun j => |(P.edge j).2|)).le.trans
      (sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _)
  have qa : Q.area ≤ (∑ i ∈ s, P.rowCost i)/2 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<2),← sum_attach s P.rowCost]
    unfold Cloud.area
    rw [sum_mul]
    refine sum_le_sum (s:=univ) fun i _ => ?_
    rw [sum_mul]
    have g := (sum_attach s (fun j => K (P.edge i) (P.edge j))).le.trans
      (sum_le_univ_sum_of_nonneg fun _ => k_nn ..)
    refine le_trans (sum_le_sum (s:=univ) fun j _ => ?_) g
    have eq : z*z = 1 := by rw [← (prop i).2.2]; unfold signY; split <;> norm_num
    simp only [K,(prop i).2.2,(prop j).2.2,eq,e i j,abs_mul]
    change Q.w i*Q.w j*|x i-x j| * 2 ≤ _
    rw [mul_comm _ (2:ℝ),show (1:ℝ)+1 = 2 by norm_num]
    have hi := hw i
    have hj := hw j
    have h' := Q.wp j
    have h'' := Q.wp i
    gcongr
  have g := Q.cubic_lower
  rw [Fintype.card_coe] at g
  exact g.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left qa (by positivity))
    (by gcongr)) le_rfl)
end Polygon
end Plane
