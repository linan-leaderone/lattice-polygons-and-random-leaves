import Research.Layers
open Finset Filter Topology Real
noncomputable section
namespace Plane.Cloud
variable {ι : Type} [Fintype ι] (P : Cloud ι) {T y Y : ℝ}
open Sieve
open Classical

lemma tower (ha : 0 < P.area) (ht : 0 < T) (s : Finset ℕ) (hs : ∀ b ∈ s, 0 < b)
    (hr : P.relevant T s) (i : ι) :
    let y := P.height T i
    ∃ (b : P.Band T y) (d : ℝ), P.Tube T y b d ∧
      P.cost T y ≤ 41/400*(d*T^2-b.width*y) +
        b.width*(41/200*y-rate s y) + slack s y := by
  let U (i : ι) := univ.filter (fun j => P.height T i < P.height T j)
  suffices aux : ∀ n : ℕ, ∀ i, #(U i) ≤ n →
      let y := P.height T i
      ∃ (b : P.Band T y) (d : ℝ), P.Tube T y b d ∧
        P.cost T y ≤ 41/400*(d*T^2-b.width*y) +
          b.width*(41/200*y-rate s y) + slack s y by exact aux _ i le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro i hn
    let y := P.height T i
    have hy : 0 < y := P.ht_pos ha ht i
    obtain ⟨b⟩ := P.get_band ha hy ⟨i,rfl⟩
    have r0 := rate_le s hs hy
    by_cases h : (U i).Nonempty
    · obtain ⟨j,hj,hmin⟩ := exists_min_image _ (P.height T) h
      let Y := P.height T j
      have e : y < Y := (mem_filter.mp hj).2
      have hY : 0 < Y := hy.trans e
      have sub : U j ⊂ U i := by
        refine ⟨fun a h => mem_filter.mpr ⟨mem_univ _,e.trans (mem_filter.mp h).2⟩,
          fun z => lt_irrefl _ (mem_filter.mp (z hj)).2⟩
      obtain ⟨c,d,hc,g⟩ := ih _ ((card_lt_card sub).trans_le hn) j le_rfl
      obtain ⟨z,hz,ez⟩ := P.tube_step ha ht hy e.le b c hc
      refine ⟨b,z,hz,?_⟩
      have e1 := P.cost_step ha hY e.le c s hs hr (fun a => or_iff_not_imp_left.mpr
        fun h => hmin a (mem_filter.mpr ⟨mem_univ _,lt_of_not_ge h⟩))
      have e2 := (P.nest ha b c hy e.le).2.2
      change P.cost T y ≤ 41/400*(z*T^2-b.width*y) + b.width*(41/200*y-rate s y) + slack s y
      change P.cost T Y ≤ 41/400*(d*T^2-c.width*Y) + c.width*(41/200*Y-rate s Y) + slack s Y at g
      linarith only [g,e1,ez,mul_nonneg (sub_nonneg.mpr e2) (sub_nonneg.mpr r0),
        mul_nonneg (sub_nonneg.mpr e2) (sub_nonneg.mpr e.le)]
    · obtain ⟨d,hd,ed⟩ := P.tube_init ha ht hy b
      refine ⟨b,d,hd,?_⟩
      have hz : P.cost T y = 0 := by
        apply sum_eq_zero
        intro j _
        have hj : P.height T j ≤ y := le_of_not_gt fun hh => h ⟨j,mem_filter.mpr ⟨mem_univ _,hh⟩⟩
        exact max_eq_left (sub_nonpos.mpr (cutoff_mono _ hj))
      have sb : 0 ≤ slack s y := sum_nonneg fun a _ => mul_nonneg (by norm_num) (cut_nn _ _)
      have w : 0 ≤ b.width := mul_nonneg hy.le (sub_nonneg.mpr b.ord)
      change P.cost T y ≤ 41/400*(d*T^2-b.width*y) + b.width*(41/200*y-rate s y) + slack s y
      linarith only [hz,sb,ed,mul_nonneg w (sub_nonneg.mpr r0)]

lemma polar_count (ha : 0 < P.area) (ht : 0 < T) (s : Finset ℕ) (hs : ∀ b ∈ s, 0 < b)
    (hr : P.relevant T s) :
    2*P.area*(P.cost T 0 - 65536*#s) ≤ 41/400*(π^2*T^2) := by
  have ne : (univ : Finset ι).Nonempty := by
    by_contra h
    simp [area,not_nonempty_iff_eq_empty.mp h] at ha
  obtain ⟨i,_,hmin⟩ := exists_min_image _ (P.height T) ne
  let y := P.height T i
  have hy : 0 < y := P.ht_pos ha ht i
  obtain ⟨b,d,hg,g⟩ := P.tower ha ht s hs hr i
  have e := P.cost_step ha hy hy.le b s hs hr
    (fun j => Or.inr (hmin j (mem_univ _)))
  have h0 : slack s 0 = 65536*#s := by
    simp [slack,cut,not_lt_of_ge (Nat.cast_nonneg (α:=ℝ) _),mul_comm]
  rw [h0,rate_zero] at e
  have h : P.cost T 0 - 65536*#s ≤ 41/400*(d*T^2+b.width*y) := by
    unfold y at *
    linarith only [e,g]
  linarith only [P.tube_end ha ht hy b hg,mul_le_mul_of_nonneg_left h ha.le]

#print axioms polar_count
end Plane.Cloud
