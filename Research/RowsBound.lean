import Research.Weight
open Finset Filter Topology
noncomputable section
namespace Plane.Sieve
open Lattice
def sieve (b : ℕ) := primes.toFinset.filter (fun p => p ∣ b)

lemma sieve_info (b : ℕ) : allPrime (sieve b) ∧ #(sieve b) ≤ 15 ∧ rho (sieve b) = v b := by
  have h : ∀ (s : List ℕ), Valid s →
      (s.map (fun p => if p ∣ b then 1-1/(p:ℝ) else 1)).prod = frac s b := by
    intro s hs
    induction s with
    | nil => simp [frac,wt]
    | cons p s ih =>
      obtain ⟨a,_,c⟩ := sublist hs
      rw [List.map_cons,List.prod_cons,ih c,factor a]
  refine ⟨fun p hp => ready.2 p (List.mem_toFinset.mp (mem_filter.mp hp).1),
    le_trans (card_filter_le _ _) (by rw [List.toFinset_card_of_nodup ready.1]; decide),?_⟩
  rw [rho,sieve,prod_filter,List.prod_toFinset _ ready.1]
  exact h primes ready

variable {ι : Type}
lemma row_bound (s : Finset ι) {b : ℕ} (hb : 0 < b) (x : ι → ℝ)
    (hin : Set.InjOn x ↑s) (h : ∀ i ∈ s, ∃ a : ℤ, b.Coprime a.natAbs ∧
      (a:ℝ) = b*x i)
    {p q : ℝ} (e : p ≤ q) (f : ∀ i ∈ s, p ≤ x i ∧ x i ≤ q) :
    (#s:ℝ) ≤ v b * b * (q-p) + 65536 := by
  classical
  obtain ⟨T,hT⟩ := exists_nat_gt (-p)
  obtain ⟨ha,hc,hr⟩ := sieve_info b
  have hv := vnn b
  have hbp : 0 < (b:ℝ) := by positivity
  by_cases hn : s.Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero]
    exact add_nonneg (mul_nonneg (mul_nonneg hv hbp.le) (sub_nonneg.mpr e)) (by norm_num)
  have ex (i) : ∃ a : ℕ, i ∈ s → ok (sieve b) a ∧ (a:ℝ) = b*(x i+T) := by
    by_cases hi : i ∈ s
    case neg => exact ⟨0,fun g => (hi g).elim⟩
    obtain ⟨a,g,ea⟩ := h i hi
    let y : ℤ := a + b*(T:ℤ)
    have ey : (y:ℝ) = b*(x i+T) := by simp [y,ea]; ring
    have hy : 0 ≤ y := by
      have : (0:ℝ) ≤ y := by rw [ey]; exact mul_nonneg hbp.le (by linarith [(f i hi).1])
      exact_mod_cast this
    refine ⟨y.natAbs,fun _ => ⟨?_,by rw [Int.cast_natAbs,abs_of_nonneg hy]; exact ey⟩⟩
    intro l hl hd
    have h1 := (mem_filter.mp hl).2
    have h2 : (l:ℤ) ∣ a := (dvd_add_left (dvd_mul_of_dvd_left
      (Int.natCast_dvd_natCast.mpr h1) (T:ℤ))).mp (Int.natCast_dvd.mpr hd)
    have h3 := Nat.dvd_gcd h1 (Int.natCast_dvd.mp h2)
    rw [g.gcd_eq_one] at h3
    exact (ha l hl).not_dvd_one h3
  choose z hz using ex
  let K i := rank (sieve b) (z i)
  have inj : Set.InjOn K ↑s := by
    intro i hi j hj h'
    have zz : z i = z j := by
      rcases lt_trichotomy (z i) (z j) with a|a|a
      · exact ((rank_lt a (hz j hj).1).ne h').elim
      · exact a
      · exact ((rank_lt a (hz i hi).1).ne h'.symm).elim
    exact hin hi hj (add_right_cancel (mul_left_cancel₀ hbp.ne'
      ((hz i hi).2.symm.trans ((congrArg Nat.cast zz).trans (hz j hj).2))))
  obtain ⟨i,hi,hmin⟩ := exists_min_image s K hn
  obtain ⟨j,hj,hmax⟩ := exists_max_image s K hn
  have bound : #s + K i ≤ K j+1 := by
    have g := card_le_card_of_injOn (t:=Icc (K i) (K j)) K
      (fun a ha => mem_Icc.mpr ⟨hmin a ha,hmax a ha⟩) inj
    rw [Nat.card_Icc] at g
    have := hmin j hj
    omega
  have bound' : (#s:ℝ) + K i ≤ K j+1 := by exact_mod_cast bound
  have err (a) (ha' : a ∈ s) : |(K a:ℝ)-v b*(b*(x a+T))| ≤ 32767 := by
    rw [← hr,← (hz a ha').2]
    exact (discrepancy ha _).trans
      (by have h : (2:ℝ)^#(sieve b) ≤ 2^15 := by gcongr; norm_num
          norm_num at h; linarith)
  linarith only [bound',(abs_le.mp (err i hi)).1,(abs_le.mp (err j hj)).2,
    mul_le_mul_of_nonneg_left (sub_le_sub (f j hj).2 (f i hi).1) (mul_nonneg hv hbp.le)]
end Plane.Sieve
