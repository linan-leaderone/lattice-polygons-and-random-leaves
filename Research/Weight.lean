import Research.Mean
open Finset Filter Topology
noncomputable section
namespace Plane.Sieve
def upper (T : ℝ) := 2/3*(611/1000)*T^3+7/2*T^2

lemma between {u w : ℝ} (hu : 0 ≤ u) (h : u ≤ w) :
    (611/1000*u+7/2)*(w^2-u^2) ≤ upper w-upper u := by
  unfold upper
  linarith only [mul_nonneg (sq_nonneg (w-u)) (show 0 ≤ 2*w+u by linarith)]

lemma full (n : ℕ) : S n*(n:ℝ)^2-U n ≤ upper n := by
  induction n with
  | zero => simp [S,U,upper,sum1]
  | succ n ih =>
    have e : S (n+1) = S n + v (n+1) := sum_range_succ _ _
    have f : U (n+1) = U n + ((n:ℝ)+1)^2*v (n+1) := by
      simp [U,sum1,sum_range_succ]
    rw [e,f,Nat.cast_succ]
    have h := between (Nat.cast_nonneg n) (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1))
    linarith only [ih,h,mul_le_mul_of_nonneg_right (avg_bound n)
      (show 0 ≤ ((n:ℝ)+1)^2-(n:ℝ)^2 by nlinarith)]

lemma scale {T : ℝ} (ht : 0 < T) (n : ℕ) (hn : (n:ℝ) ≤ T) :
    S n*T^2-U n ≤ 41/100*T^3 := by
  by_cases h : n ≤ 1500
  · exact small h ht.le
  have he := between (Nat.cast_nonneg n) hn
  have h1 : S n*T^2-U n ≤ upper T := by
    linarith only [he,full n,mul_le_mul_of_nonneg_right (avg_bound n)
      (show 0 ≤ T^2-(n:ℝ)^2 by nlinarith)]
  have h2 : 1500 ≤ T := le_trans (by exact_mod_cast (lt_of_not_ge h).le : (1500:ℝ) ≤ n) hn
  unfold upper at h1
  linarith only [h1,mul_le_mul_of_nonneg_right h2 (sq_nonneg T),sq_nonneg T]

def cut (b : ℕ) (y : ℝ) := if (b:ℝ) < y then (b:ℝ)/y else 1
lemma cut_le (b) (y) : cut b y ≤ 1 := by
  unfold cut; split
  · next h => exact (div_le_one (by linarith [Nat.cast_nonneg (α:=ℝ) b])).mpr h.le
  · exact le_rfl

lemma cut_nn (b) (y) : 0 ≤ cut b y := by
  unfold cut; split
  · next h => exact div_nonneg (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) b])
  · norm_num

lemma cutoff_mono (b : ℕ) {x y : ℝ} (h : x ≤ y) : cut b y ≤ cut b x := by
  unfold cut
  split_ifs with hy hx hx
  · gcongr; linarith [Nat.cast_nonneg (α:=ℝ) b]
  · exact (div_le_one (by linarith [Nat.cast_nonneg (α:=ℝ) b])).mpr hy.le
  · linarith
  · exact le_rfl

def rate (s : Finset ℕ) (y : ℝ) := ∑ b ∈ s, v b*(1-cut b y^2)/2
lemma rate_zero (s) : rate s 0 = 0 := by simp [rate,cut,not_lt_of_ge (Nat.cast_nonneg (α:=ℝ) _)]

lemma rate_le (s : Finset ℕ) (hs : ∀ b ∈ s, 0 < b) {y : ℝ} (hy : 0 < y) :
    rate s y ≤ 41/200*y := by
  let n := ⌊y⌋₊
  have hn : (n:ℝ) ≤ y := Nat.floor_le hy.le
  let f := fun b => v b * (1-cut b y^2)/2
  have sub : rate s y ≤ ∑ b ∈ Icc 1 n, f b := by
    have eq : rate s y = ∑ b ∈ s ∩ Icc 1 n, f b := by
      refine (sum_subset inter_subset_left (fun b hb hn' => ?_)).symm
      have g : ¬ (b:ℝ) < y := fun e => hn' (mem_inter.mpr ⟨hb,
        mem_Icc.mpr ⟨hs b hb,Nat.le_floor e.le⟩⟩)
      simp [cut,g]
    rw [eq]
    refine sum_le_sum_of_subset_of_nonneg inter_subset_right fun b _ _ => ?_
    exact div_nonneg (mul_nonneg (vnn _) (sub_nonneg.mpr
      (pow_le_one₀ (cut_nn ..) (cut_le ..)))) (by norm_num)
  apply sub.trans
  have e : (∑ b ∈ Icc 1 n, f b)*(2*y^2) = S n*y^2-U n := by
    unfold S U sum1
    rw [sum_mul,sum_mul,← sum_sub_distrib]
    symm
    refine sum_bij (fun i _ => i+1) (by simp; omega)
      (by intro a _ b _ h; exact Nat.succ.inj h) ?_ ?_
    · intro b hb
      simp at hb
      exact ⟨b-1,by simp; omega, Nat.sub_add_cancel hb.1⟩
    · intro i hi
      have g : ((i+1:ℕ):ℝ) ≤ y := le_trans (by exact_mod_cast (mem_range.mp hi : i+1 ≤ n)) hn
      have h : cut (i+1) y = ((i+1:ℕ):ℝ)/y := by
        rcases g.eq_or_lt with e|e
        · rw [cut,e,if_neg (lt_irrefl _),div_self hy.ne']
        exact if_pos e
      unfold f
      rw [h,div_pow]
      field_simp; ring
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 2*y^2)
  rw [e]
  linarith [scale hy n hn]
end Plane.Sieve
