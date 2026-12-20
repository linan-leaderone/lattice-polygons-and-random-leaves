import Research.WeightsP
open Finset Filter Topology
noncomputable section
namespace Spider

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- For a spider, x i is the number of vertices off the hub remaining along arm i.
With ≥ 2 live arms, the full set of leaves is indexed by live x. -/
def live (x : ι → ℕ) := univ.filter fun i => 0 < x i
def trim (x : ι → ℕ) (i : ι) : ι → ℕ := fun j => if j = i then x i-1 else x j
def mass (x : ι → ℕ) := ∑ j, x j

omit [DecidableEq ι] in
@[simp] lemma live_iff {x : ι → ℕ} {i : ι} : i ∈ live x ↔ 0 < x i := by simp [live]
lemma trim_mass (x : ι → ℕ) {i : ι} (hi : i ∈ live x) : mass (trim x i) + 1 = mass x := by
  unfold mass
  rw [← sum_erase_add _ _ (mem_univ i),← sum_erase_add univ x (mem_univ i)]
  have eq : ∑ j ∈ univ.erase i, trim x i j = ∑ j ∈ univ.erase i, x j :=
    sum_congr rfl fun j hj => if_neg (mem_erase.mp hj).1
  rw [eq,add_assoc]
  simp [trim,Nat.sub_add_cancel (live_iff.mp hi)]

omit [DecidableEq ι] in
lemma count_le_mass (x : ι → ℕ) : #(live x) ≤ mass x := by
  calc
    _ = ∑ _i ∈ live x, 1 := by simp
    _ ≤ ∑ i ∈ live x, x i := sum_le_sum fun i hi => live_iff.mp hi
    _ ≤ _ := sum_le_univ_sum_of_nonneg (fun i => Nat.zero_le _)

/-- Average the terminal payoff over exactly uniform one-leaf deletions.
The fuel is taken at least mass x, so it cannot truncate any trial. -/
def run (f : (ι → ℕ) → ℝ) : ℕ → (ι → ℕ) → ℝ
  | 0, x => f x
  | k+1, x => if #(live x) ≤ 1 then f x else
      (∑ i ∈ live x, run f k (trim x i)) / (#(live x) : ℝ)

lemma run_stop (f : (ι → ℕ) → ℝ) (k : ℕ) (x : ι → ℕ) (h : #(live x) ≤ 1) :
    run f k x = f x := by cases k <;> simp [run,h]

lemma run_nonneg {f : (ι → ℕ) → ℝ} (hf : ∀ x, 0 ≤ f x) (k : ℕ) (x : ι → ℕ) :
    0 ≤ run f k x := by
  induction k generalizing x with
  | zero => exact hf x
  | succ k ih =>
    rw [run]
    split
    · exact hf _
    · exact div_nonneg (sum_nonneg fun j _ => ih _) (by positivity)

lemma run_sum {α : Type} (s : Finset α) (f : α → (ι → ℕ) → ℝ) (k : ℕ) (x : ι → ℕ) :
    run (fun y => ∑ a ∈ s, f a y) k x = ∑ a ∈ s, run (f a) k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    by_cases h : #(live x) ≤ 1
    · simp only [run_stop _ _ x h]
    · simp only [run,if_neg h,ih,div_eq_mul_inv,← sum_mul]
      rw [sum_comm]

lemma run_scale (f : (ι → ℕ) → ℝ) (c : ℝ) (k : ℕ) (x : ι → ℕ) :
    run (fun y => f y * c) k x = run f k x * c := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [run,run]
    split
    · rfl
    · simp only [ih,← sum_mul]; ring

lemma run_unit {L : ℕ} {f : (ι → ℕ) → ℝ}
    (hf : ∀ x, 0 < mass x → (∀ i, x i ≤ L) → #(live x) ≤ 1 → f x = 1)
    (k : ℕ) (x : ι → ℕ) (hx : 0 < mass x) (hL : ∀ i, x i ≤ L) (hk : mass x ≤ k) :
    run f k x = 1 := by
  induction k generalizing x with
  | zero => omega
  | succ k ih =>
    rw [run]
    split
    · exact hf x hx hL (by assumption)
    next h =>
      have eq : ∑ i ∈ live x, run f k (trim x i) = ∑ _i ∈ live x, (1:ℝ) := by
        refine sum_congr rfl fun i hi => ?_
        have := count_le_mass x
        have := trim_mass x hi
        exact ih _ (by omega) (by intro j;unfold trim;split <;> grind) (by omega)
      rw [eq,sum_const,nsmul_eq_mul,mul_one,div_self (by exact_mod_cast (by omega : #(live x) ≠ 0))]

def mark (i : ι) (r : ℕ) (x : ι → ℕ) := if x i = r then (1:ℝ) else 0
def Z (i : ι) (r k : ℕ) (x : ι → ℕ) := run (mark i r) k x

lemma z_nn (i : ι) (r k : ℕ) (x : ι → ℕ) : 0 ≤ Z i r k x :=
  run_nonneg (by intro y;unfold mark;split <;> norm_num) k x

lemma normalize {L : ℕ} (k : ℕ) (x : ι → ℕ) (hx : 0 < mass x)
    (hL : ∀ i, x i ≤ L) (hk : mass x ≤ k) :
    ∑ i, ∑ r ∈ Icc 1 L, Z i r k x = 1 := by
  have hu : run (fun y => ∑ i, ∑ r ∈ Icc 1 L, mark i r y) k x = 1 := by
    apply run_unit (L := L) _ k x hx hL hk
    intro y hy hb hc
    have he : (live y).Nonempty := by
      by_contra! hh
      have hz : mass y = 0 := by
        apply sum_eq_zero
        intro j _
        by_contra h
        exact hh ⟨j,live_iff.mpr (Nat.pos_of_ne_zero h)⟩
      omega
    obtain ⟨j,hj⟩ := he
    rw [sum_eq_single j]
    · simp [mark,mem_Icc,hb j,show 1 ≤ y j from live_iff.mp hj]
    · intro i _ hij
      have hyi : y i = 0 := Nat.eq_zero_of_not_pos fun hi =>
        hij (card_le_one.mp hc i (live_iff.mpr hi) j hj)
      exact sum_eq_zero fun r hr => if_neg (by have := mem_Icc.mp hr;omega)
    · simp
  rw [run_sum (f := fun i y => ∑ r ∈ Icc 1 L, mark i r y)] at hu
  simpa only [run_sum _ (mark _),Z] using hu
end Spider
