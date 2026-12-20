import Research.PolygonGap
import Mathlib.NumberTheory.ArithmeticFunction
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-! 第二题 · 构造所用的辅助定理。需先编译 PolygonGap。 -/
noncomputable section

/-! ## 1　互素整数的编号、分配与误差 -/
section
open Finset
namespace Lattice
open scoped Classical
def ok (s : Finset ℕ) (z : ℕ) : Prop := ∀ p ∈ s, ¬p ∣ z
def allPrime (s : Finset ℕ) := ∀ p ∈ s, Nat.Prime p
def row (s : Finset ℕ) (x : ℕ) := (Icc 1 x).filter (ok s)
def rank (s : Finset ℕ) (x : ℕ) := #(row s x)
def rho (s : Finset ℕ) := ∏ p ∈ s, (1-1/(p:ℝ))

lemma ok_iff {b : ℕ} (hb : 0 < b) (z : ℕ) :
    ok b.primeFactors z ↔ b.Coprime z := by
  rw [← not_iff_not, Nat.Prime.not_coprime_iff_dvd]
  unfold ok
  push_neg
  simp [Nat.mem_primeFactors, hb.ne', and_assoc]

lemma rec_count {s : Finset ℕ} {p : ℕ} (hs : allPrime s) (hp : p.Prime) (h : p ∉ s)
    (x : ℕ) : rank (insert p s) x + rank s (x/p) = rank s x := by
  have e : row (insert p s) x = (row s x).filter (fun z => ¬p ∣ z) := by
    ext z
    simp [row,ok,and_comm,and_assoc,and_left_comm]
  have hmul (z : ℕ) : ok s (z*p) ↔ ok s z := by
    constructor
    · exact fun hz q hq hd => hz q hq (dvd_mul_of_dvd_left hd _)
    · intro hz q hq hd
      rcases (hs q hq).dvd_mul.mp hd with d|d
      · exact hz q hq d
      · exact h (((Nat.prime_dvd_prime_iff_eq (hs q hq) hp).mp d) ▸ hq)
  have c : #(row s (x/p)) = #{z ∈ row s x | p ∣ z} := by
    refine card_bij (fun z _ => z*p) ?_ ?_ ?_
    · intro z hz
      obtain ⟨hz,hz'⟩ := mem_filter.mp hz
      obtain ⟨hl,hr⟩ := mem_Icc.mp hz
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hl hp.pos,
        (Nat.le_div_iff_mul_le hp.pos).mp hr⟩,(hmul z).mpr hz'⟩,dvd_mul_left _ _⟩
    · exact fun i _ j _ he => Nat.eq_of_mul_eq_mul_right hp.pos he
    · intro y hy
      obtain ⟨hy,⟨z,rfl⟩⟩ := mem_filter.mp hy
      rw [mul_comm] at hy
      obtain ⟨hz,hz'⟩ := mem_filter.mp hy
      obtain ⟨hl,hr⟩ := mem_Icc.mp hz
      refine ⟨z,mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,(Nat.le_div_iff_mul_le hp.pos).mpr hr⟩,
        (hmul z).mp hz'⟩,mul_comm _ _⟩
      exact Nat.pos_of_ne_zero (by intro e; simp [e] at hl)
  unfold rank
  rw [e,c,add_comm,filter_card_add_filter_neg_card_eq_card]

lemma density_bounds {s : Finset ℕ} (hs : allPrime s) :
    0 < rho s ∧ rho s ≤ 1 ∧ 1 ≤ rho s * 2^#s := by
  induction s using Finset.induction_on with
  | empty => simp [rho]
  | @insert p s h ih =>
    have hp := hs p (mem_insert_self _ _)
    obtain ⟨a,b,c⟩ := ih (fun q hq => hs q (mem_insert_of_mem hq))
    have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hd : 1 / (p:ℝ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) h2
    have h0 : 0 ≤ 1 / (p:ℝ) := by positivity
    have e : rho (insert p s) = (1-1/(p:ℝ))*rho s := prod_insert h
    rw [e,card_insert_of_notMem h,pow_succ]
    refine ⟨mul_pos (by linarith) a,mul_le_one₀ (by linarith) a.le b,?_⟩
    linarith [mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ rho s * 2^#s)]

lemma discrepancy {s : Finset ℕ} (hs : allPrime s) (x : ℕ) :
    |(rank s x:ℝ) - rho s*x| ≤ 2^#s - 1 := by
  induction s using Finset.induction_on generalizing x with
  | empty =>
    have e : row ∅ x = Icc 1 x := by ext; simp [row,ok]
    simp [rank,e,rho]
  | @insert p s h ih =>
    have hp := hs p (mem_insert_self _ _)
    have hs' : allPrime s := fun q hq => hs q (mem_insert_of_mem hq)
    have recEq : (rank (insert p s) x:ℝ) + rank s (x/p) = rank s x := by
      exact_mod_cast rec_count hs' hp h x
    have dn : 0 < (p:ℝ) := by exact_mod_cast hp.pos
    have hdiv : (↑(x/p : ℕ) : ℝ) ≤ x/(p:ℝ) :=
      (le_div_iff₀ dn).mpr (by exact_mod_cast Nat.div_mul_le_self x p)
    have hdiv' : x/(p:ℝ) ≤ (↑(x/p : ℕ) : ℝ) + 1 := by
      apply (div_le_iff₀ dn).mpr
      have := Nat.div_add_mod x p
      have := Nat.mod_lt x hp.pos
      exact_mod_cast (by rw [add_mul,one_mul,mul_comm]; omega : x ≤ (x/p+1)*p)
    obtain ⟨a,b,_⟩ := density_bounds hs'
    have e : rho (insert p s) = (1-1/(p:ℝ))*rho s := prod_insert h
    rw [e,card_insert_of_notMem h,pow_succ]
    have eq : (1-1/(p:ℝ))*rho s*x = rho s*x - rho s*(x/(p:ℝ)) := by ring
    rw [eq,abs_le]
    have h1 := abs_le.mp (ih hs' x)
    have h2 := abs_le.mp (ih hs' (x/p))
    constructor <;> linarith [mul_le_mul_of_nonneg_left hdiv a.le,
      mul_le_mul_of_nonneg_left hdiv' a.le]

lemma rank_zero (s : Finset ℕ) : rank s 0 = 0 := by simp [rank,row]
lemma rank_step (s : Finset ℕ) (x : ℕ) :
    rank s (x+1) = rank s x + if ok s (x+1) then 1 else 0 := by
  have he : Icc 1 (x+1) = insert (x+1) (Icc 1 x) := by
    ext j
    simp only [mem_Icc,mem_insert]
    omega
  simp only [rank,row,he,filter_insert]
  split
  · rw [card_insert_of_notMem (by simp)]
  · simp

lemma rank_lt {s : Finset ℕ} {a b : ℕ} (ha : a < b) (hb : ok s b) :
    rank s a < rank s b := by
  apply card_lt_card
  refine ⟨?_,?_⟩
  · intro i hi
    obtain ⟨h,e⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp h).1,(mem_Icc.mp h).2.trans ha.le⟩,e⟩
  · intro h
    have e : b ∈ row s b := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,le_rfl⟩,hb⟩
    exact ha.not_ge (mem_Icc.mp (mem_filter.mp (h e)).1).2

lemma rank_hit {s : Finset ℕ} (hs : allPrime s) {k : ℕ} (hk : 0 < k) :
    ∃ z : ℕ, 0 < z ∧ ok s z ∧ rank s z = k := by
  have hp := (density_bounds hs).1
  obtain ⟨x,hx⟩ := exists_nat_gt (((k:ℝ) + 2^#s) / rho s)
  have h' := (div_lt_iff₀' hp).mp hx
  have he : ∃ x, k ≤ rank s x := by
    refine ⟨x,?_⟩
    exact_mod_cast (by linarith [(abs_le.mp (discrepancy hs x)).1] : (k:ℝ) ≤ rank s x)
  have h1 := Nat.find_spec he
  generalize hg : Nat.find he = z at h1
  cases z with
  | zero => rw [rank_zero] at h1; omega
  | succ z =>
    have h2 := Nat.find_min he (m := z) (by omega)
    rw [rank_step] at h1
    refine ⟨z+1,by omega,?_,?_⟩
    · split at h1 <;> first | assumption | omega
    · rw [rank_step]; split_ifs at h1 ⊢ <;> omega

def assign (s : Finset ℕ) (l a r : ℕ) := l * rank s a + r

lemma assign_lt {s : Finset ℕ} {l a b r t : ℕ} (hr : r < l)
    (hab : a < b) (hb : ok s b) : assign s l a r < assign s l b t := by
  have e := Nat.mul_le_mul_left l (rank_lt hab hb : rank s a + 1 ≤ rank s b)
  rw [Nat.mul_succ] at e
  unfold assign
  omega

theorem blocks_disjoint {s : Finset ℕ} {l a b r t : ℕ} (hr : r < l) (ht : t < l)
    (ha : ok s a) (hb : ok s b) (h : assign s l a r = assign s l b t) : a = b ∧ r = t := by
  rcases lt_trichotomy a b with he|he|he
  · exact False.elim ((assign_lt hr he hb).ne h)
  · subst b; exact ⟨rfl,Nat.add_left_cancel h⟩
  · exact False.elim ((assign_lt ht he ha).ne h.symm)

theorem chosen {b a l r : ℕ} (hb : 0 < b) (ha : 0 < a) (hcop : b.Coprime a)
    (hr : r < l) :
    ∃ z : ℕ, 0 < z ∧ b.Coprime z ∧ rank b.primeFactors z = assign b.primeFactors l a r ∧
      |(z:ℝ)-l*a| ≤ 2*l*4^#b.primeFactors := by
  let s := b.primeFactors
  have hs : allPrime s := fun _ h => (Nat.mem_primeFactors.mp h).1
  have hk := rank_lt ha ((ok_iff hb a).mpr hcop)
  rw [rank_zero] at hk
  have hl : 0 < l := by omega
  obtain ⟨z,hz,hz',he⟩ := rank_hit hs
    (show 0 < assign s l a r by unfold assign s; positivity)
  refine ⟨z,hz,(ok_iff hb z).mp hz',he,?_⟩
  have hcast : (rank s z:ℝ) = l*(rank s a:ℝ)+r := by rw [he,assign]; push_cast; rfl
  have hl' : (1:ℝ) ≤ l := by exact_mod_cast hl
  have hr' : (r:ℝ) ≤ l := by exact_mod_cast hr.le
  have hh : rho s * |(z:ℝ)-l*a| ≤ 2*l*2^#s := by
    have hd := abs_le.mp (discrepancy hs z)
    have hd' := abs_le.mp (discrepancy hs a)
    have h1 := mul_le_mul_of_nonneg_left hd'.1 (Nat.cast_nonneg (α:=ℝ) l)
    have h2 := mul_le_mul_of_nonneg_left hd'.2 (Nat.cast_nonneg (α:=ℝ) l)
    have h3 := mul_le_mul_of_nonneg_right hl' (show (0:ℝ) ≤ 2^#s by positivity)
    rw [← abs_of_pos (density_bounds hs).1, ← abs_mul,abs_le]
    constructor <;> linarith
  have hh' := mul_le_mul_of_nonneg_right hh (show (0:ℝ) ≤ 2^#s by positivity)
  have h1 := mul_le_mul_of_nonneg_left (density_bounds hs).2.2
    (abs_nonneg ((z:ℝ)-l*a))
  have h2 : (4:ℝ)^#s = 2^#s * 2^#s := by rw [← mul_pow]; norm_num
  change _ ≤ (2:ℝ)*l*4^#s
  rw [h2]
  linarith

theorem omega_power {b : ℕ} (hb : 0 < b) (k : ℕ) :
    (4^#b.primeFactors)^k ≤ (4^k)^(4^k) * b := by
  let s := b.primeFactors
  let K := 4^k
  let t := s.filter fun p => p < K
  let u := s.filter fun p => ¬p < K
  have h : #s = #t+#u := (filter_card_add_filter_neg_card_eq_card (s:=s) (fun p => p<K)).symm
  have ht : #t ≤ K := (card_le_card (show t ⊆ range K from fun _ hp =>
    mem_range.mpr (mem_filter.mp hp).2)).trans (card_range K).le
  have hu : K^#u ≤ b := by
    calc
      _ = ∏ _i ∈ u, K := (prod_const _).symm
      _ ≤ ∏ p ∈ u, p := prod_le_prod' (fun p hp => le_of_not_gt (mem_filter.mp hp).2)
      _ ≤ _ := Nat.le_of_dvd hb ((prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)).trans
        (Nat.prod_primeFactors_dvd b))
  rw [← pow_mul,mul_comm,pow_mul]
  change K^#s ≤ K^K*b
  rw [h,pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by unfold K; positivity) ht) hu

#print axioms chosen
#print axioms blocks_disjoint
#print axioms omega_power
end Lattice
end

/-! ## 2　避开指定方向，精确补上三条格点边 -/
section
open Finset
namespace Plane
open scoped Classical

def bad (s : Finset V) (h : ℝ) := s.image (fun u => u.1*h/u.2)
def misses (s : Finset V) (v : V) := ∀ u ∈ s, det u v ≠ 0

lemma avoid (s : Finset ℝ) (x : ℝ) :
    ∃ n : ℕ, n ≤ #s ∧ x+n ∉ s := by
  by_contra! e
  let f (i : ℕ) := x+i
  have h : (range (#s+1)).image f ⊆ s := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact e i (Nat.le_of_lt_succ (mem_range.mp hi))
  have hi : Function.Injective f := by
    intro i j h
    exact_mod_cast add_left_cancel h
  have hc := card_le_card h
  rw [card_image_of_injective _ hi,card_range] at hc
  omega

lemma avoid_det {s : Finset V} (hs : ∀ u ∈ s, u ≠ 0) {x h : ℝ} (hh : h ≠ 0)
    (hx : x ∉ bad s h) : misses s (x,h) := by
  intro u hu he
  change u.1*h - u.2*x = 0 at he
  by_cases e : u.2 = 0
  · rw [e,zero_mul,sub_zero] at he
    exact hs u hu (Prod.ext ((mul_eq_zero.mp he).resolve_right hh) e)
  · exact hx (mem_image.mpr ⟨u,hu,(div_eq_iff e).mpr (by linarith)⟩)

lemma row_avoid {s : Finset V} (hs : ∀ u ∈ s, u ≠ 0) (x h : ℤ) (hh : h ≠ 0) :
    ∃ n : ℕ, n ≤ #s ∧ misses s ((x:ℝ)+n,(h:ℝ)) := by
  obtain ⟨n,hn,he⟩ := avoid (bad s h) (x:ℝ)
  exact ⟨n,hn.trans card_image_le,avoid_det hs (by exact_mod_cast hh) he⟩

lemma first_edge {s : Finset V} (hs : ∀ u ∈ s, u ≠ 0) (z : V) :
    ∃ n : ℕ, n ≤ #s+1 ∧ misses s ((n:ℝ),1) ∧ z - ((n:ℝ),1) ≠ 0 := by
  obtain ⟨n,hb,h⟩ := avoid (insert z.1 (bad s 1)) 0
  rw [zero_add,mem_insert,not_or] at h
  refine ⟨n,hb.trans ((card_insert_le _ _).trans
    (Nat.add_le_add_right card_image_le 1)),avoid_det hs one_ne_zero h.2,?_⟩
  intro he
  exact h.1 (congrArg Prod.fst (sub_eq_zero.mp he).symm)

lemma last_two {s : Finset V} (hs : ∀ u ∈ s, u ≠ 0) {z : V} (hz : z ≠ 0) :
    ∃ q j : ℕ, q ≤ 2*#s+1 ∧ (j = 1 ∨ j = 2) ∧
      misses s ((q:ℝ),(j:ℝ)) ∧ misses s (z-((q:ℝ),(j:ℝ))) ∧
      det ((q:ℝ),(j:ℝ)) (z-((q:ℝ),(j:ℝ))) ≠ 0 := by
  obtain ⟨j,hj,hj0,hy⟩ : ∃ j : ℕ, (j = 1 ∨ j = 2) ∧ (j:ℝ) ≠ 0 ∧ z.2 - j ≠ 0 := by
    by_cases h : z.2 = 1
    · exact ⟨2,Or.inr rfl,by norm_num,by norm_num [h]⟩
    · exact ⟨1,Or.inl rfl,by norm_num,by simpa using sub_ne_zero.mpr h⟩
  let A := bad (insert z s) j
  let B := (bad s (z.2-j)).image (fun x => z.1-x)
  have ha : #A ≤ #s+1 := card_image_le.trans (card_insert_le _ _)
  have hb : #B ≤ #s := card_image_le.trans card_image_le
  obtain ⟨q,hq,h⟩ := avoid (A ∪ B) 0
  rw [zero_add,mem_union,not_or] at h
  have hm : misses (insert z s) ((q:ℝ),(j:ℝ)) := by
    refine avoid_det ?_ hj0 h.1
    intro w hw
    rcases mem_insert.mp hw with rfl|e
    · exact hz
    · exact hs _ e
  refine ⟨q,j,by have := card_union_le A B; omega,hj,
    fun w hw => hm _ (mem_insert_of_mem hw),?_,?_⟩
  · apply avoid_det (x := z.1 - q) hs hy
    intro e
    exact h.2 (mem_image.mpr ⟨z.1-q,e,by ring⟩)
  · have he := hm z (mem_insert_self _ _)
    simp only [det,Prod.fst_sub,Prod.snd_sub] at he ⊢
    intro e
    apply he
    linarith

theorem three_edges {s : Finset V} (hs : ∀ u ∈ s, u ≠ 0) {z : V} (hg : Grid z) :
    ∃ a b c : V, Grid a ∧ Grid b ∧ Grid c ∧ a+b+c=z ∧
      misses s a ∧ misses s b ∧ misses s c ∧ det a b ≠ 0 ∧ det a c ≠ 0 ∧ det b c ≠ 0 ∧
      |a.1| ≤ (#s:ℝ)+1 ∧ a.2 = 1 ∧ |b.1| ≤ 2*(#s:ℝ)+3 ∧ (b.2 = 1 ∨ b.2 = 2) := by
  obtain ⟨n,hn,hna,hz⟩ := first_edge hs z
  let a : V := ((n:ℝ),1)
  have h0 : a ≠ 0 := by simp [a,Prod.mk_eq_zero]
  have hg1 : Grid a := ⟨n,1,by simp [a]⟩
  have h' : ∀ u ∈ insert a s, u ≠ 0 := by
    intro w hw
    rcases mem_insert.mp hw with rfl|e
    · exact h0
    · exact hs w e
  obtain ⟨q,j,hq,hj,hb,hc,hbc⟩ := last_two h' hz
  let b : V := ((q:ℝ),(j:ℝ))
  have hg2 : Grid b := ⟨q,j,by simp [b]⟩
  refine ⟨a,b,z-a-b,hg1,hg2,?_,?_,hna,fun u hu => hb _ (mem_insert_of_mem hu),
    fun u hu => hc _ (mem_insert_of_mem hu),hb a (mem_insert_self _ _),
    hc a (mem_insert_self _ _),hbc,?_,rfl,?_,?_⟩
  · rw [sub_eq_add_neg,sub_eq_add_neg]
    exact (hg.add hg1.neg).add hg2.neg
  · abel
  · change |(n:ℝ)| ≤ _
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast hn
  · change |(q:ℝ)| ≤ _
    rw [abs_of_nonneg (by positivity)]
    have := card_insert_le a s
    exact_mod_cast (by omega : q ≤ 2*#s+3)
  · rcases hj with rfl|rfl <;> norm_num [b]
#print axioms three_edges
end Plane
end

/-! ## 3　闭合折线的平面等周不等式 -/
section
open Finset Real
namespace Plane.Iso

def F (z : ℝ) := (arcsin z + z * √(1-z^2))/2

lemma dF {z : ℝ} (hz : -1 < z) (hz' : z < 1) :
    HasDerivAt F (√(1-z^2)) z := by
  have hp : 0 < 1-z^2 := by nlinarith
  have g := (Real.hasDerivAt_arcsin hz.ne' hz'.ne).add
    ((hasDerivAt_id' z).mul
      (((hasDerivAt_id' z).pow 2).const_sub 1 |>.sqrt hp.ne'))
  convert g.div_const 2 using 1
  simp
  have he := Real.sqrt_pos.mpr hp
  field_simp
  nlinarith [sq_sqrt hp.le]

def dist (d h : ℝ) := √(d^2+h^2)

lemma disk {s z : ℝ} (hs : s^2 = 1) (hz : z ∈ Set.Icc (-1:ℝ) 1) (d h : ℝ) :
    h*s*√(1-z^2)-d*z ≤ dist d h := by
  have h0 : 0 ≤ 1-z^2 := by nlinarith [hz.1,hz.2]
  apply le_sqrt_of_sq_le
  have hc : (h*s*√(1-z^2)-d*z)^2 + (h*s*z+d*√(1-z^2))^2 =
      (d^2+h^2*s^2)*((√(1-z^2))^2+z^2) := by ring
  rw [hs,sq_sqrt h0] at hc
  linarith [sq_nonneg (h*s*z+d*√(1-z^2))]

lemma segment_up {a b s : ℝ} (hs : s^2 = 1) (ha : -1 ≤ a) (hb : b ≤ 1)
    (hab : a < b) (d : ℝ) :
    s*(F b-F a)-d*(a+b)/2 ≤ dist d (b-a) := by
  let f (z : ℝ) := (b-a)*s*F z - d*z^2/2
  let g (z : ℝ) := (b-a)*s*√(1-z^2)-d*z
  have hd (z : ℝ) (h : z ∈ Set.Ioo a b) : HasDerivAt f (g z) z := by
    have e := ((dF (ha.trans_lt h.1) (h.2.trans_le hb)).const_mul ((b-a)*s)).sub
      ((((hasDerivAt_id' z).pow 2).const_mul d).div_const 2)
    convert e using 1
    simp [g]
    ring
  have hc : Continuous f := by unfold f F; fun_prop
  obtain ⟨z,hz,h⟩ := exists_hasDerivAt_eq_slope f g hab hc.continuousOn hd
  have h1 : g z ≤ dist d (b-a) := disk hs ⟨ha.trans hz.1.le,hz.2.le.trans hb⟩ d _
  rw [h] at h1
  have he : (f b - f a) / (b-a) = s*(F b-F a)-d*(a+b)/2 := by
    apply (div_eq_iff (sub_ne_zero.mpr hab.ne')).mpr
    unfold f
    ring
  rwa [he] at h1

lemma segment {a b s : ℝ} (hs : s^2 = 1) (ha : a ∈ Set.Icc (-1:ℝ) 1)
    (hb : b ∈ Set.Icc (-1:ℝ) 1) (d : ℝ) :
    s*(F b-F a)-d*(a+b)/2 ≤ dist d (b-a) := by
  rcases lt_trichotomy a b with e|e|e
  · exact segment_up hs ha.1 hb.2 e d
  · subst b
    have h := disk hs ha d 0
    rw [sub_self,sub_self]
    linarith
  · have h := segment_up (s := -s) (by rw [neg_sq,hs]) hb.1 ha.2 e d
    rw [dist,← neg_sub b a,neg_sq] at h
    unfold dist
    linarith

def edgeLen (v : ℕ → V) (i : ℕ) := dist ((v (i+1)).1-(v i).1) ((v (i+1)).2-(v i).2)
def area2 (v : ℕ → V) (n : ℕ) := ∑ i ∈ range n, det (v i) (v (i+1))
def perim (v : ℕ → V) (n : ℕ) := ∑ i ∈ range n, edgeLen v i
def cost (v : ℕ → V) (i : ℕ) :=
  edgeLen v i - det (v i) (v (i+1))/2 +
    ((v (i+1)).1*(v (i+1)).2 - (v i).1*(v i).2)/2

lemma arc (v : ℕ → V) {a b : ℕ} (hab : a ≤ b)
    (h : ∀ i, a ≤ i → i ≤ b → (v i).2 ∈ Set.Icc (-1:ℝ) 1)
    {s : ℝ} (hs : s^2 = 1) :
    s * (F (v b).2 - F (v a).2) ≤ ∑ i ∈ Ico a b, cost v i := by
  rw [← sum_Ico_sub (fun i => F (v i).2) hab,mul_sum]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨ha,hb⟩ := mem_Ico.mp hi
  have he := segment hs (h i ha hb.le) (h (i+1) (by omega) hb)
    ((v (i+1)).1-(v i).1)
  unfold cost edgeLen det
  linarith

/-- Height normalized to [-1,1], starting at a lowest vertex. -/
theorem iso_unit (v : ℕ → V) {n m : ℕ} (hm : m ≤ n) (hc : v n = v 0)
    (h0 : (v 0).2 = -1) (h1 : (v m).2 = 1)
    (h : ∀ i ≤ n, (v i).2 ∈ Set.Icc (-1:ℝ) 1) :
    2*π*area2 v n ≤ (perim v n)^2 := by
  have hA := arc v (Nat.zero_le m) (fun i _ hi => h i (hi.trans hm)) (s := 1) (by norm_num)
  have hB := arc v hm (fun i _ hi => h i hi) (s := -1) (by norm_num)
  rw [h1,h0] at hA
  rw [hc,h0,h1] at hB
  have he := add_le_add hA hB
  rw [sum_Ico_consecutive _ (Nat.zero_le m) hm,← range_eq_Ico] at he
  have ep : F 1 = π/4 := by simp [F,arcsin_one]; ring
  have em : F (-1) = -(π/4) := by simp [F,arcsin_one]; ring
  rw [ep,em] at he
  have hz : ∑ i ∈ range n, cost v i = perim v n - area2 v n / 2 := by
    simp only [cost,sum_add_distrib,sum_sub_distrib,div_eq_mul_inv,← sum_mul,perim,area2]
    have htel := sum_range_sub (fun i => (v i).1*(v i).2) n
    rw [hc,sum_sub_distrib] at htel
    linarith
  rw [hz] at he
  have hh : π ≤ perim v n - area2 v n/2 := by linarith
  linarith [mul_le_mul_of_nonneg_left hh pi_pos.le, sq_nonneg (perim v n - 2*π)]
#print axioms iso_unit

/-- Arbitrary height. The starting point is taken at a lowest vertex. -/
theorem polygon_isoperimetric (v : ℕ → V) {n m : ℕ} {c R : ℝ} (hR : 0 < R)
    (hm : m ≤ n) (hc : v n = v 0)
    (h0 : (v 0).2 = c-R) (h1 : (v m).2 = c+R)
    (h : ∀ i ≤ n, (v i).2 ∈ Set.Icc (c-R) (c+R)) :
    2*π*area2 v n ≤ (perim v n)^2 := by
  let w (i : ℕ) : V := ((v i).1/R, ((v i).2-c)/R)
  have hw0 : (w 0).2 = -1 := by simp [w,h0]; field_simp
  have hw1 : (w m).2 = 1 := by simp [w,h1,hR.ne']
  have hw (i : ℕ) (hi : i ≤ n) : (w i).2 ∈ Set.Icc (-1:ℝ) 1 := by
    obtain ⟨hl,hr⟩ := h i hi
    exact ⟨(le_div_iff₀ hR).mpr (by linarith),(div_le_iff₀ hR).mpr (by linarith)⟩
  have he := iso_unit w hm (by simp [w,hc]) hw0 hw1 hw
  have ha : R^2 * area2 w n = area2 v n := by
    let q (i : ℕ) := c*(v i).1
    have hz : ∑ i ∈ range n, (q (i+1)-q i) = 0 := by
      rw [sum_range_sub]
      simp [q,hc]
    unfold area2
    rw [mul_sum,← add_zero (∑ i ∈ range n, det (v i) (v (i+1))),← hz,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [q,w,det]
    field_simp
    ring
  have hl : R * perim w n = perim v n := by
    rw [perim,perim,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    unfold edgeLen dist
    rw [← sqrt_sq hR.le, ← sqrt_mul (sq_nonneg R)]
    congr 1
    simp only [w]
    field_simp
  rw [← hl,← ha,mul_pow]
  linarith [mul_le_mul_of_nonneg_left he (sq_nonneg R)]

#print axioms polygon_isoperimetric
end Plane.Iso
end

end

