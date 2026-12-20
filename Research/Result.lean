import Research.Lower
open Finset Filter Topology
noncomputable section
namespace Plane
variable {ι : Type} [Fintype ι]
open Classical Real

lemma Polygon.vertices_injective (P : Polygon ι) : Function.Injective P.v := by
  have e (i j) (ne : i ≠ j) (g : P.v i = P.v j) : 0 < det (P.edge i) (P.edge j) := by
    have h : 0 < P.ht i (P.v j)+P.ht i (P.v (P.next j)) := P.separate _ _ ne
    have z : P.ht i (P.v j) = 0 := by simp [ht,tri,← g,det]
    linarith [P.delta i j]
  intro i j h
  by_contra ne
  linarith [e i j ne h,e j i (Ne.symm ne) h.symm,dswap (P.edge i) (P.edge j)]

theorem Polygon.single_cycle (P : Polygon ι) (hn : 3 ≤ Fintype.card ι) (i q : ι) :
    ∃ k : ℕ, P.next^[k] i = q := by
  have hp := P.positive (by omega)
  obtain ⟨r,h⟩ := exists_sweep (P.rays hp)
  let s := univ.filter fun j => ∃ k : ℕ, P.next^[k] i = j
  have hi : i ∈ s := mem_filter.mpr ⟨mem_univ _,0,rfl⟩
  have cls (j) (hj : j ∈ s) : P.next j ∈ s := by
    obtain ⟨k,e⟩ := (mem_filter.mp hj).2
    exact mem_filter.mpr ⟨mem_univ _,k+1,by rw [Function.iterate_succ_apply',e]⟩
  by_contra ne
  have nq (j) (hj : j ∈ s) : r j ≠ r q := h.inj.ne (by
    intro e; subst j; exact ne (mem_filter.mp hj).2)
  have impossible (j) (a : Arc (r j) (r q) (r (P.next j))) : False := by
    obtain ⟨a,b⟩ := h.turn _ _ _ a (P.next_pos hp j).le
    exact P.no_between hp _ _ a b
  let t := s.filter fun j => r j < r q
  by_cases ht : t.Nonempty
  · obtain ⟨j,hj,m⟩ := exists_max_image t r ht
    obtain ⟨js,jq⟩ := mem_filter.mp hj
    have nj := cls j js
    rcases (nq _ nj).lt_or_gt with e|e
    · have a := m _ (mem_filter.mpr ⟨nj,e⟩)
      exact impossible j (.inr (.inr ⟨lt_of_le_of_ne a (h.inj.ne (P.next_ne hp j).symm),jq⟩))
    exact impossible j (.inl ⟨jq,e⟩)
  · obtain ⟨j,hj,m⟩ := exists_max_image s r ⟨i,hi⟩
    have nj := cls j hj
    have e := lt_of_le_of_ne (m _ nj) (h.inj.ne (P.next_ne hp j).symm)
    have a : r q < r (P.next j) := (nq _ nj).lt_or_gt.resolve_left fun g =>
      ht ⟨_,mem_filter.mpr ⟨nj,g⟩⟩
    exact impossible j (.inr (.inl ⟨a,e⟩))

lemma discrete {d : Bool} {n : ℕ} (hn : 3 ≤ n) {a : ℝ} (h : a ∈ values d n) :
    ∃ k : ℕ, a = (k:ℝ)/2 := by
  have p := pos_values d hn a h
  obtain ⟨ι,inst,P,_,hg,_,e⟩ := h
  have g (i) : ∃ z : ℤ, det (P.v i) (P.v (P.next i)) = z := by
    obtain ⟨b,c,f⟩ := hg i
    obtain ⟨l,r,u⟩ := hg (P.next i)
    exact ⟨b*r-c*l,by rw [f,u]; simp [det]⟩
  choose z hz using g
  have eq : a = (↑(∑ i, z i):ℝ)/2 := by simpa [Polygon.twice,hz] using e
  have g0 : (0:ℤ) ≤ ∑ i, z i := by
    exact_mod_cast (show (0:ℝ) ≤ (↑(∑ i, z i):ℝ) by linarith)
  exact ⟨(∑ i, z i).natAbs,by rw [Int.cast_natAbs,abs_of_nonneg g0]; exact eq⟩

theorem attained (d : Bool) {n : ℕ} (hn : 3 ≤ n) : minimum d n ∈ values d n := by
  have h : ∃ k : ℕ, (k:ℝ)/2 ∈ values d n := by
    obtain ⟨x,hx,_⟩ := data d hn
    obtain ⟨k,rfl⟩ := discrete hn hx
    exact ⟨k,hx⟩
  have g := Nat.find_spec h
  have e : minimum d n = (Nat.find h:ℝ)/2 := by
    apply le_antisymm (min_le hn g)
    apply le_min hn
    intro y hy
    obtain ⟨k,rfl⟩ := discrete hn hy
    have t : Nat.find h ≤ k := Nat.find_min' h hy
    gcongr
  exact e.symm ▸ g

theorem improved_ratio : bottom true / bottom false < 161843/100000 := by
  have h : 0 < 200/(1107*π^2) := by positivity
  apply lt_of_le_of_lt (div_le_div₀ (by norm_num) Strip.upper h ordinary_sharp)
  rw [div_eq_mul_inv _ (200 / _), inv_div]
  have e : π^2 < (3.1416:ℝ)^2 := by nlinarith [pi_lt_d4,pi_pos]
  linarith only [e]

/-- Main result on both area sequences, and on the ratio for all integer n. -/
theorem lattice_result :
    Tendsto (fun n => A n / (n:ℝ)^3) atTop (𝓝 (bottom false)) ∧
    Tendsto (fun n => B n / (n:ℝ)^3) atTop (𝓝 (bottom true)) ∧
    200/(1107*π^2) ≤ bottom false ∧ bottom false < bottom true ∧
    16/15*bottom false ≤ bottom true ∧ bottom true < 4/135 ∧
    Tendsto (fun n => B n / A n) atTop (𝓝 (bottom true / bottom false)) ∧
    16/15 ≤ bottom true / bottom false ∧ bottom true / bottom false < 161843/100000 :=
  ⟨area_limit false,area_limit true,ordinary_sharp,strict_gap,liminf_separation,
    Strip.improved.2,ratio_limit.1,ratio_limit.2.1,improved_ratio⟩

#print axioms Polygon.vertices_injective
#print axioms Polygon.single_cycle
#print axioms attained
#print axioms lattice_result
end Plane
