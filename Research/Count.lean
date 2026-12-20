import Research.Clones
open Finset Filter Topology
noncomputable section
namespace Plane
variable {ι : Type} [Fintype ι]
open Classical
namespace Polygon
variable (P : Polygon ι)
lemma thin_axes (hp : 0 < P.twice) :
    #(univ.filter (fun i => (P.edge i).1 = 0 ∨ (P.edge i).2 = 0)) ≤ 4 := by
  let s := univ.filter fun i => (P.edge i).1 = 0
  let t := univ.filter fun i => (P.edge i).2 = 0
  have a : #s ≤ 2 := by
    by_contra! h
    obtain ⟨i,hi,j,hj,e⟩ := P.transverse hp (s:=s) (by omega)
    exact e (by simp [det,(mem_filter.mp hi).2,(mem_filter.mp hj).2])
  have b : #t ≤ 2 := by
    by_contra! h
    obtain ⟨i,hi,j,hj,e⟩ := P.transverse hp (s:=t) (by omega)
    exact e (by simp [det,(mem_filter.mp hi).2,(mem_filter.mp hj).2])
  rw [filter_or]
  exact (card_union_le s t).trans (by omega)

lemma big_count (hp : 0 < P.twice) (c : ι → Digit) (s : Finset ι) {T : ℕ} (ht : 0 < T)
    (he : ∀ i ∈ s, P.edge i = (c i).base) (hm : ∀ i ∈ s, T ≤ (c i).m) :
    (#s:ℝ)^3*(T:ℝ)^2 ≤ 128*P.X*P.Y := by
  have x := P.Xnn
  have y := P.Ynn
  by_cases h : #s = 0
  · rw [h]; simp; positivity
  have p : 0 < (#s:ℝ) := by positivity
  obtain ⟨r,hr,h1,hx⟩ := half_small s (fun i => |(P.edge i).1|) (fun _ => abs_nonneg _)
    P.X (sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _)
  obtain ⟨t,hts,h2,hy⟩ := half_small r (fun i => |(P.edge i).2|) (fun _ => abs_nonneg _)
    P.Y (sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _)
  let A := 2*P.X/((#s:ℝ)*T)
  let B := 4*P.Y/((#s:ℝ)*T)
  have ma (i) (hi : i ∈ t) : (c i).a ≤ ⌊A⌋₊ := by
    apply Nat.le_floor
    apply (le_div_iff₀ (by positivity : 0 < (#s:ℝ)*T)).mpr
    have hs := hr (hts hi)
    have e := hx i (hts hi)
    rw [he i hs,Digit.vx] at e
    calc
      _ = (T:ℝ)*(c i).a*#s := by ring
      _ ≤ _ := le_trans (by gcongr; exact hm i hs) e
  have mb (i) (hi : i ∈ t) : (c i).b ≤ ⌊B⌋₊ := by
    apply Nat.le_floor
    apply (le_div_iff₀ (by positivity : 0 < (#s:ℝ)*T)).mpr
    have hs := hr (hts hi)
    have e := hy i hi
    rw [he i hs,Digit.vy] at e
    have h' : (#s:ℝ) ≤ 2*#r := by exact_mod_cast h1
    calc
      _ = (T:ℝ)*(c i).b*#s := by ring
      _ ≤ ((c i).m:ℝ)*(c i).b*(2*#r) := by gcongr; exact hm i hs
      _ ≤ _ := by linarith
  have e := card_le_card_of_injOn (s:=t)
    (t:= Icc 1 ⌊A⌋₊ ×ˢ Icc 1 ⌊B⌋₊ ×ˢ (univ : Finset Bool) ×ˢ (univ : Finset Bool))
    (fun i => ((c i).a,(c i).b,(c i).s,(c i).t)) (fun i hi => mem_product.mpr ⟨mem_Icc.mpr ⟨(c i).pa,ma i hi⟩,mem_product.mpr
        ⟨mem_Icc.mpr ⟨(c i).pb,mb i hi⟩,mem_product.mpr ⟨mem_univ _,mem_univ _⟩⟩⟩)
    (Digit.key_inj (P.rays hp) (c:=c) t (fun i hi => he i (hr (hts hi))))
  simp only [card_product,card_univ,Fintype.card_bool,Nat.card_Icc,Nat.add_sub_cancel] at e
  have es : (#s:ℝ) ≤ 4 * (⌊A⌋₊:ℝ) * (⌊B⌋₊:ℝ) * 4 := by
    exact_mod_cast (show #s ≤ 4*⌊A⌋₊*⌊B⌋₊*4 by
      nlinarith)
  have g : (#s:ℝ) ≤ 4*A*B*4 := es.trans (by
    have ha : 0 ≤ A := by unfold A; positivity
    have hb : 0 ≤ B := by unfold B; positivity
    gcongr <;> exact Nat.floor_le (by assumption))
  have h0 := mul_le_mul_of_nonneg_right g (sq_nonneg ((#s:ℝ)*T))
  have he : 4*A*B*4*((#s:ℝ)*T)^2 = 128*P.X*P.Y := by
    rw [show 4*A*B*4*((#s:ℝ)*T)^2 = 16*(A*(#s*T))*(B*(#s*T)) by ring]
    unfold A B
    rw [div_mul_cancel₀ _ (by positivity),div_mul_cancel₀ _ (by positivity)]
    ring
  linarith only [h0,he]

/-- Choose the arms of the construction whose multiplicity is small. -/
lemma select {n R : ℕ} (_hc : Fintype.card ι = n) (hp : 0 < P.twice)
    (hg : ∀ i, Grid (P.edge i)) (hxy : P.X*P.Y ≤ 24*(n:ℝ)^3)
    (hr : 1 ≤ R) (hn : 4*R ≤ n) :
    ∃ (s : Finset ι) (c : ι → Digit), R * #sᶜ ≤ 2*n ∧
      (∀ i ∈ s, P.edge i = (c i).base) ∧ (∀ i ∈ s, (c i).m ≤ 128*R^2) := by
  let T := 128*R^2
  let a := univ.filter (fun i => (P.edge i).1 = 0 ∨ (P.edge i).2 = 0)
  have ex (i) : ∃ c : Digit, i ∉ a → P.edge i = c.base := by
    by_cases h : i ∈ a
    · exact ⟨⟨1,1,1,true,true,by decide,by decide,by decide,by decide⟩,fun hh => (hh h).elim⟩
    have he : (P.edge i).1 ≠ 0 ∧ (P.edge i).2 ≠ 0 := by simpa [a] using h
    obtain ⟨c,hc⟩ := Digit.of_grid (hg _) he.1 he.2
    exact ⟨c,fun _ => hc⟩
  choose c he using ex
  let b := univ.filter fun i => i ∉ a ∧ T < (c i).m
  have hb := P.big_count hp c b (T:=T) (by unfold T; positivity)
    (fun i hi => he i (mem_filter.mp hi).2.1) (fun i hi => (mem_filter.mp hi).2.2.le)
  have hb' : R * #b ≤ n := by
    have hr' : (1:ℝ) ≤ R := by exact_mod_cast hr
    have h3 : ((R:ℝ)*#b)^3 ≤ (n:ℝ)^3 := by
      apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 3072)
      have hh : (R:ℝ)^3*3072 ≤ (T:ℝ)^2 := by
        unfold T
        push_cast
        nlinarith only [mul_le_mul_of_nonneg_right hr' (show 0 ≤ (R:ℝ)^3 by positivity),
           show 0 ≤ (R:ℝ)^3 by positivity]
      linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ (#b:ℝ)^3 by positivity),hb,hxy]
    have hl : (R:ℝ)*#b ≤ n := le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity) h3
    exact_mod_cast hl
  refine ⟨(a ∪ b)ᶜ,c,?_,?_,?_⟩
  · rw [compl_compl]
    have ha : #a ≤ 4 := P.thin_axes hp
    refine le_trans (Nat.mul_le_mul_left R (card_union_le a b)) ?_
    rw [Nat.mul_add]
    nlinarith
  · intro i hi
    exact he i (fun h => (mem_compl.mp hi) (mem_union_left _ h))
  · intro i hi
    by_contra! h
    have g := mem_compl.mp hi
    exact g (mem_union_right _ (mem_filter.mpr ⟨mem_univ i,fun ha => g (mem_union_left _ ha),h⟩))

end Polygon
end Plane
