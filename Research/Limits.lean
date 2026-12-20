import Research.Spread
open Finset Filter Topology
noncomputable section
namespace Plane
variable {ι : Type} [Fintype ι]

lemma near_bottom (d : Bool) {R : ℕ} (hr : 8 ≤ R) :
    ∃ n : ℕ, 4*R ≤ n ∧ cutoff R ≤ n ∧
      ∃ x ∈ values d n, x ≤ (n:ℝ)^3 ∧ x ≤ (bottom d + 1/R)*(n:ℝ)^3 := by
  have rp : 0 < R := by omega
  obtain ⟨M,hM⟩ := exists_nat_gt (cutoff R)
  obtain ⟨n,hn,hm,e⟩ : ∃ n : ℕ, 4*R ≤ n ∧ M ≤ n ∧ normArea d n < bottom d + 1/R := by
    by_contra! g
    have h : bottom d + 1/R ≤ bottom d := by
      apply le_bottom
      filter_upwards [eventually_ge_atTop (4*R),eventually_ge_atTop M] with n h1 h2
      exact g n h1 h2
    linarith [show (0:ℝ) < 1/R by positivity]
  have np : 0 < n := by omega
  have n3 : 3 ≤ n := by omega
  refine ⟨n,hn,hM.le.trans (by exact_mod_cast hm),?_⟩
  have hmin := (div_lt_iff₀ (by positivity : 0 < (n:ℝ)^3)).mp e
  obtain ⟨y,hy,hy'⟩ := data d n3
  rw [minimum,if_pos n3] at hmin
  obtain ⟨x,hx,g⟩ := exists_lt_of_csInf_lt ⟨y,hy⟩ hmin
  by_cases h : x ≤ (n:ℝ)^3
  · exact ⟨x,hx,h,g.le⟩
  · exact ⟨y,hy,by linarith [show 0 ≤ (n:ℝ)^3 by positivity],
      by linarith [show 0 ≤ (n:ℝ)^3 by positivity]⟩

def envelope (a : ℝ) (R : ℕ) := ((R:ℝ)/(R-2:ℝ))^3 * (a + 481/R)

lemma envelope_limit (a : ℝ) : Tendsto (envelope a) atTop (𝓝 a) := by
  have h (b : ℝ) : Tendsto (fun n : ℕ => b/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have t := (((tendsto_const_nhds (x:=(1:ℝ))).sub (h 2)).inv₀ (by norm_num)).pow 3
  have e := t.mul ((tendsto_const_nhds (x:=a)).add (h 481))
  simp only [sub_zero,inv_one,one_pow,add_zero,one_mul] at e
  refine e.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (n:ℝ) ≠ 0 := by positivity
  simp only [envelope]
  rw [show (1:ℝ)-2/n = ((n:ℝ)-2)/n by rw [sub_div,div_self hn'],inv_div]

lemma eventual_upper (d : Bool) {R : ℕ} (hr : 8 ≤ R) :
    ∀ᶠ N in atTop, normArea d N ≤ envelope (bottom d) R := by
  obtain ⟨n,hn,hc,x,hx,hx',h⟩ := near_bottom d hr
  have h0 : 0 ≤ bottom d := le_bottom _ (Eventually.of_forall fun i => (normalized_bounds d i).1)
  have hr' : (8:ℝ) ≤ R := by exact_mod_cast hr
  have hp : 0 < (R:ℝ)-2 := by linarith
  have rp : 0 < R := by omega
  filter_upwards [spread hr hn hc hx hx',eventually_ge_atTop 1] with N hN n0
  obtain ⟨l,hl,hl',e⟩ := hN
  have eq : (l:ℝ)*n ≤ ((R:ℝ)/(R-2:ℝ))*N := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hp]; linarith
  have g : x + 480/(R:ℝ)*(n:ℝ)^3 ≤ (bottom d + 481/R)*(n:ℝ)^3 := by
    simp only [div_eq_mul_inv] at h ⊢
    linarith
  apply (div_le_iff₀ (by positivity : 0 < (N:ℝ)^3)).mpr
  calc
    _ ≤ (l:ℝ)^3*((bottom d + 481/R)*(n:ℝ)^3) :=
      e.trans (mul_le_mul_of_nonneg_left g (by positivity))
    _ = ((l:ℝ)*n)^3*(bottom d + 481/R) := by ring
    _ ≤ (((R:ℝ)/(R-2:ℝ))*N)^3*(bottom d + 481/R) := by gcongr
    _ = _ := by unfold envelope; ring

/-- Both limits, with no refinement hypothesis. -/
theorem area_limit (d : Bool) : Tendsto (normArea d) atTop (𝓝 (bottom d)) := by
  apply tendsto_order.mpr
  constructor
  · intro c hc
    exact eventually_lt_of_lt_liminf hc
      (isBoundedUnder_of_eventually_ge (Eventually.of_forall fun i => (normalized_bounds d i).1))
  · intro c hc
    obtain ⟨R,hr,he⟩ := ((eventually_ge_atTop (8:ℕ)).and
      ((envelope_limit (bottom d)).eventually (gt_mem_nhds hc))).exists
    exact (eventual_upper d hr).mono fun _ h => h.trans_lt he

theorem ratio_limit :
    Tendsto (fun n => B n / A n) atTop (𝓝 (bottom true / bottom false)) ∧
    16/15 ≤ bottom true / bottom false ∧ 1 < bottom true / bottom false := by
  have hp : 0 < bottom false := lt_of_lt_of_le (by norm_num) bottom_positive
  have g := (le_div_iff₀ hp).mpr liminf_separation
  refine ⟨((area_limit true).div (area_limit false) hp.ne').congr' ?_,g,by linarith⟩
  filter_upwards [eventually_ge_atTop 1] with i hi
  exact div_div_div_cancel_right₀ (by positivity : (i:ℝ)^3 ≠ 0) (B i) (A i)

#print axioms area_limit
#print axioms ratio_limit
end Plane
