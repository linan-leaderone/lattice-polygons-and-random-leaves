import Research.StripArea
open Finset Filter Topology
noncomputable section
namespace Plane
variable {ι : Type} [Fintype ι]
namespace Strip
variable {m : ℕ}

def C : ℝ := 1000000000000
lemma Cp : 0 < C := by unfold C; norm_num

lemma raw_budget (hm : 8 ≤ m) :
    bill (C*(m:ℝ)^2) (C*m) (refV (m:=m)) ≤ 2 := by
  have p : 0 < m := by omega
  have c := Cp
  have aux (i : Idx m) : fee (C*(m:ℝ)^2) (C*m) (refV i) ≤ 1/(103520*(m:ℝ)) := by
    obtain ⟨b,g⟩ := i
    have h : |(k g:ℝ)| ≤ 2100*(m:ℝ) := by
      have e := mem_Ico.mp g.2.2.property
      have ht : m*g.1.val.t ≤ 2100*m := by rw [mul_comm 2100]; gcongr; exact (info g.1).2.2.1
      have h' : |k g| ≤ (2100:ℤ)*m := by unfold k; rw [abs_le]; omega
      exact_mod_cast h'
    have a : |(raw g).1| ≤ 84000*(m:ℝ) := by
      change |2*(k g:ℝ)*Strip.h g| ≤ _
      rw [abs_mul,abs_mul,abs_of_pos (hp g),abs_of_pos (by norm_num : (0:ℝ)<2)]
      calc
        _ ≤ 2*(2100*m:ℝ)*20 := by have := (hp g).le; gcongr; exact hu g
        _ = _ := by ring
    have t : fee (C*(m:ℝ)^2) (C*m) (raw g) ≤ 1/(103520*(m:ℝ)) := by
      unfold fee
      calc
        _ ≤ (84000*(m:ℝ))/(C*m^2)+20/(C*m) := by
          refine add_le_add (div_le_div_of_nonneg_right a (by positivity))
            (div_le_div_of_nonneg_right ?_ (by positivity))
          change |Strip.h g| ≤ 20
          rw [abs_of_pos (hp g)]; exact hu g
        _ ≤ _ := by
          rw [show 84000*(m:ℝ)/(C*m^2) = 84000/(C*m) by field_simp; ring,
            ← add_div,div_le_div_iff₀ (by positivity) (by positivity)]
          unfold C; linarith [show 0 < (m:ℝ) by positivity]
    cases b <;> simpa [refV,fee] using t
  exact le_trans (sum_le_sum (s:=univ) fun i _ => aux i) (by
    rw [sum_const,nsmul_eq_mul,card_univ,cardI,Nat.cast_mul,Nat.cast_ofNat,← mul_div_assoc,
      mul_one,div_self (by positivity)]; norm_num)

lemma delta_budget (hm : 8 ≤ m) :
    bill (C*(m:ℝ)^2) (C*m) (refV (m:=m)-vec) ≤ 1/(m:ℝ) := by
  have p : 0 < m := by omega
  have c := Cp
  have aux (i : Idx m) :
      fee (C*(m:ℝ)^2) (C*m) (refV i - vec i) ≤ 60/(C*(m:ℝ)^2) := by
    obtain ⟨b,g⟩ := i
    cases b <;> simp [fee,vec,refV,raw,x] <;>
      apply div_le_div_of_nonneg_right _ (by positivity) <;>
      rw [abs_le] <;> constructor <;> linarith [hp g,hu g,ap g,au g]
  refine le_trans (sum_le_sum (s:=univ) fun i _ => aux i) ?_
  rw [sum_const,nsmul_eq_mul,card_univ,cardI,Nat.cast_mul,Nat.cast_ofNat]
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  unfold C; nlinarith [sq_nonneg (m:ℝ)]

lemma strip_bound (hm : 8 ≤ m) :
    minimum true (103520*m+3) ≤
      ((98598014912408:ℝ)/3 + 20*C^2/m)*(m:ℝ)^3 := by
  have p : 0 < m := by omega
  have c := Cp
  let A := C*(m:ℝ)^2
  let B := C*(m:ℝ)
  have pa : 0 < A := by unfold A; positivity
  have pb : 0 < B := by unfold B; positivity
  obtain ⟨t,h,z,e⟩ := close_three (permit m) _ (ref_closed m) pa pb
  let v := Sum.elim (vec (m:=m)) t
  let w := Sum.elim (refV (m:=m)) (0 : Three → V)
  have w0 : ∑ i, w i = 0 := by simp only [w,Fintype.sum_sum_type,Sum.elim_inl,
    Sum.elim_inr,ref_closed,Pi.zero_apply,sum_const_zero,add_zero]
  have w1 : bill A B w ≤ 2 := by
    unfold w
    rw [bill_sum]
    have h0 : bill A B (0 : Three → V) = 0 := by simp [bill,fee]
    rw [h0,add_zero]
    exact raw_budget hm
  have w2 : bill A B (w-v) ≤ 8/(m:ℝ) := by
    have h' : (3*(Fintype.card (Idx m):ℝ)+4)/A + 3/B ≤ 1/(m:ℝ) := by
      rw [cardI,Nat.cast_mul,Nat.cast_ofNat]
      have h8 : (8:ℝ) ≤ m := by exact_mod_cast hm
      unfold A B C
      rw [show 3/((1000000000000:ℝ)*m) =
        3*m/(1000000000000*(m:ℝ)^2) by field_simp; ring,← add_div,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have e1 : bill A B (refV (m:=m)-vec) ≤ 1/(m:ℝ) := delta_budget hm
    unfold w v
    rw [elim_sub,bill_sum]
    have h0 : (0:ℝ) ≤ 1/m := by positivity
    simp only [div_eq_mul_inv] at e1 e h' h0 ⊢
    linarith only [e1,e,h',h0]
  have ea : eightArea w = eightArea (refV (m:=m)) := by
    have e0 (x : V) : K 0 x = 0 := by simp [K,det]
    have e1 (x : V) : K x 0 = 0 := by simp [K,det]
    simp [eightArea,w,Fintype.sum_sum_type,e0,e1]
  have hv := stability_bill pa pb (show 8 ≤ (m:ℝ) by exact_mod_cast hm) w0 z w1 w2
  rw [ea] at hv
  have hn : Fintype.card (Idx m ⊕ Three) = 103520*m+3 := by
    rw [Fintype.card_sum,cardI,card_three]
  have g := realize_edges (d:=true) z h.rays h.grid (by rw [hn]; omega) h.pair
  rw [hn] at g
  apply le_trans (min_le (by omega) g)
  apply hv.trans
  unfold A B
  simp only [div_eq_mul_inv]
  linarith only [ref_area m]

theorem upper :
    bottom true ≤ (98598014912408:ℝ)/3/103520^3 := by
  have et : Tendsto (fun m : ℕ => 103520*m+3) atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop k] with m hm
    omega
  have h : Tendsto (fun m : ℕ => 20*C^2/(m:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have g := ((tendsto_const_nhds (x:=(98598014912408:ℝ)/3)).add h).div_const (103520^3)
  rw [add_zero] at g
  apply le_of_tendsto_of_tendsto ((area_limit true).comp et) g
  filter_upwards [eventually_ge_atTop 8] with m hm
  have p : 0 < m := by omega
  simp only [Function.comp_apply,normArea]
  have hn : 0 < (↑(103520*m+3):ℝ)^3 := by positivity
  apply (div_le_iff₀ hn).mpr
  refine (strip_bound hm).trans ?_
  calc
    _ = ((98598014912408:ℝ)/3+20*C^2/m)/103520^3 * (103520*(m:ℝ))^3 := by ring
    _ ≤ _ := by gcongr; push_cast; linarith

theorem improved : bottom true < 296261/10000000 ∧ bottom true < 4/135 :=
  ⟨upper.trans_lt (by norm_num),upper.trans_lt (by norm_num)⟩
#print axioms upper
#print axioms improved
end Strip
end Plane
