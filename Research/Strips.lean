import Research.Table
import Research.Window
open Finset Filter Topology
noncomputable section
namespace Plane
variable {ι : Type} [Fintype ι]
namespace Strip
variable {m : ℕ}

abbrev Col (m : ℕ) (i : Rows) := ↥(res i) × ↥(win (m*i.val.t))
abbrev Ix (m : ℕ) := Σ i : Rows, Col m i
abbrev Idx (m : ℕ) := Bool × Ix m

def h (p : Ix m) : ℝ := p.1.val.h
def a (p : Ix m) : ℝ := p.2.1.val
def k (p : Ix m) := p.2.2.val
def x (p : Ix m) := 2*(k p:ℝ)*h p + a p
def vec (p : Idx m) : V := if p.1 then (x p.2,h p.2) else (-(x p.2+h p.2),-h p.2)
def raw (p : Ix m) : V := (2*(k p:ℝ)*h p,h p)
def refV (p : Idx m) : V := if p.1 then raw p.2 else -raw p.2

lemma cardI (m) : Fintype.card (Idx m) = 103520*m := by
  rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_sigma,← checked_count,sum_mul,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [Col,Fintype.card_prod,Fintype.card_coe,size_win,(info i).2.2.2.1,count]
  ring

lemma hp (p : Ix m) : 0 < h p := by unfold h; exact_mod_cast (info p.1).1
lemma hu (p : Ix m) : h p ≤ 20 := by unfold h; exact_mod_cast (info p.1).2.1
lemma ap (p : Ix m) : 0 ≤ a p := Nat.cast_nonneg _
lemma au (p : Ix m) : a p < 2*h p := by
  unfold h a
  exact_mod_cast ((info p.1).2.2.2.2 _ p.2.1.property).1

lemma x_order (p q : Ix m) (e : k p < k q) : x p * h q < x q * h p := by
  have g : (k p:ℝ)+1 ≤ k q := by exact_mod_cast (show k p+1 ≤ k q by omega)
  unfold x
  linarith only [mul_lt_mul_of_pos_right (au p) (hp q),
    mul_le_mul_of_nonneg_right g (mul_pos (hp p) (hp q)).le,mul_nonneg (ap q) (hp p).le]

lemma slope (p q : Ix m) (e : x p * h q = x q * h p) : p = q := by
  have eq : k p = k q := le_antisymm
    (le_of_not_gt fun g => (x_order q p g).ne e.symm)
    (le_of_not_gt fun g => (x_order p q g).ne e)
  have ea : a p * h q = a q * h p := by unfold x at e; rw [eq] at e; linarith
  have ei : p.1 = q.1 := by
    by_contra ne
    apply (apart _ _ ne).2 _ p.2.1.property _ q.2.1.property
    unfold a h at ea; exact_mod_cast ea
  have hh : h p = h q := by unfold h; rw [ei]
  rw [hh] at ea
  have da := mul_right_cancel₀ (hp q).ne' ea
  have da' : p.2.1.val = q.2.1.val := Nat.cast_injective (R:=ℝ) da
  obtain ⟨i,y,z⟩ := p
  obtain ⟨j,w,t⟩ := q
  change i = j at ei
  subst j
  have f : y = w := Subtype.ext da'
  have g : z = t := Subtype.ext eq
  rw [f,g]

lemma norep (p q : Ix m) (eq : h p = h q) : x p ≠ x q + h q := by
  intro e
  have hi : p.1 = q.1 := by
    by_contra ne
    apply (apart _ _ ne).1
    unfold h at eq; exact_mod_cast eq
  have g (u v : Ix m) (f : u.1 = v.1) : a u ≠ a v + h v := by
    rintro hh
    obtain ⟨i,u⟩ := u
    obtain ⟨j,v⟩ := v
    change i = j at f
    subst j
    exact ((info i).2.2.2.2 _ u.1.property).2 _ v.1.property (by
      unfold a h at hh; exact_mod_cast hh)
  unfold x at e
  rw [eq] at e
  have lo : (k q:ℝ) ≤ k p := by
    by_contra! m'
    have d : (k p:ℝ)+1 ≤ k q := by
      exact_mod_cast (show k p + 1 ≤ k q by
        have : k p < k q := by exact_mod_cast m'
        omega)
    linarith [mul_le_mul_of_nonneg_right d (hp q).le,ap q,au p,hp q]
  rcases lt_trichotomy (k p) (k q+1) with z|z|z
  · have l : (k p:ℝ) ≤ k q := by exact_mod_cast (show k p ≤ k q by omega)
    rw [le_antisymm l lo] at e
    exact g p q hi (by linarith)
  · rw [z,Int.cast_add,Int.cast_one] at e
    exact g q p hi.symm (by linarith)
  · have l : (k q:ℝ)+2 ≤ k p := by exact_mod_cast (show k q+2 ≤ k p by omega)
    linarith [mul_le_mul_of_nonneg_right l (hp q).le,au q,ap p,hp q]

lemma permit (m) : Allowed true (vec (m:=m)) := by
  have nz (i : Idx m) : vec i ≠ 0 := by
    intro e
    have g := congrArg Prod.snd e
    rcases i with ⟨b,p⟩
    cases b <;> simp [vec] at g <;> exact (hp p).ne' g
  refine ⟨⟨nz,?_⟩,?_,?_⟩
  · rintro ⟨b,p⟩ ⟨c,q⟩ ne hd
    have hy : (vec (b,p)).2 ≠ 0 := by cases b <;> simp [vec,(hp p).ne']
    obtain ⟨t,ht⟩ := parallel (nz _) hd
    have h0 := congrArg Prod.snd ht
    refine ⟨-t,?_,by simpa⟩
    cases b <;> cases c <;> simp [vec,det] at hd h0
    · exact (ne (Prod.ext rfl (slope p q (by linarith)))).elim
    · apply neg_pos.mpr
      exact neg_of_mul_neg_left (by linarith [hp q] : t*h p < 0) (hp p).le
    · apply neg_pos.mpr
      exact neg_of_mul_neg_left (by linarith [hp q] : t*h p < 0) (hp p).le
    · exact (ne (Prod.ext rfl (slope p q (by linarith)))).elim
  · rintro ⟨b,p⟩
    have hg : Grid (x p,h p) :=
      ⟨2*k p*p.1.val.h+p.2.1.val,p.1.val.h,by simp [h,x,a]⟩
    cases b
    · exact (show Grid (x p+h p,h p) from
        ⟨2*k p*p.1.val.h+p.2.1.val+p.1.val.h,p.1.val.h,by simp [h,x,a]⟩).neg
    · exact hg
  · rintro _ ⟨b,p⟩ ⟨c,q⟩ _ e
    cases b <;> cases c <;> simp [vec,Prod.ext_iff] at e
    · linarith [e.2,hp q,hp p]
    · exact norep q p (by linarith [e.2]) (by linarith [e.1])
    · exact norep p q (by linarith [e.2]) (by linarith [e.1])
    · linarith [e.2,hp q,hp p]
end Strip
end Plane
