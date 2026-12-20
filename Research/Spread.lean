import Research.Assembly
open Finset Filter Topology
noncomputable section
namespace Plane
variable {ι : Type} [Fintype ι]
open Classical Design

lemma exact_size {m h L N : ℕ} (hm : 0 < m) (hn : L*m+h+3 ≤ N) :
    ∃ l r : ℕ, L ≤ l ∧ r < m ∧ m*l + (h+r) + 3 = N := by
  let k := N-h-3
  have hk : L*m ≤ k := by unfold k; omega
  exact ⟨k/m,k%m,(Nat.le_div_iff_mul_le hm).mpr hk, Nat.mod_lt _ hm,by
    have := Nat.mod_add_div k m
    unfold k at *
    omega⟩

lemma copy_at_scale {P : Polygon ι} {n R l r : ℕ} {d : Bool} {a : ℝ}
    (hn : Fintype.card ι = n) (hp : 0 < P.twice) (hg : P.Model d a) (hn' : 0 < n)
    (hR : 8 ≤ R) (hc : cutoff R ≤ n) (hy : 1 ≤ P.Y) (hx : P.Y ≤ P.X)
    (hw : P.X*P.Y ≤ 24*(n:ℝ)^3)
    {s : Finset ι} (c : ι → Digit) (he : ∀ i ∈ s, P.edge i = (c i).base)
    (hm : ∀ i ∈ s, (c i).m ≤ 128*R^2)
    (hl : liftMin R n ≤ l) (hr : r < #s) :
    ∃ v : Full s l r → V, Allowed d v ∧ (∑ i, v i) = 0 ∧
      eightArea v/8 ≤ (l:ℝ)^3*(P.twice/2 + 480/(R:ℝ)*(n:ℝ)^3) := by
  have hR' : 0 < R := by omega
  have hl' : 0 < l := lt_of_lt_of_le (by unfold liftMin; positivity) hl
  let H := 24*(n:ℝ)^3/P.Y
  have yp : 0 < P.Y := by linarith
  have hh : 0 < H := by unfold H; positivity
  have eq : H*P.Y = 24*(n:ℝ)^3 := div_mul_cancel₀ _ yp.ne'
  have hX : P.X ≤ H := (le_div_iff₀ yp).mpr hw
  have hY : P.Y ≤ H := hx.trans hX
  have hW : (n:ℝ)^3 ≤ H^2 := by nlinarith [mul_le_mul_of_nonneg_left hY hh.le]
  obtain ⟨y,ay,ey⟩ := core_exists hp hg.pair hn hn' hR' hl' hh hY hc hW c he hm
  have hA : (l:ℝ)^2 ≤ (l:ℝ)^2 * H := le_mul_of_one_le_right (sq_nonneg _) (hy.trans hY)
  have hB : (l:ℝ) ≤ l * P.Y := le_mul_of_one_le_right (by positivity) hy
  obtain ⟨k1,k2,_⟩ := counts hn hl' hr
  have h0 := ideal_closed P.edge s l r P.closed
  obtain ⟨v,av,zv,eb⟩ := finish hR hl' hl hA hB k2 k1 (proto P.edge s l) y
    (reserve P.edge s l r) ay (grid_reserve _ _ _ _ hg.edge_grid) ey h0
  have hd := stability_bill (by positivity) (by positivity)
    (show (8:ℝ) ≤ R by exact_mod_cast hR) h0 zv (ideal_cost s l r hl' hX yp hh) eb
  rw [ideal_area _ _ _ _ hl',P.kernel_area hp] at hd
  refine ⟨v,av,zv,hd.trans_eq ?_⟩
  rw [show (l:ℝ)^2*H*(l*P.Y) = (l:ℝ)^3*(H*P.Y) by ring,eq]
  ring


theorem spread {d : Bool} {n R : ℕ}
    (hR : 8 ≤ R) (hn : 4*R ≤ n) (hc : cutoff R ≤ n)
    {x : ℝ} (hx : x ∈ values d n) (hx' : x ≤ (n:ℝ)^3) :
    ∀ᶠ N : ℕ in atTop, ∃ l : ℕ, 0 < l ∧ ((R:ℝ)-2)*n*l ≤ R*(N:ℝ) ∧
      minimum d N ≤ (l:ℝ)^3*(x + 480/(R:ℝ)*(n:ℝ)^3) := by
  have hn' : 0 < n := by omega
  have hx0 := pos_values d (by omega : 3 ≤ n) x hx
  obtain ⟨ι,inst,Q,eq,g,diff,hxq⟩ := hx
  have q : Q.Model d (2*x) := by
    refine ⟨by linarith,g,?_⟩
    intro e i j ne he
    exact ne (diff e (show Polygon.lenSq (Q.edge i) = Polygon.lenSq (Q.edge j) by
      rw [he]; simp [Polygon.lenSq]))
  obtain ⟨P,hg,hp,hy,hxy⟩ := Q.small_width q (by linarith)
  have h1 : 1 ≤ P.Y := by
    obtain ⟨k,hk⟩ := P.Ynat hg
    rw [hk] at hp ⊢
    have h : 0 < k := by exact_mod_cast hp
    exact_mod_cast h
  have p0 : 0 < P.twice := hg.area.symm ▸ (by positivity : 0 < 2*x)
  have hw : P.X*P.Y ≤ 24*(n:ℝ)^3 := by linarith
  obtain ⟨s,c,hs,he,hm⟩ := P.select eq p0 hg.edge_grid hw (by omega : 1 ≤ R) hn
  have hsize := card_add_card_compl s
  rw [eq] at hsize
  have hpos : 0 < #s := by nlinarith
  filter_upwards [eventually_ge_atTop (liftMin R n * #s + #sᶜ + 3)] with N hN
  obtain ⟨l,r,hl,hr,e⟩ := exact_size hpos hN
  have hl' : 0 < l := lt_of_lt_of_le (by unfold liftMin; positivity) hl
  obtain ⟨v,av,zv,hv⟩ := copy_at_scale eq p0 hg hn' hR hc h1 hy hw c he hm hl hr
  have ec := (counts eq hl' hr).2.2.trans e
  have hval := realize_edges (d:=d) zv av.rays av.grid (by rw [ec]; omega) av.pair
  rw [ec] at hval
  refine ⟨l,hl',?_,(min_le (by omega) hval).trans (hv.trans_eq ?_)⟩
  · have h : R*n ≤ R*#s + 2*n := by nlinarith
    have h' : (R:ℝ)*n ≤ R*(#s:ℝ) + 2*n := by exact_mod_cast h
    have h'' : (#s:ℝ)*l ≤ N := by exact_mod_cast (show #s*l ≤ N by omega)
    linarith only [mul_le_mul_of_nonneg_right h' (show 0 ≤ (l:ℝ) by positivity),
      mul_le_mul_of_nonneg_left h'' (show 0 ≤ (R:ℝ) by positivity)]
  · rw [hg.area]; ring
#print axioms spread
end Plane
