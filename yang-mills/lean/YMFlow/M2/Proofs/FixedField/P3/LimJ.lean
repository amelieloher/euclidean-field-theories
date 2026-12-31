module

public import YMFlow.M2.Proofs.FixedField.P3.Dec
public import YMFlow.M2.Proofs.FixedField.P3.TorW
public import YMFlow.M2.Proofs.FixedField.P2.Jac
public import YMFlow.M2.Proofs.FixedField.S4.Cmp
public import YMFlow.M2.Proofs.FixedField.S4.TzLim
public import YMFlow.M2.Proofs.FixedField.P1.LWard
import YMFlow.Lib.Misc.Misc14
public import YMFlow.Lib.Taylor.Taylor24
public import YMFlow.Lib.Torus.Torus03

/-!
# l.fixedfield (i), helper: the torus coefficients of `D log U_*` and the periodic kernel converge

`tJ_tendsto` (x.critcoeff `Compare`, order one), `abs_tJ_box_le` (`BoundT` at a centred representative),
`tendsto_perKern` (`perKern_approx`).
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter

namespace YMFlow.M2.Proofs.FixedField.P3

open YMFlow YMFlow.M2

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-- The `ℤ⁴` coefficient `⟨u_α, J(h,e)Y⟩`. -/
def dJ (Ustar : Field ℤ (SU N) → Field ℤ (SU N)) (h : Link ℤ) (α : LieIdx N) (e : Link ℤ) (Y : Lie N) : ℝ :=
  dirDeriv (Lib.Taylor.Gα Ustar h α) 0 ![e] ![Y]

theorem ptDiam_one_one_T {L : ℕ+} (a b : Pt (Torus L)) :
    pdist a b ≤ ptDiam (Fin.append ![a] fun _ : Fin 1 => b) := by
  unfold ptDiam
  have h := Finset.le_sup (f := fun st : Fin (1 + 1) × Fin (1 + 1) =>
    pdist (Fin.append ![a] (fun _ : Fin 1 => b) st.1) (Fin.append ![a] (fun _ : Fin 1 => b) st.2))
    (Finset.mem_univ (Fin.castAdd 1 0, Fin.natAdd 1 0))
  have e1 : Fin.append ![a] (fun _ : Fin 1 => b) (Fin.castAdd 1 0) = a := Fin.append_left _ _ 0
  have e2 : Fin.append ![a] (fun _ : Fin 1 => b) (Fin.natAdd 1 0) = b := Fin.append_right _ _ 0
  rw [e1, e2] at h
  exact h

theorem tendsto_fineSide (K : Construction N ε) :
    Tendsto (fun Lc : ℕ+ => (((K.fineSide Lc : ℕ+) : ℕ) : ℝ)) atTop atTop := by
  have hb := Lib.Misc.K_b_pos K
  refine tendsto_atTop_atTop.2 fun M => ⟨⟨⌈M⌉₊ + 1, by omega⟩, fun Lc hLc => ?_⟩
  have h1 : ⌈M⌉₊ + 1 ≤ (Lc : ℕ) := hLc
  have h2 : (Lc : ℕ) ≤ ((K.fineSide Lc : ℕ+) : ℕ) := by
    show (Lc : ℕ) ≤ K.b * Lc
    exact Nat.le_mul_of_pos_left _ hb
  have h3 : M ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil M
  have h4 : ((⌈M⌉₊ + 1 : ℕ) : ℝ) ≤ (((K.fineSide Lc : ℕ+) : ℕ) : ℝ) := by exact_mod_cast h1.trans h2
  push_cast at h4
  linarith

variable {K : Construction N ε} {W0 : LocalAction N c Cj} {r r' c₁ C₁ : ℝ}
  {Ustar : Field ℤ (SU N) → Field ℤ (SU N)} {Cst Lst : Field ℤ (SU N) → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ}

/-- **The torus coefficients converge** (x.critcoeff `Compare`, order one). -/
theorem tJ_tendsto (hr' : 0 < r') (hBZ : CritCoeff.BoundZ K W0 r r' 1 c₁ C₁)
    (hfam : IsCritFamZ K W0 r r' Ustar Cst Lst) {C₂ : ℝ} (hC₂ : 0 < C₂) (hCmp : CritCoeff.Compare K W0 r r' 1 C₂)
    (UT : (Lc : ℕ+) → Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N))
    (hUT : ∀ Lc, IsCritFamT K W0 r r' (UT Lc))
    (hsmT : ∀ (Lc : ℕ+) (g : Link (Torus (K.fineSide Lc))) (α : LieIdx N),
      SmoothSlicesAt 1 (coarseChart (fun V => inner ℝ (lieBasis N α) (logSU (UT Lc V g))) 1) 0)
    (h : Link ℤ) (α : LieIdx N) (e : Link ℤ) (Y : Lie N) :
    Tendsto (fun Lc : ℕ+ => tJ K (UT Lc) (projLink (K.fineSide Lc) h) α (projLink Lc e) Y) atTop
      (𝓝 (dJ Ustar h α e Y)) := by
  have hpr : ∀ Lc : ℕ+, (fun j => projLink Lc (![e] j)) = ![projLink Lc e] :=
    fun Lc => by funext j; fin_cases j; rfl
  have ht := S4.tendsto_of_unit (Lib.Taylor.Gα Ustar h α)
    (fun Lc => coarseChart (fun V => inner ℝ (lieBasis N α) (logSU (UT Lc V (projLink (K.fineSide Lc) h)))) 1)
    ![e] ![Y] hC₂ (P2.smooth_cfL hr' hBZ hfam h α) (Eventually.of_forall fun Lc => hsmT Lc _ α) (by
      filter_upwards [P1.eventually_half_ge (ptDiam (Fin.append ![cellZ K.b h.1] fun i => (![e] i).1))]
        with Lc hLc Ys' hYs'
      exact (hCmp Ustar Cst Lst hfam Lc (K.fineSide Lc) rfl (UT Lc) (hUT Lc) ![e] Ys' hYs').1 h α hLc)
  simp only [hpr] at ht
  exact ht

/-- `|tJ| ≤ C₁⁺ exp(-c₁|cell g - e|)|Y|` on the torus (`BoundT`). -/
theorem abs_tJ_le (hN : 0 < N) (hr' : 0 < r') (hc₁ : 0 ≤ c₁) {Lc : ℕ+}
    (hBT : CritCoeff.BoundT K W0 r r' 1 c₁ C₁ Lc (K.fineSide Lc))
    {UT : Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N)} (hUT : IsCritFamT K W0 r r' UT)
    (g : Link (Torus (K.fineSide Lc))) (α : LieIdx N) (e : Link (Torus Lc)) (Y : Lie N) :
    |tJ K UT g α e Y| ≤ max C₁ 0 * Real.exp (-(c₁ * pdist (cellT K.b Lc g.1) e.1)) * ‖Y‖ := by
  have h := ((hBT UT hUT 1 (S4.abs_one_lt_T hN hr')).1 g α).2 ![e] ![Y]
  have hd := ptDiam_one_one_T (cellT K.b Lc g.1) e.1
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Matrix.cons_val_fin_one,
    Finset.prod_singleton] at h
  unfold tJ
  refine h.trans ?_
  have hY := norm_nonneg Y
  have hex : Real.exp (-(c₁ * ptDiam (Fin.append ![cellT K.b Lc g.1] fun _ : Fin 1 => e.1))) ≤
      Real.exp (-(c₁ * pdist (cellT K.b Lc g.1) e.1)) :=
    have hd' : (pdist (cellT K.b Lc g.1) e.1 : ℝ) ≤
        (ptDiam (Fin.append ![cellT K.b Lc g.1] fun _ : Fin 1 => e.1) : ℝ) := by exact_mod_cast hd
    Real.exp_le_exp.2 (by nlinarith)
  have hC : C₁ ≤ max C₁ 0 := le_max_left _ _
  have h0 : 0 ≤ max C₁ 0 := le_max_right _ _
  have he0 := Real.exp_pos (-(c₁ * ptDiam (Fin.append ![cellT K.b Lc g.1] fun _ : Fin 1 => e.1)))
  calc C₁ * Real.exp (-(c₁ * ptDiam (Fin.append ![cellT K.b Lc g.1] fun _ : Fin 1 => e.1))) * ‖Y‖ ≤
        max C₁ 0 * Real.exp (-(c₁ * ptDiam (Fin.append ![cellT K.b Lc g.1] fun _ : Fin 1 => e.1))) * ‖Y‖ := by
          gcongr
    _ ≤ _ := by gcongr

/-- The same at a centred representative, in `ℤ⁴` cell distances. -/
theorem abs_tJ_box_le (hN : 0 < N) (hr' : 0 < r') (hc₁ : 0 ≤ c₁) {Lc : ℕ+}
    (hBT : CritCoeff.BoundT K W0 r r' 1 c₁ C₁ Lc (K.fineSide Lc))
    {UT : Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N)} (hUT : IsCritFamT K W0 r r' UT)
    {h : Link ℤ} (hh : Lib.Torus.lft (proj (K.fineSide Lc) h.1) = h.1) (α : LieIdx N) (e : Link ℤ) (Y : Lie N) :
    |tJ K UT (projLink (K.fineSide Lc) h) α (projLink Lc e) Y| ≤
      max C₁ 0 * Real.exp (2 * c₁ * (1 + pdist e.1 0)) * ‖Y‖ *
        Real.exp (-(c₁ * pdist (cellZ K.b h.1) e.1)) := by
  refine (abs_tJ_le hN hr' hc₁ hBT hUT _ α _ Y).trans ?_
  have hd := pdist_cell_le (Lib.Misc.K_b_pos K) (Lc := Lc) (Lf := K.fineSide Lc) rfl hh e.1
  have hex : Real.exp (-(c₁ * pdist (cellT K.b Lc (projLink (K.fineSide Lc) h).1) (projLink Lc e).1)) ≤
      Real.exp (2 * c₁ * (1 + pdist e.1 0)) * Real.exp (-(c₁ * pdist (cellZ K.b h.1) e.1)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    simp only [projLink]
    nlinarith
  have h0 : 0 ≤ max C₁ 0 := le_max_right _ _
  have hY := norm_nonneg Y
  calc max C₁ 0 * Real.exp (-(c₁ * pdist (cellT K.b Lc (projLink (K.fineSide Lc) h).1) (projLink Lc e).1)) * ‖Y‖
      ≤ max C₁ 0 * (Real.exp (2 * c₁ * (1 + pdist e.1 0)) * Real.exp (-(c₁ * pdist (cellZ K.b h.1) e.1))) *
          ‖Y‖ := by gcongr
    _ = _ := by ring

/-- **The periodic kernel converges to the kernel.** -/
theorem tendsto_perKern {Kk : Kern} (hTI : Kk.TransInv) {ν S : ℝ} (hν : 0 < ν)
    (hR : YMFlow.Lib.OneStep.WRow Kk ν S) {ι : Type*} {l : Filter ι} {L : ι → ℕ+}
    (hL : Tendsto (fun i => ((L i : ℕ) : ℝ)) l atTop) (h h' : Link ℤ) :
    Tendsto (fun i => perKern (L i) (L i) Kk (projLink (L i) h) (projLink (L i) h')) l (𝓝 (Kk h h')) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hev : ∀ᶠ i in l, 2 * (ldist h h' : ℝ) ≤ ((L i : ℕ) : ℝ) := hL.eventually (eventually_ge_atTop _)
  have hlim : Tendsto (fun i => Real.exp (-(ν * ((L i : ℕ) : ℝ) / 2)) * S) l (𝓝 (0 * S)) := by
    refine Tendsto.mul_const _ ?_
    refine Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_
    have : Tendsto (fun i => ν / 2 * ((L i : ℕ) : ℝ)) l atTop := hL.const_mul_atTop (by positivity)
    refine this.congr fun i => ?_
    ring
  rw [zero_mul] at hlim
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  refine hev.mono fun i hi => ?_
  rw [Real.norm_eq_abs]
  exact YMFlow.Lib.Resolvent.perKern_approx hTI hν.le hR (L i) h h' (by exact_mod_cast hi)

end YMFlow.M2.Proofs.FixedField.P3
