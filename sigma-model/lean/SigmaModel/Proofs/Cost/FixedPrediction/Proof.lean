module

public import SigmaModel.Statements.Cost.Fixed
public import SigmaModel.Proofs.Cost.FixedPrediction.Estimate
public import SigmaModel.Proofs.Cost.FixedPrediction.PredictionRows

/-! `CostFixedPrediction.Stmt`, the scalar prediction part of the fixed-rotation
estimate at L4965–L4976 and L4983–L4986. -/

public section

open MeasureTheory
open scoped ENNReal NNReal Matrix

namespace SigmaModel

open CostFixedPrediction

private theorem control_of_chords {X : TorusChain} {J n k p : ℕ}
    {g G : ℕ → StepGrid} {μ : Measure (X.LocHistory J n)} [IsProbabilityMeasure μ]
    {q D : ℝ} (hq : 2 ≤ q) (hpq : 2*q ≤ (p : ℝ)) (hD : 0 ≤ D)
    (hgrid : g = G) (hX : X.IsCompatible G J) (hreg : ∀ i < J, (G i).IsLawful)
    (hch : ∀ (i : Fin J), i.val ≤ k → ∀ e : LocChord X i,
      eLpNorm (chordVector g i e) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal D) :
    ChordControl G μ (2*q).toNNReal k D := by
  subst g
  refine ⟨hD, by rw [Real.one_le_toNNReal]; linarith, hX, hreg, ?_⟩
  intro i hi e
  have he' : ((2*q).toNNReal : ℝ≥0∞) ≤ ENNReal.ofReal (p : ℝ) := by
    rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (by positivity)]
    exact ENNReal.ofReal_le_ofReal hpq
  exact (eLpNorm_le_eLpNorm_of_exponent_le he').trans (hch i hi e)

theorem CostFixedPrediction.proof : CostFixedPrediction.Stmt := by
  classical
  intro n hn φ hφ Ag Fclass cg cs Cst hcg hcs hCst
  obtain ⟨L₁, hL₁, hchord⟩ := chord_bounds n hn φ Ag Fclass
  obtain ⟨a, M, L₂, ha, hM, hrows⟩ := prediction_rows Ag Fclass
  obtain ⟨S, hS, hmoment⟩ := exponential_moment ha
  refine ⟨max L₁ L₂, hL₁.trans (le_max_left ..), ?_⟩
  intro L _ hL hdy K A σ hA hr κ Cf O ε P D M₀ hP hM₀
  have hL₃ : 3 ≤ L := hL₁.trans ((le_max_left ..).trans hL)
  have hLpos : 0 < L := by omega
  refine ⟨2, le_rfl, ?_⟩
  intro H hH q hq
  let p : ℕ := 2 * ⌈q⌉₊
  have hpq : 2*q ≤ (p : ℝ) := by
    dsimp [p]
    push_cast
    linarith [Nat.le_ceil q]
  have hp : 2 ≤ p := by exact_mod_cast (show (2 : ℝ) ≤ p by linarith)
  have hpe : Even p := even_two_mul _
  by_cases hfree : (∀ k, IsForm Fclass (κ k)) ∧ κ 0 = laplaceForm ∧
      IsFreeTower K.grid κ Cf
  · obtain ⟨Cpar, Pmin, hCpar, hPmin, hchord⟩ :=
      hchord L ((le_max_left ..).trans hL) hdy K A σ κ Cf hr
        hfree.1 hfree.2.1 hfree.2.2 P D M₀ H hP hM₀ hH p hpe hp
    let R := Real.sqrt 2 * M * 2 * (4 * (L : ℝ)) * S
    refine ⟨R * Cpar, Pmin, by positivity, hPmin, ?_⟩
    intro Pper hPper
    obtain ⟨Bmin, hBmin, hchord⟩ := hchord Pper hPper
    refine ⟨Bmin, hBmin, ?_⟩
    intro β b B Y s setup J m₀ t _ X hB had ht hmJ hmargin μ l h hk hkm k atK atL
      F hF hfix
    let G := fun _ : ℕ => ordinaryGrid φ L
    have hgrid : K.grid = G := setup.grid
    have hX : X.IsCompatible G J := hgrid ▸ had.compatible
    have hreg (i : ℕ) (hi : i < J) : (G i).IsRegular Ag ∧ 0 < b i := by
      refine ⟨hr.1, ?_⟩
      exact zero_lt_one.trans_le (Tools.one_le_strength
        (Tools.stiffGamma_nonneg hn (by omega : 1 ≤ L)) hH
        (setup.strength i (hi.le.trans had.le)).1)
    have hregK (i : ℕ) (hi : i < J) : (K.grid i).IsRegular Ag ∧ 0 < b i := by
      rw [hgrid]
      exact hreg i hi
    let : IsProbabilityMeasure μ :=
      (LocHistoryMarginals.proof n hn K.grid Ag b β J X had.compatible hregK).1
    have history := setup.liftRegularHistory rfl had ht ht hmJ hmargin
    have hBk : Bmin ≤ B k := hB.trans (SpinPredictionBounds.remaining_anti (L := L) hn (by omega)
      (setup.strength k (hkm.trans (hmJ.le.trans had.le))).2.1
      (setup.strength m₀ (hmJ.le.trans had.le)).2.1 hkm)
    have hBpos : 0 < B k := by linarith
    let D₀ := Cpar / Real.sqrt (B k)
    have hD₀ : 0 ≤ D₀ := by dsimp [D₀]; positivity
    have hch : ∀ (i : Fin J), i.val ≤ k → ∀ e : LocChord X i,
        eLpNorm (chordVector K.grid i e) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal D₀ :=
      hchord s β b B Y J m₀ t t history hB k hkm
    have hcontrol : ChordControl G μ (2*q).toNNReal k D₀ :=
      control_of_chords hq hpq hD₀ hgrid hX (fun i hi => (hreg i hi).1.lawful) hch
    have hrows' := hrows G κ Cf l X (hreg l (by omega)).1
      ((le_max_right ..).trans hL) (setup.form l) (hgrid ▸ setup.tower)
      (hX l (by omega))
    have hmoment' := hmoment (X.per (l+1))
    have hfix' := fixed_estimate hLpos hX l h (by omega) hq hM.le μ hcontrol
      (X.liftPred G Cf l 1) hrows'.1 hrows'.2 hmoment' F
      (fun y => (hF y).1.1) (fun y => (hF y).2) (fun y state => (hfix y state).2)
    have hscale : D₀ = Cpar * B k ^ (-1 / 2 : ℝ) := by
      dsimp [D₀]
      rw [Real.sqrt_eq_rpow, div_eq_mul_inv,
        show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg hBpos.le]
    have hdepth : k - l = h+1 := by omega
    change Bg.MixedNorm.squareNorm μ q (fun x (state : X.LocHistory J n) =>
        Matrix.toEuclideanLin
          (F (X.liftAncestor G (l+1) h (X.liftAncestor G l 1 x)) state -
            ∑ y, X.liftPred G Cf l 1 x y • F (X.liftAncestor G (l+1) h y) state)
          (state atL x : Amb n)) ≤
        R * D₀ * (1 + (h+1 : ℕ)) * (L : ℝ) ^ ((h+1 : ℕ) / (2 : ℝ)) *
        Bg.MixedNorm.squareNorm μ (2*q) (fun y state => Real.sqrt (soNormSq (F y state)))
      at hfix'
    rw [← hgrid, hscale] at hfix'
    rw [hdepth]
    exact hfix'.trans_eq (by ring)
  · refine ⟨0, 1, le_rfl, zero_lt_one, ?_⟩
    intro Pper _
    refine ⟨2, by norm_num, ?_⟩
    intro β b B Y s setup
    exact (hfree ⟨setup.form, setup.base, setup.tower⟩).elim

end SigmaModel
