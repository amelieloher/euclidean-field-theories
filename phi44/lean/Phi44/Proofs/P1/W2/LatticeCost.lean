module

public import Phi44.Statements.P1.GaussianCouplingBound
public import Phi44.Statements.Foundations.P1.ContinuumGFF
import Phi44.Proofs.P1.W2.CubeWindow
import Phi44.Proofs.P1.W2.CellTrace
import Phi44.Proofs.P1.W2.CountableCost

/-! Quadratic cost of the critical-to-lattice-Gaussian coupling in (H^{-s}(Q))
(paper lines 3381–3393). -/

public noncomputable section

open MeasureTheory FourierTransform WithLp
open scoped ENNReal SchwartzMap

namespace Phi44.Proofs.W2

local notation "E" => EuclideanSpace ℝ (Fin 4)
local notation "X" => Fin 4 → ℝ

private abbrev Triple := Field × Field × Field

private def read (t : Triple) := (t.1, t.2.1)

private theorem measurable_read : Measurable read :=
  measurable_fst.prodMk (measurable_fst.comp measurable_snd)

private theorem measurable_pairMap {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (u : α → β) (c : β × β → γ) (hu : Measurable u) (hc : Measurable c) :
    Measurable (fun z : α × α => c (u z.1, u z.2)) :=
  hc.comp ((hu.comp measurable_fst).prodMk (hu.comp measurable_snd))

private theorem measurable_pairCost {s : ℝ} {Q : Set X} {u : Field → SobolevDual s Q}
    (hu : Measurable u) : Measurable (fun z : Field × Field => sobolevDualDistSq (u z.1) (u z.2)) :=
  measurable_pairMap u (fun z : SobolevDual s Q × SobolevDual s Q => sobolevDualDistSq z.1 z.2) hu
    (CountableCost.measurable_sobolevDualDistSq (s := s) (Q := Q))

private theorem transfer_cost (hRescale : RescaledFieldSobolevDual.Stmt)
    {s R L : ℝ} (hs : 1 < s) (hR : 0 < R) (P : Measure Triple)
    {a : X} {O : Matrix.orthogonalGroup (Fin 4) ℝ}
    {θ : E → ℂ} (hθ : Continuous θ) (hcθ : HasCompactSupport θ)
    (h1 : ∀ x ∈ cube a L O, θ (physical x) = 1) :
    let u := rescaledDual s R (cube a L O)
    (∫⁻ z, sobolevDualDistSq (u z.1) (u z.2) ∂P.map read) ≤
      ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ 4) * ∫⁻ t, (∫⁻ q, windowWeight (-s) q *
        ENNReal.ofReal (‖localizedFourierError θ R t q‖ ^ 2)) ∂P := by
  let Q := cube a L O
  let u := rescaledDual s R Q
  have hs₀ : 0 ≤ s := zero_le_one.trans hs.le
  obtain ⟨hi, hDual, hm⟩ := hRescale s hs₀ R hR a L O
  have hu : Measurable u := hm
  have hmCost := measurable_pairCost hu
  have hw : Measurable (windowWeight (-s) : E → ℝ≥0∞) := by unfold windowWeight; fun_prop
  have hmJ : Measurable (Function.uncurry fun t q =>
      windowWeight (-s) q * ENNReal.ofReal (‖localizedFourierError θ R t q‖ ^ 2)) :=
    (hw.comp measurable_snd).mul
      ((((measurable_localizedFourierError hθ R).comp measurable_swap).norm.pow_const 2).ennreal_ofReal)
  let J (t : Triple) := ∫⁻ q, windowWeight (-s) q *
    ENNReal.ofReal (‖localizedFourierError θ R t q‖ ^ 2)
  let c := ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ 4)
  let cost (z : Field × Field) := sobolevDualDistSq (u z.1) (u z.2)
  have hc : ∀ t : Triple, cost (read t) ≤ c * J t :=
    rescaledDualDistSq_le_localizedFourier hθ hcθ h1 hi hDual
  have hmJ' : Measurable J := hmJ.lintegral_prod_right
  change (∫⁻ z, cost z ∂P.map read) ≤ c * ∫⁻ t, J t ∂P
  calc
    _ = ∫⁻ t, cost (read t) ∂P := lintegral_map (f := cost) hmCost measurable_read
    _ ≤ ∫⁻ t, c * J t ∂P := lintegral_mono hc
    _ = _ := lintegral_const_mul c hmJ'


/-- The coupling of Theorem C has a rescaled cube cost of order
`|Q| (g⁻¹ + log R)⁻²`. A single lattice coupling works for every cube and
scale. -/
theorem criticalLatticeCouplingCost_uniform (hCouple : GaussianCouplingBound.Stmt)
    (hRescale : RescaledFieldSobolevDual.Stmt) :
    ∃ g₀ > (0 : ℝ), ∀ s : ℝ, 1 < s → ∃ M > (0 : ℝ), ∀ g : ℝ, 0 < g → g ≤ g₀ →
      CriticalObjectsWellDefined g ∧ ∃ P : Measure (Field × Field),
        IsProbabilityMeasure P ∧ P.map Prod.fst = criticalLaw g ∧
        IsCenteredGaussianField (P.map Prod.snd)
          (fun x y => (stiffness g)⁻¹ * latticeGreen (x - y)) ∧
        ∀ (a : X) (L R : ℝ) (O : Matrix.orthogonalGroup (Fin 4) ℝ), 1 ≤ L → 1 ≤ R →
          let Q := cube a L O
          let u := rescaledDual s R Q
          (∫⁻ z, sobolevDualDistSq (u z.1) (u z.2) ∂P) ≤
            ENNReal.ofReal (M * (volume Q).toReal * ((g⁻¹ + Real.log R)⁻¹) ^ 2) := by
  obtain ⟨f, hf, hf₁⟩ := exists_cubeWindow
  obtain ⟨g₀, hg₀, hcost⟩ := gaussianCoupling_localizedFourier_uniform hCouple f hf
  refine ⟨g₀, hg₀, fun s hs => ?_⟩
  obtain ⟨B, hB, hcost⟩ := hcost s hs
  let c := (2 * Real.pi)⁻¹ ^ 4
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c * B, mul_pos hc hB, fun g hg hg' => ?_⟩
  obtain ⟨hd, P, hP, _, hfirst, hfree, hb⟩ := hcost g hg hg'
  let _ : IsProbabilityMeasure P := hP
  refine ⟨hd, P.map read, (Measure.isProbabilityMeasure_map_iff measurable_read.aemeasurable).2 hP, ?_, ?_,
    fun a L R O hL hR => ?_⟩
  · rw [Measure.map_map measurable_fst measurable_read]
    exact hfirst
  · rw [Measure.map_map measurable_snd measurable_read]
    exact hfree
  let θ (z : E) := f (L⁻¹ • (z - physical a))
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hsub : Continuous (fun z : E => z - physical a) := continuous_id.sub continuous_const
  have hθ : Continuous θ := f.continuous.comp (hsub.const_smul L⁻¹)
  have hcθ : HasCompactSupport θ := by
    let e := (Homeomorph.addRight (-(physical a))).trans
      (Homeomorph.smulOfNeZero L⁻¹ (inv_ne_zero hL₀.ne'))
    exact hf.comp_homeomorph e
  have h1 : ∀ x ∈ cube a L O, θ (physical x) = 1 := hf₁ a hL₀ O
  have hbc := hb (LinearIsometryEquiv.refl ℝ E) (physical a) L R hL hR
  change (∫⁻ t, (∫⁻ q, windowWeight (-s) q *
    ENNReal.ofReal (‖localizedFourierError θ R t q‖ ^ 2)) ∂P) ≤
    ENNReal.ofReal (B * L ^ 4 * ((g⁻¹ + Real.log R)⁻¹) ^ 2) at hbc
  refine (transfer_cost hRescale hs (zero_lt_one.trans_le hR) P hθ hcθ h1).trans ?_
  refine (mul_le_mul_right hbc _).trans_eq ?_
  rw [cube_volume_toReal a hL₀ O, ← ENNReal.ofReal_mul hc.le]
  congr 1
  ring

end Phi44.Proofs.W2
