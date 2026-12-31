module

public import SigmaModel.Proofs.Point.WaveMoved.Components
public import SigmaModel.Proofs.Point.WaveMoved.Limit
public import SigmaModel.Statements.Point.Wave

/-!
# RangeWaveMoved (L7429–L7435)

The exterior turn acts boundedly on the ambient Hilbert space. The weak adjoint commutator
and the first-order Duhamel identity give the squared quotient estimate. The limiting
coefficient is the time integral of the mixed drift energy, and the two degrees of the
crossing bonds give the factor sixteen.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace SigmaModel.WaveMoved

open Bg FormCalc

noncomputable section

variable {n t w : ℕ} {μ : Measure (Config (Site t w) n)} [IsProbabilityMeasure μ]

local notation "V" => RangeState μ
local notation "pair" => WithLp.toLp 2

private theorem angle_difference {β : ℝ} (L : GibbsData β μ)
    (I : Finset (Site t w)) {y : Site t w} (hy : y ∉ I) (τ : RotPlane n)
    {W : ℝ → V →L[ℂ] V} (hW : IsWaveGroup (partialGraph μ (I : Set _)) W)
    (hG : Spectrum.IsClosedGraph (partialGraph μ (I : Set _)))
    (f : FunL2 μ) (hf : RangeSupported I f) (u : ℝ)
    (a : I → Fin n → FunL2 μ)
    (ha : IsRangeComponents I (W (u / Real.sqrt β) (pair (f, 0))).snd a)
    (ε : ℝ≥0∞) (hε : 0 < ε) :
    let z s := W (s / Real.sqrt β) (pair (f, 0))
    let κ := ENNReal.ofReal (β * |u| *
      sourceTimeEnergy I y u (fun s => (z s).snd) (planeGenerator τ))
    ∀ᶠ θ in 𝓝[≠] (0 : ℝ),
      eLpNorm (fun q => (z u).fst (rangeMove y τ θ q) - (z u).fst q) 2 μ ^ 2 +
        ∑ x, ∑ i, eLpNorm (fun q => a x i (rangeMove y τ θ q) - a x i q) 2 μ ^ 2 ≤
      ENNReal.ofReal (θ ^ 2) * (κ + ε) := by
  dsimp only
  let z (s : ℝ) := W (s / Real.sqrt β) (pair (f, (0 : FormL2 μ)))
  let v (s : ℝ) := (z s).snd
  let κ := ENNReal.ofReal (β * |u| * sourceTimeEnergy I y u v (planeGenerator τ))
  let m (θ : ℝ) := Real.exp (turnCost β (planeIso τ θ)) * β * |u| *
    sourceTimeEnergy I y u v (angleSlope τ θ)
  have hv : Continuous v := (WithLp.sndL 2 ℂ _ _).continuous.comp
    ((hW.continuous _).comp (continuous_id.div_const _))
  have hlim : Tendsto m (𝓝[≠] (0 : ℝ))
      (𝓝 (β * |u| * sourceTimeEnergy I y u v (planeGenerator τ))) :=
    angle_majorant_tendsto β I y τ u v hv
  have hlim' : Tendsto (fun θ => ENNReal.ofReal (m θ)) (𝓝[≠] (0 : ℝ)) (𝓝 κ) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim
  have hκlt : κ < κ + ε := ENNReal.lt_add_right ENNReal.ofReal_ne_top hε.ne'
  have he : ∀ᶠ θ in 𝓝[≠] (0 : ℝ), ENNReal.ofReal (m θ) < κ + ε :=
    hlim'.eventually (Iio_mem_nhds hκlt)
  filter_upwards [he, self_mem_nhdsWithin] with θ hθm hθ'
  have hθ : θ ≠ 0 := hθ'
  let g := planeIso τ θ
  have h₁ := component_turn_bound L I y g (z u) a ha
  have h₂ := turn_wave_bound L I hy g hW hG f hf u
  change ‖pairMap (pullScalar L y g) (pullForm L y g) (z u) - z u‖ ^ 2 ≤
    Real.exp (turnCost β g) * β * |u| * sourceTimeEnergy I y u v (reverseDelta g) at h₂
  rw [show reverseDelta g = θ • angleSlope τ θ from angleSlope_scale τ hθ,
    sourceTimeEnergy_smul] at h₂
  have h₃ : ‖pairMap (pullScalar L y g) (pullForm L y g) (z u) - z u‖ ^ 2 ≤
      θ ^ 2 * m θ := by
    convert h₂ using 1
    dsimp [m, g]
    ring
  simp_rw [rangeMove_eq_turn]
  exact h₁.trans ((ENNReal.ofReal_le_ofReal h₃).trans (by
    rw [ENNReal.ofReal_mul (sq_nonneg _)]
    gcongr))

end

end SigmaModel.WaveMoved

namespace SigmaModel

/-- Exterior difference quotients of the regional wave, with the sharp summed bound of L7434. -/
theorem RangeWaveMoved.proof_of (hclosed : FormCalc.PartialGraphClosed.Stmt) :
    RangeWaveMoved.Stmt := by
  intro n t w hn ht hw β hβ μ _ hμ I N hN W hW f hf u
  dsimp only
  intro a ha
  let L : WaveMoved.GibbsData β μ := ⟨by omega, ht, hw, hβ, hμ⟩
  let z (s : ℝ) := W (s / Real.sqrt β) (WithLp.toLp 2 (f, (0 : FormL2 μ)))
  let v (s : ℝ) := (z s).snd
  have hv : Continuous v := (WithLp.sndL 2 ℂ _ _).continuous.comp
    ((hW.continuous _).comp (continuous_id.div_const _))
  let κ (y : Site t w) (τ : Bg.RotPlane n) :=
    ENNReal.ofReal (β * |u| * WaveMoved.sourceTimeEnergy I y u v (Bg.planeGenerator τ))
  have hN' (y : Site t w) (hy : y ∈ N) : y ∉ I := by
    have h : y ∈ Bg.exteriorNeighbours I := hN ▸ hy
    exact h.1
  have hG := ((hclosed n t w L.dim_pos β μ hμ).2 (I : Set (Site t w))).1
  refine ⟨κ, ?_, ?_⟩
  · intro y hy τ ε hε
    exact WaveMoved.angle_difference L I (hN' y hy) τ hW hG f hf u a ha ε hε
  · exact WaveMoved.time_energy_sum β hβ.le I N hN' u v hv

end SigmaModel
