module

public import Phi44.Proofs.S12.Spectral.Response
public import Phi44.Proofs.S12.Spectral.Resolvent
public import Phi44.Proofs.S12.Exist.Sector
import Phi44.Proofs.S12.Exist.IntegrationByParts
import Phi44.Proofs.S12.Exist.GibbsData

/-! The closed centered-gradient form of the torus momentum sector (paper line 4103).
Integration by parts makes subtracting the mean gradient a bounded change of graph coordinates. -/

public noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace ContDiff ComplexConjugate

namespace Phi44.Proofs.S12Spectral

open S12Exist

variable {L : ℕ} [NeZero L]

abbrev TorusFormCoordinates (μ : Measure (TorusField L)) :=
  FormCoordinates (ScalarL2 μ) (GradientL2 μ)

private def waveComplement {H : TorusField L → ℝ} (hd : HasGibbsDensity H) (k : TorusSite L) :
    Submodule ℂ (ScalarL2 (gibbsLaw H)) :=
  sector hd k ⊓ (innerSL ℂ (scalar (gibbsLaw H) (wave k))).ker

private theorem waveComplement_closed {H : TorusField L → ℝ} (hd : HasGibbsDensity H)
    (k : TorusSite L) : IsClosed (waveComplement hd k : Set (ScalarL2 (gibbsLaw H))) :=
  (sector_isClosed hd k).inter (ContinuousLinearMap.isClosed_ker _)

private def scoreMeanCoord {H : TorusField L → ℝ} [IsFiniteMeasure (gibbsLaw H)]
    (i : TorusSite L) : ScalarL2 (gibbsLaw H) →L[ℂ] ScalarL2 (gibbsLaw H) :=
  (Lp.constL 2 (gibbsLaw H) ℂ).comp (innerSL ℂ (scalar (gibbsLaw H) fun φ => (sitePartial i H φ : ℂ)))

private def uncenter {H : TorusField L → ℝ} [IsFiniteMeasure (gibbsLaw H)] :
    TorusFormCoordinates (gibbsLaw H) →L[ℂ] GraphAmbient (gibbsLaw H) where
  toLinearMap :=
    { toFun := fun u => WithLp.toLp 2 fun
        | none => u.ofLp.1
        | some i => u.ofLp.2 i + scoreMeanCoord i u.ofLp.1
      map_add' := by
        intro u v
        ext i : 1
        cases i with
        | none => rfl
        | some i =>
          change (u.ofLp.2 i + v.ofLp.2 i) + scoreMeanCoord i (u.ofLp.1 + v.ofLp.1) =
            (u.ofLp.2 i + scoreMeanCoord i u.ofLp.1) + (v.ofLp.2 i + scoreMeanCoord i v.ofLp.1)
          rw [map_add]
          abel
      map_smul' := by
        intro c u
        ext i : 1
        cases i with
        | none => rfl
        | some i =>
          change c • u.ofLp.2 i + scoreMeanCoord i (c • u.ofLp.1) =
            c • (u.ofLp.2 i + scoreMeanCoord i u.ofLp.1)
          rw [map_smul, smul_add] }
  cont := by
    refine (PiLp.continuous_toLp 2 (fun _ : Option (TorusSite L) => ScalarL2 (gibbsLaw H))).comp ?_
    apply continuous_pi
    intro i
    cases i with
    | none => exact (WithLp.fstL 2 ℂ _ _).continuous
    | some i =>
      exact ((PiLp.continuous_apply 2 _ i).comp (WithLp.sndL 2 ℂ _ _).continuous).add
        ((scoreMeanCoord i).continuous.comp (WithLp.fstL 2 ℂ _ _).continuous)

private theorem uncenter_none {H : TorusField L → ℝ} [IsFiniteMeasure (gibbsLaw H)]
    (u : TorusFormCoordinates (gibbsLaw H)) : uncenter u none = u.ofLp.1 := rfl

private theorem uncenter_some {H : TorusField L → ℝ} [IsFiniteMeasure (gibbsLaw H)]
    (u : TorusFormCoordinates (gibbsLaw H)) (i : TorusSite L) :
    uncenter u (some i) = u.ofLp.2 i + scoreMeanCoord i u.ofLp.1 := rfl

/-- The subspace of a value in the sector orthogonal to the wave and its centered gradient. -/
def torusCenteredGraph {H : TorusField L → ℝ} (hc : Continuous H) (hd : HasGibbsDensity H)
    (k : TorusSite L) : Submodule ℂ (TorusFormCoordinates (gibbsLaw H)) :=
  let : IsProbabilityMeasure (gibbsLaw H) := hd.isProbabilityMeasure
  (sobolevGraph hc 1).comap uncenter.toLinearMap ⊓
    (waveComplement hd k).comap (WithLp.fstL 2 ℂ _ _).toLinearMap

theorem torusCenteredGraph_closed {H : TorusField L → ℝ} (hc : Continuous H)
    (hd : HasGibbsDensity H) (k : TorusSite L) :
    IsClosed (torusCenteredGraph hc hd k : Set (TorusFormCoordinates (gibbsLaw H))) := by
  let : IsProbabilityMeasure (gibbsLaw H) := hd.isProbabilityMeasure
  exact ((sobolevGraph_isClosed hc 1).preimage uncenter.continuous).inter
    ((waveComplement_closed hd k).preimage (WithLp.fstL 2 ℂ _ _).continuous)

private theorem scoreMeanConst {H : TorusField L → ℝ} (hs : ContDiff ℝ ∞ H)
    (hd : HasGibbsDensity H) [IsFiniteMeasure (gibbsLaw H)]
    (hscore : ∀ i, MemLp (sitePartial i H) 2 (gibbsLaw H))
    {f : TorusField L → ℂ} {G : TorusField L → TorusSite L → ℂ}
    (hf : IsWeakGrad (gibbsLaw H) f G) (i : TorusSite L) :
    scoreMeanCoord i (scalar (gibbsLaw H) f) =
      grad (gibbsLaw H) (fun _ => meanField (gibbsLaw H) G) i := by
  have hS : MemLp (fun φ => (sitePartial i H φ : ℂ)) 2 (gibbsLaw H) :=
    Complex.ofRealCLM.comp_memLp' (hscore i)
  change Lp.const 2 (gibbsLaw H) (⟪scalar (gibbsLaw H) (fun φ => (sitePartial i H φ : ℂ)),
    scalar (gibbsLaw H) f⟫_ℂ) = _
  rw [← pairing hS hf.1, ← meanGradient_eq_score hs hd hf i (hscore i),
    grad_apply (fun j => memLp_const (meanField (gibbsLaw H) G j)), MemLp.toLp_const]

theorem torusCenteredGraph_mem {H : TorusField L → ℝ} (hs : ContDiff ℝ ∞ H)
    (hd : HasGibbsDensity H) (hscore : ∀ i, MemLp (sitePartial i H) 2 (gibbsLaw H)) (k : TorusSite L)
    {f : TorusField L → ℂ} {G : TorusField L → TorusSite L → ℂ}
    (hf : IsWeakGrad (gibbsLaw H) f G) (hsector : InSector (gibbsLaw H) k f)
    (hperp : ⟪scalar (gibbsLaw H) (wave k), scalar (gibbsLaw H) f⟫_ℂ = 0) :
    let μ := gibbsLaw H
    (WithLp.toLp 2 (scalar μ f, grad μ G - grad μ (fun _ => meanField μ G)) :
      TorusFormCoordinates μ) ∈ torusCenteredGraph hs.continuous hd k := by
  intro μ
  let : IsProbabilityMeasure μ := hd.isProbabilityMeasure
  let u := (WithLp.toLp 2 (scalar μ f, grad μ G - grad μ (fun _ => meanField μ G)) :
    TorusFormCoordinates μ)
  have he : uncenter u = graphVector 1 hf.1 hf.2.1 := by
    ext i : 1
    cases i with
    | none => rw [uncenter_none, graphVector_none, one_smul]
              exact scalar_eq hf.1
    | some i =>
      rw [uncenter_some, graphVector_some]
      change (grad μ G i - grad μ (fun _ => meanField μ G) i) + scoreMeanCoord i (scalar μ f) = _
      rw [scoreMeanConst hs hd hscore hf, sub_add_cancel, grad_apply hf.2.1]
  refine ⟨?_, ?_, ?_⟩
  · change uncenter u ∈ sobolevGraph hs.continuous 1
    rw [he]
    exact graphVector_mem hs.continuous hd one_ne_zero hf
  · exact (mem_sector hd k _).mpr ((inSector_congr hd (scalar_eq hf.1 ▸ hf.1.coeFn_toLp)).mpr hsector)
  · exact hperp

/-- Recover a weak gradient from each test in the closed centered graph. -/
theorem torusCenteredGraph_test {H : TorusField L → ℝ} (hs : ContDiff ℝ ∞ H)
    (hd : HasGibbsDensity H) (hscore : ∀ i, MemLp (sitePartial i H) 2 (gibbsLaw H)) (k : TorusSite L)
    {u : TorusFormCoordinates (gibbsLaw H)} (hu : u ∈ torusCenteredGraph hs.continuous hd k) :
    let μ := gibbsLaw H
    ∃ (f : TorusField L → ℂ) (G : TorusField L → TorusSite L → ℂ), IsWeakGrad μ f G ∧
      InSector μ k f ∧ ⟪scalar μ (wave k), scalar μ f⟫_ℂ = 0 ∧
      u = WithLp.toLp 2 (scalar μ f, grad μ G - grad μ (fun _ => meanField μ G)) := by
  intro μ
  let : IsProbabilityMeasure μ := hd.isProbabilityMeasure
  have hv : uncenter u ∈ sobolevGraph hs.continuous 1 := hu.1
  let f : TorusField L → ℂ := u.ofLp.1
  let G (φ : TorusField L) (i : TorusSite L) := uncenter u (some i) φ
  have hf := (mem_sobolevGraph_iff hs.continuous hd (1 : ℂ) (uncenter u)).mp hv
  rw [uncenter_none, inv_one, one_smul] at hf
  have hval : scalar μ f = u.ofLp.1 := by
    rw [scalar_eq (Lp.memLp u.ofLp.1), Lp.toLp_coeFn]
  refine ⟨f, G, hf, (mem_sector hd k _).mp hu.2.1, ?_, ?_⟩
  · rw [hval]
    exact hu.2.2
  · apply WithLp.ofLp_injective
    refine Prod.ext hval.symm ?_
    ext i : 1
    change u.ofLp.2 i = grad μ G i - grad μ (fun _ => meanField μ G) i
    have hg : grad μ G i = uncenter u (some i) := by
      rw [grad_apply (fun j => Lp.memLp (uncenter u (some j))), Lp.toLp_coeFn]
    rw [hg, uncenter_some, ← scoreMeanConst hs hd hscore hf, hval, add_sub_cancel_right]

end Phi44.Proofs.S12Spectral
