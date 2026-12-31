module

public import KPZ.Proofs.Foundations.Noise.Limit
public import KPZ.Defs.Noise
import KPZ.Proofs.Foundations.Noise.UniformConvergence
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Topology.Sequences

/-!
# White noise restricted to regional test functions

An orthonormal system with zeros spans the closed subspace of tests vanishing off the
region. Its series limit is jointly measurable for the regional noise sigma-algebra.
The construction applies even when the region itself is nonmeasurable.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

namespace KPZ.Foundations.Regional

variable {l : ℝ≥0∞}

/-- Tests vanishing almost everywhere off the region. -/
private def regionalSubmodule (R : Set (ℝ × Plane)) : Submodule ℝ (NoiseSpace l) where
  carrier := {h | ∀ᵐ p ∂spaceTimeMeasure l, p ∉ R → h p = 0}
  zero_mem' := (Lp.coeFn_zero ℝ 2 (spaceTimeMeasure l)).mono fun _ hz _ => hz
  add_mem' {h k} hh hk := by
    change ∀ᵐ p ∂spaceTimeMeasure l, p ∉ R → (h + k) p = 0
    filter_upwards [hh, hk, Lp.coeFn_add h k] with p hp hq he hR
    rw [he, Pi.add_apply, hp hR, hq hR, add_zero]
  smul_mem' a h hh := by
    change ∀ᵐ p ∂spaceTimeMeasure l, p ∉ R → (a • h) p = 0
    filter_upwards [hh, Lp.coeFn_smul a h] with p hp he hR
    rw [he, Pi.smul_apply, hp hR, smul_zero]

private theorem isClosed_regionalSubmodule (R : Set (ℝ × Plane)) :
    IsClosed (regionalSubmodule (l := l) R : Set (NoiseSpace l)) := by
  refine isSeqClosed_iff_isClosed.mp ?_
  intro f x hmem hlim
  obtain ⟨ns, _, hsub⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  change ∀ᵐ p ∂spaceTimeMeasure l, p ∉ R → _ at ⊢
  filter_upwards [hsub, ae_all_iff.2 hmem] with p hp hzero hR
  exact tendsto_nhds_unique hp (tendsto_const_nhds.congr fun n => (hzero (ns n) hR).symm)

/-- An orthonormal system, allowing zero entries, spanning the regional test functions. -/
structure Basis (l : ℝ≥0∞) (R : Set (ℝ × Plane)) where
  tests : ℕ → NoiseSpace l
  orthonormal : Orthonormal ℝ (fun i : {i | tests i ≠ 0} => tests i)
  vanishes (i : ℕ) : ∀ᵐ p ∂spaceTimeMeasure l, p ∉ R → tests i p = 0
  expansion (h : NoiseSpace l) (hh : ∀ᵐ p ∂spaceTimeMeasure l, p ∉ R → h p = 0) :
    HasSum (fun i => ⟪tests i, h⟫_ℝ • tests i) h

/-- Every region admits such a system, including regions with a zero test space. -/
theorem basis_nonempty (R : Set (ℝ × Plane)) : Nonempty (Basis l R) := by
  let : SigmaFinite (spaceTimeMeasure l) := by
    unfold spaceTimeMeasure
    infer_instance
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  let : SecondCountableTopology (NoiseSpace l) := Lp.SecondCountableTopology
  let H := regionalSubmodule (l := l) R
  let : CompleteSpace H := (isClosed_regionalSubmodule (l := l) R).completeSpace_coe
  obtain ⟨e, he, hd⟩ := Noise.exists_dense_orthonormal_nonzero (H := H)
  refine ⟨⟨fun i => e i, ?_, fun i => (e i).2, ?_⟩⟩
  · have hne (i : ℕ) : (e i : NoiseSpace l) ≠ 0 ↔ e i ≠ 0 := by
      exact not_congr ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    let j (i : {i | (e i : NoiseSpace l) ≠ 0}) : {i | e i ≠ 0} := ⟨i.1, (hne i.1).mp i.2⟩
    have hj : Function.Injective j := fun _ _ h => Subtype.ext (congrArg (fun k : {i | e i ≠ 0} => k.1) h)
    exact (orthonormal_iff_ite.2 fun i k => by
      simpa only [j, Submodule.coe_inner, hj.eq_iff] using
        (orthonormal_iff_ite.1 he (j i) (j k)))
  · intro h hh
    exact (Noise.hasSum_inner_smul_of_dense he hd (⟨h, hh⟩ : H)).mapL H.subtypeL

variable {R S : Set (ℝ × Plane)} {Ω : Type*} {ξ : NoiseSpace l → Ω → ℝ}

/-- Enlarging the region enlarges the noise sigma-algebra. -/
theorem noiseSigma_mono (hRS : R ⊆ S) : noiseSigma ξ R ≤ noiseSigma ξ S := by
  refine iSup₂_le fun h hh => le_iSup₂_of_le h (hh.mono fun _ hp hS => hp (fun hR => hS (hRS hR))) le_rfl

/-- Regional noise events are measurable for the ambient sigma-algebra. -/
theorem noiseSigma_le [mΩ : MeasurableSpace Ω] {P : Measure Ω} (hξ : IsWhiteNoise l ξ P) : noiseSigma ξ R ≤ mΩ :=
  iSup₂_le fun h _ => (Noise.measurable_eval hξ h).comap_le

/-- The regional series evaluated at a test function and sample point. -/
noncomputable def Basis.series (E : Basis l R) (ξ : NoiseSpace l → Ω → ℝ) :
    NoiseSpace l → Ω → ℝ :=
  Noise.seriesVersion E.tests (ξ ∘ E.tests)

/-- Joint measurability using the regional sigma-algebra on the samples. -/
theorem Basis.measurable_series (E : Basis l R) :
    Measurable[(inferInstance : MeasurableSpace (NoiseSpace l)).prod (noiseSigma ξ R)]
      (Function.uncurry (E.series ξ)) := by
  let : MeasurableSpace Ω := noiseSigma ξ R
  apply Noise.measurable_seriesVersion
  intro i
  exact measurable_iff_comap_le.2 (le_iSup₂ (f := fun h _ => MeasurableSpace.comap (ξ h) inferInstance)
    (E.tests i) (E.vanishes i))

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- At each supported test, the regional series is a version of the original evaluation. -/
theorem Basis.series_ae_eq (E : Basis l R) (hξ : IsWhiteNoise l ξ P)
    {h : NoiseSpace l} (hh : ∀ᵐ p ∂spaceTimeMeasure l, p ∉ R → h p = 0) :
    E.series ξ h =ᵐ[P] ξ h :=
  Noise.seriesVersion_ae_eq_of_hasSum hξ
    (Noise.orthogonal_of_orthonormal_nonzero E.orthonormal) (E.expansion h hh)

/-- The regional series is almost surely continuous along each smooth finite-dimensional family. -/
theorem Basis.ae_continuous_series (E : Basis l R) (hξ : IsWhiteNoise l ξ P)
    {n : ℕ} {g : (Fin n → ℝ) → NoiseSpace l} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ∀ᵐ ω ∂P, Continuous fun x => E.series ξ (g x) ω := by
  filter_upwards [Noise.ae_tendstoLocallyUniformly_seriesPartial hξ E.orthonormal hg] with ω hω
  apply hω.continuous
  have hcont (N : ℕ) : Continuous fun x => Noise.seriesPartial E.tests (ξ ∘ E.tests) N (g x) ω := by
    unfold Noise.seriesPartial
    exact continuous_finsetSum _ fun i _ =>
      ((innerSL ℝ (E.tests i)).continuous.comp hg.continuous).mul continuous_const
  exact (Eventually.of_forall hcont).frequently

end KPZ.Foundations.Regional
