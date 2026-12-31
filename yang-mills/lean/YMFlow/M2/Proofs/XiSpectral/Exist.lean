module

public import YMFlow.M2.Proofs.XiSpectral.Alg
public import YMFlow.M2.Statements.Main
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Analysis.Normed.Module.Completion

/-!
# x.xispectral, step 3: a realisation of the transfer operator exists

`V` is `𝒜_c` with the semi-inner product `B` (05:278); `E` is its completion; `T` is the extension of
the shift, a contraction by `B_theta_le`; `ι Ψ` is the class of `Ψ` for `Ψ ∈ 𝒜_c` and `0` otherwise.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace YMFlow.M2.Proofs.XiSpectral

open YMFlow

variable {N : ℕ} {μ : ProbabilityMeasure (Field ℤ (SU N))}

/-- The space `𝒜_c` carrying the form `B` of `μ`, a type synonym of `algA N`. -/
def V (μ : ProbabilityMeasure (Field ℤ (SU N))) (_hP : Murp.Props μ) : Type := ↥(algA N)

variable (hP : Murp.Props μ)

instance : AddCommGroup (V μ hP) := inferInstanceAs (AddCommGroup ↥(algA N))

instance : Module ℝ (V μ hP) := inferInstanceAs (Module ℝ ↥(algA N))

/-- The function of an element of `V`. -/
def vval (x : V μ hP) : Field ℤ (SU N) → ℝ := Subtype.val (p := fun F => F ∈ algA N) x

theorem vval_mem (x : V μ hP) : vval hP x ∈ positiveAlgebra N :=
  Subtype.prop (p := fun F => F ∈ algA N) x

/-- The element of `V` given by `Ψ ∈ 𝒜_c`. -/
def toV {Ψ : Field ℤ (SU N) → ℝ} (h : Ψ ∈ positiveAlgebra N) : V μ hP :=
  (⟨Ψ, h⟩ : ↥(algA N))

/-- The semi-inner product `B` on `V`. -/
@[reducible] def core : PreInnerProductSpace.Core ℝ (V μ hP) where
  inner x y := Murp.B μ (vval hP x) (vval hP y)
  conj_inner_symm x y := by
    rw [conj_trivial]
    exact (hP.2.1 _ (vval_mem hP y) _ (vval_mem hP x)).1
  re_inner_nonneg x := by
    rw [RCLike.re_to_real]
    exact (hP.2.2.2 _ (vval_mem hP x)).1
  add_left x y z := (hP.2.2.1 _ (vval_mem hP x) _ (vval_mem hP y) _ (vval_mem hP z) 0).1
  smul_left x y r := by
    rw [conj_trivial]
    exact (hP.2.2.1 _ (vval_mem hP x) _ (vval_mem hP x) _ (vval_mem hP y) r).2.1

instance instSeminormedV : SeminormedAddCommGroup (V μ hP) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (c := core hP)

instance instInnerV : InnerProductSpace ℝ (V μ hP) := InnerProductSpace.ofCore (core hP)

theorem inner_V (x y : V μ hP) : inner ℝ x y = Murp.B μ (vval hP x) (vval hP y) := rfl

/-- The shift on `V`. -/
def thetaV : V μ hP →ₗ[ℝ] V μ hP where
  toFun x := toV hP (mem_theta (vval_mem hP x))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem norm_thetaV_le (x : V μ hP) : ‖thetaV hP x‖ ≤ 1 * ‖x‖ := by
  rw [one_mul]
  have h : ‖thetaV hP x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_V, inner_V]
    exact B_theta_le hP (vval_mem hP x)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

/-- The shift on `V` as a continuous linear map. -/
def thetaCLM : V μ hP →L[ℝ] V μ hP := (thetaV hP).mkContinuous 1 (norm_thetaV_le hP)

/-- The transfer operator on the completion. -/
def transferT : UniformSpace.Completion (V μ hP) →L[ℝ] UniformSpace.Completion (V μ hP) :=
  ((UniformSpace.Completion.toComplL).comp (thetaCLM hP)).extend
    (UniformSpace.Completion.toComplL)

theorem transferT_coe (x : V μ hP) :
    transferT hP (x : UniformSpace.Completion (V μ hP)) =
      ((thetaV hP x : V μ hP) : UniformSpace.Completion (V μ hP)) := by
  have hd : DenseRange (UniformSpace.Completion.toComplL :
      V μ hP →L[ℝ] UniformSpace.Completion (V μ hP)) := by
    rw [UniformSpace.Completion.coe_toComplL]; exact UniformSpace.Completion.denseRange_coe
  have hu : IsUniformInducing (UniformSpace.Completion.toComplL :
      V μ hP →L[ℝ] UniformSpace.Completion (V μ hP)) := by
    rw [UniformSpace.Completion.coe_toComplL]; exact UniformSpace.Completion.isUniformInducing_coe _
  have := ContinuousLinearMap.extend_eq
    ((UniformSpace.Completion.toComplL).comp (thetaCLM hP)) hd hu x
  unfold transferT
  simpa [thetaCLM] using this

open Classical in
/-- The map `ι`. -/
def iotaV (Ψ : Field ℤ (SU N) → ℝ) : UniformSpace.Completion (V μ hP) :=
  if h : Ψ ∈ positiveAlgebra N then ((toV hP h : V μ hP) : UniformSpace.Completion (V μ hP))
  else 0

theorem iotaV_of_mem {Ψ : Field ℤ (SU N) → ℝ} (h : Ψ ∈ positiveAlgebra N) :
    iotaV hP Ψ = ((toV hP h : V μ hP) : UniformSpace.Completion (V μ hP)) := by
  simp [iotaV, h]

include hP in
/-- **A realisation exists.** -/
theorem exists_realisation :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E) (_ : CompleteSpace E)
      (ι : (Field ℤ (SU N) → ℝ) → E) (T : E →L[ℝ] E), M2.IsTransferRealisation μ ι T := by
  refine ⟨UniformSpace.Completion (V μ hP), inferInstance, inferInstance, inferInstance,
    iotaV hP, transferT hP, ?_, ?_, ?_⟩
  · intro Ψ hΨ Ψ' hΨ' c
    refine ⟨?_, ?_, ?_⟩
    · rw [iotaV_of_mem hP hΨ, iotaV_of_mem hP hΨ', iotaV_of_mem hP (mem_add hΨ hΨ'),
        ← UniformSpace.Completion.coe_add]
      rfl
    · rw [iotaV_of_mem hP hΨ, iotaV_of_mem hP (mem_smul hΨ c),
        ← UniformSpace.Completion.coe_smul]
      rfl
    · rw [iotaV_of_mem hP hΨ, iotaV_of_mem hP hΨ', UniformSpace.Completion.inner_coe]
      rfl
  · have himg : iotaV hP '' positiveAlgebra N =
        Set.range ((↑) : V μ hP → UniformSpace.Completion (V μ hP)) := by
      ext z
      constructor
      · rintro ⟨Ψ, hΨ, rfl⟩
        exact ⟨toV hP hΨ, (iotaV_of_mem hP hΨ).symm⟩
      · rintro ⟨x, rfl⟩
        exact ⟨vval hP x, vval_mem hP x, iotaV_of_mem hP (vval_mem hP x)⟩
    rw [himg]
    exact UniformSpace.Completion.denseRange_coe
  · intro Ψ hΨ
    rw [iotaV_of_mem hP hΨ, iotaV_of_mem hP (mem_theta hΨ), transferT_coe]
    rfl

end YMFlow.M2.Proofs.XiSpectral
