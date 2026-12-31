module

public import KPZ.Statements.Foundations.NoiseCalculus
public import KPZ.Proofs.Foundations.Noise.Limit
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Measurable endpoint derivatives

Directional derivatives are represented by limits of countably many difference
quotients. On smooth samples these limits give the usual derivatives, with the
first direction of the list acting on the derivative for its tail.
-/

public noncomputable section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace KPZ.Foundations.KernelProof

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An iterated coordinate derivative along a list of coordinate indices. -/
@[expose] def coordinateDeriv : List (Fin N) → ((Fin N → ℝ) → E) → (Fin N → ℝ) → E
  | [], f => f
  | i :: α, f => fun z => fderiv ℝ (coordinateDeriv α f) z (Pi.single i 1)

/-- Coordinate derivatives preserve smoothness. -/
theorem contDiff_coordinateDeriv (α : List (Fin N)) {f : (Fin N → ℝ) → E}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) : ContDiff ℝ (⊤ : ℕ∞) (coordinateDeriv α f) := by
  induction α with
  | nil => exact hf
  | cons i α ih =>
    exact (ih.fderiv_right (by simp)).clm_apply contDiff_const

/-- Coordinate derivatives are evaluations of the corresponding multilinear derivative. -/
theorem coordinateDeriv_eq_iteratedFDeriv (α : List (Fin N)) {f : (Fin N → ℝ) → E}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (z : Fin N → ℝ) :
    coordinateDeriv α f z =
      iteratedFDeriv ℝ α.length f z (fun k => Pi.single (α.get k) 1) := by
  induction α generalizing z with
  | nil => simp only [coordinateDeriv, List.length_nil, iteratedFDeriv_zero_apply]
  | cons i α ih =>
    simp only [coordinateDeriv, List.length_cons]
    rw [show coordinateDeriv α f = fun z =>
      iteratedFDeriv ℝ α.length f z (fun k => Pi.single (α.get k) 1) from funext ih]
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ α.length f) z :=
      (ContDiff.differentiable_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top _)
        hf).differentiableAt
    rw [hd.iteratedFDeriv_succ_apply_left']
    rfl

/-- The derivative of a measurable real field, computed along a fixed sequence of steps. -/
@[expose] def measurableCoordinateDeriv {B : Type*} (i : Fin N)
    (F : (Fin N → ℝ) × B → ℝ) (q : (Fin N → ℝ) × B) : ℝ :=
  Noise.sequenceLimit fun n =>
    ((n : ℝ) + 1) * (F (q.1 + ((n : ℝ) + 1)⁻¹ • Pi.single i 1, q.2) - F q)

/-- The difference-quotient construction is jointly measurable. -/
theorem measurable_measurableCoordinateDeriv {B : Type*} [MeasurableSpace B] (i : Fin N)
    {F : (Fin N → ℝ) × B → ℝ} (hF : Measurable F) :
    Measurable (measurableCoordinateDeriv i F) := by
  apply Noise.measurable_sequenceLimit
  intro n
  exact ((hF.comp ((measurable_fst.add_const _).prodMk measurable_snd)).sub hF).const_mul _

/-- A smooth section identifies the measurable derivative with its Fréchet derivative. -/
theorem measurableCoordinateDeriv_eq {B : Type*} (i : Fin N) {F : (Fin N → ℝ) × B → ℝ}
    (b : B) (z : Fin N → ℝ) (hF : DifferentiableAt ℝ (fun x => F (x, b)) z) :
    measurableCoordinateDeriv i F (z, b) = fderiv ℝ (fun x => F (x, b)) z (Pi.single i 1) := by
  let e : Fin N → ℝ := Pi.single i 1
  let r (n : ℕ) := ((n : ℝ) + 1)⁻¹
  have hr : Tendsto r atTop (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
    · exact tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    · exact (inv_pos.mpr (by positivity : 0 < (n : ℝ) + 1)).ne'
  have hl : HasDerivAt (fun t : ℝ => z + t • e) e 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add z
  have hd := hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
  have ht := hd.tendsto_slope_zero.comp hr
  apply Noise.sequenceLimit_eq
  simpa only [Function.comp_def, r, e, inv_inv, zero_smul, zero_add, add_zero, smul_eq_mul] using ht

/-- Evaluate the iterated profile derivatives by repeatedly using regularity of the noise. -/
theorem ae_coordinateDeriv_noise {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsRegularWhiteNoise l ξ P) (h : RegularDeriv.Stmt)
    {g : (Fin N → ℝ) → NoiseSpace l} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ∀ᵐ ω ∂P, ∀ α z,
      coordinateDeriv α (fun x => ξ (g x) ω) z = ξ (coordinateDeriv α g z) ω := by
  have hfamily : ∀ᵐ ω ∂P, ∀ α : List (Fin N), ∀ z e,
      fderiv ℝ (fun x => ξ (coordinateDeriv α g x) ω) z e =
        ξ (fderiv ℝ (coordinateDeriv α g) z e) ω := ae_all_iff.2 fun α =>
    (h l Ω P ξ hξ N _ (contDiff_coordinateDeriv α hg)).mono fun _ hω => hω.2
  filter_upwards [hfamily] with ω hω α
  induction α with
  | nil => intro z; rfl
  | cons i α ih =>
    intro z
    simp only [coordinateDeriv]
    rw [show coordinateDeriv α (fun x => ξ (g x) ω) =
      fun x => ξ (coordinateDeriv α g x) ω from funext ih]
    exact hω α z (Pi.single i 1)

end KPZ.Foundations.KernelProof
