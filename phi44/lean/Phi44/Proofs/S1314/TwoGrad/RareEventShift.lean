module

public import Phi44.Statements.S1314.Columns
public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.Foundations.S12.Existence
import Phi44.Proofs.S1314.TwoGrad.OneStepConditional
import Phi44.Proofs.S1314.TwoGrad.PosteriorShift
import Phi44.Proofs.S1314.TwoGrad.ShiftLaws
import Phi44.Proofs.S1314.TwoGrad.ShiftResponse
import Phi44.Proofs.P1.DynExist.TorusInvariance

/-!
# Localizing the rare-event bound at any coarse block

The conditional law and corrector columns translate together.
The probability of the event is unchanged, so the estimate in
Lemma 14.3(i) applies to the weight centered at a translated site.
-/

open Filter MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.TwoGrad

private abbrev shift {L : ℕ} (a : TorusSite L) (φ : TorusField L) : TorusField L :=
  fun x => φ (x + a)

public theorem spinsLawGiven_marginal (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ) (hg : 0 < g) (j : ℕ) (hj : j ≤ M) :
    let C := depthChain b Q M mass g
    Measurable (C.spinsLawGiven j hj) ∧
      (C.extLaw (j + 1)).bind (C.spinsLawGiven j hj) = C.extLaw 0 := by
  intro C
  have hh {e e' : ℕ} (h : e = e') (K : TorusField (C.extSide e) → Measure (TorusField (C.side 0))) :
      (Measurable K ∧ (C.extLaw e).bind K = C.extLaw 0) →
      let K' (φ : TorusField (C.extSide e')) := K (castField (congrArg C.extSide h.symm) φ)
      Measurable K' ∧ (C.extLaw e').bind K' = C.extLaw 0 := by
    subst e'
    exact id
  obtain ⟨hm, _, hb⟩ := backwardLaw_marginal hD hCons b Q M mass g hg 0 (j + 1) (by omega)
  exact hh (Nat.zero_add (j + 1)) _ ⟨hm, hb⟩

private theorem torusDist_shift_zero {L : ℕ} (x p : TorusSite L) :
    torusDist x (-p) = torusDist (x + p) 0 := by
  simp only [torusDist, Pi.add_apply, Pi.neg_apply, Pi.zero_apply, cdist, sub_neg_eq_add, sub_zero, zero_sub]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [← neg_add']
  simp [add_comm]

/-- Equality of the weighted rare-event integrals under a translated
conditioning variable. All almost-everywhere column identities
pass to the posterior via its spin marginal. -/
public theorem corrector_rare_integral_shift (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (hResp : ResponseFamily.ExistsUnique.Stmt) (hBridge : CorrectorResponseBridge.Stmt)
    (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ) (hg : 0 < g) (j : ℕ) (hj : j ≤ M) :
    let C := depthChain b Q M mass g
    let μ := C.extLaw 0
    let ν := gibbsLaw (C.H j)
    (∀ n ≤ M, IsLatticeSymmetric (C.H n)) →
    ∀ (a : TorusSite (C.side j)) (E : Set (TorusField (C.side j))), MeasurableSet E →
    ∀ (c s r : ℝ), 0 < r →
    ∀ (N : TorusField (C.side 0) → TorusSite (C.side 0) → ℂ)
      (U : TorusSite (C.side 0) → TorusField (C.side 0) → TorusSite (C.side 0) → ℂ),
      IsCorrector μ mass g r N U →
      let p := levelEmbed (N := C.side 0) (b ^ j) a
      let E' := (fun (φ : TorusField (C.side j)) y => φ (y + a)) ⁻¹' E
      ν E' = ν E ∧
      (∫⁻ ψ in E, ∫⁻ φ, ∑ x, ENNReal.ofReal (Real.exp (-(2 * c * torusDist x (-p) / s))) * ‖N φ x‖ₑ ^ 2
          ∂C.spinsLawGiven j hj ψ ∂ν) =
        ∫⁻ ψ in E', ∫⁻ φ, ∑ x, ENNReal.ofReal (Real.exp (-(2 * c * torusDist x 0 / s))) * ‖N φ x‖ₑ ^ 2
          ∂C.spinsLawGiven j hj ψ ∂ν := by
  intro C μ ν hS a E hE c s r hr N U hN p E'
  let K := C.spinsLawGiven j hj
  let e := DynExist.torusShift (C.side j) a
  let l := DynExist.torusShift (C.side 0) p
  have he : ⇑e = shift a := by
    funext φ i
    exact DynExist.torusShift_apply (C.side j) a φ i
  have hl : ⇑l = shift p := by
    funext φ i
    exact DynExist.torusShift_apply (C.side 0) p φ i
  have hν : MeasurePreserving e ν ν := by
    rw [he]
    change MeasurePreserving (shift a) (gibbsLaw (C.H j)) (gibbsLaw (C.H j))
    exact gibbsLaw_shift_preserving a (C.H j) (hS j hj)
  have hE' : MeasurableSet E' := e.measurable hE
  have hE'' : e ⁻¹' E = E' := by rw [he]
  refine ⟨?_, ?_⟩
  · have hh : ν (e ⁻¹' E) = ν E := (Measure.map_apply e.measurable hE).symm.trans (congrFun (congrArg DFunLike.coe hν.map_eq) E)
    exact (congrArg (fun S : Set (TorusField (C.side j)) => ν S) hE''.symm).trans hh
  let F (φ : TorusField (C.side 0)) :=
    ∑ x, ENNReal.ofReal (Real.exp (-(2 * c * torusDist x (-p) / s))) * ‖N φ x‖ₑ ^ 2
  let G (φ : TorusField (C.side 0)) :=
    ∑ x, ENNReal.ofReal (Real.exp (-(2 * c * torusDist x 0 / s))) * ‖N φ x‖ₑ ^ 2
  have hcol : ∀ᵐ φ ∂μ, ∀ x, N (l φ) x = N φ (x + p) := by
    rw [hl]
    exact ae_all_iff.mpr fun x =>
      corrector_column_shift hResp hBridge mass g hg hr hN p x
  have hFG : F ∘ l =ᵐ[μ] G := hcol.mono fun φ hφ => by
    unfold F G
    simp only [Function.comp_apply, hφ, torusDist_shift_zero]
    exact Fintype.sum_equiv (Equiv.addRight p) _ _ (fun x => rfl)
  obtain ⟨hm, hbind⟩ := spinsLawGiven_marginal hD hCons b Q M mass g hg j hj
  have hFG' : F ∘ l =ᵐ[ν.bind K] G := by
    have hh : ν.bind K = μ := hbind
    rwa [hh]
  have hMap (ψ) : K (e ψ) = (K ψ).map l := by
    unfold K
    rw [he, hl]
    exact (spinsLawGiven_shift hD hCons b Q M mass g hg j hj hS a ψ).symm
  change (∫⁻ ψ in E, ∫⁻ φ, F φ ∂K ψ ∂ν) = ∫⁻ ψ in E', ∫⁻ φ, G φ ∂K ψ ∂ν
  rw [← lintegral_indicator hE, ← lintegral_indicator hE']
  rw [← hν.lintegral_comp_emb e.measurableEmbedding (E.indicator (fun ψ => ∫⁻ φ, F φ ∂K ψ))]
  apply lintegral_congr_ae
  filter_upwards [Measure.ae_ae_of_ae_bind (show Measurable K from hm).aemeasurable hFG'] with ψ hψ
  change E.indicator (fun ψ => ∫⁻ φ, F φ ∂K ψ) (e ψ) = E'.indicator (fun ψ => ∫⁻ φ, G φ ∂K ψ) ψ
  by_cases h : ψ ∈ E'
  · have h' : e ψ ∈ E := by rwa [← hE''] at h
    rw [Set.indicator_of_mem h', Set.indicator_of_mem h, hMap, l.measurableEmbedding.lintegral_map]
    exact lintegral_congr_ae hψ
  · have h' : e ψ ∉ E := by rwa [← hE''] at h
    rw [Set.indicator_of_notMem h', Set.indicator_of_notMem h]

end Phi44.Proofs.TwoGrad
