module

public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.Foundations.S12.Existence
import Phi44.Proofs.S12.Step.LastScore
import Phi44.Proofs.S12.Step.PosteriorGradient
import Phi44.Proofs.S12.Step.PosteriorSmooth
import Phi44.Proofs.S1314.TwoGrad.OneStepConditional
import Phi44.Proofs.S1314.Cubic.SourceReplacement
import Phi44.Proofs.S1314.TwoGrad.BackwardNorm

/-! The differentiability and the square-integrable rows of the spin
prediction needed to subtract (e.testedR) in Step 3. -/

public section

open MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.S12Step

open TwoGrad

private theorem native_law {L N : ℕ} [NeZero L] [NeZero N] {Y : Type*} [MeasurableSpace Y]
    (e : L = N) (ν : Measure Y) (K : Y → Measure (TorusField N)) (H : TorusField L → ℝ)
    (hH : HasGibbsDensity H)
    (hm : Measurable (fun ψ => (K ψ).map (castField e.symm)))
    (hb : ν.bind (fun ψ => (K ψ).map (castField e.symm)) = gibbsLaw H) :
    HasGibbsDensity (transportEnergy e H) ∧ Measurable K ∧
      ν.bind K = gibbsLaw (transportEnergy e H) := by
  subst N
  have he (ψ : Y) : Measure.map (castField (rfl : L = L)) (K ψ) = K ψ := Measure.map_id
  simp_rw [he] at hm hb
  exact ⟨hH, hm, hb⟩

private theorem native_memLp {L N : ℕ} [NeZero L] [NeZero N]
    (e : L = N) (H : TorusField L → ℝ) (F : TorusField L → ℂ)
    (hF : MemLp F 2 (gibbsLaw H)) : MemLp (transportFun e F) 2 (gibbsLaw (transportEnergy e H)) := by
  subst N
  exact hF

private theorem native_probability {L N : ℕ} (e : L = N) (μ : Measure (TorusField N))
    (h : IsProbabilityMeasure (μ.map (castField e.symm))) : IsProbabilityMeasure μ := by
  subst N
  rwa [show μ.map (castField (rfl : L = L)) = μ from Measure.map_id] at h

theorem spinsTo_gradient (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (hDom : ChainDomination.Stmt) {b Q M : ℕ} [NeZero b] [NeZero Q]
    {mass g : ℝ} (hg : 0 < g) (n : ℕ) (hn : n < M) :
    let C := depthChain b Q M mass g
    ∀ A : ℝ≥0∞, A < ∞ →
    (∀ F G, IsWeakGrad (C.extLaw (n + 1)) F G → ∀ ψ,
      C.condVarUp (n + 1) 1 (by change n + 1 + 1 ≤ M + 1; omega) F ψ ≤
        A * C.condSqUp (n + 1) 1 (by change n + 1 + 1 ≤ M + 1; omega) (fun φ => ∑ x, ‖G φ x‖ₑ ^ 2) ψ) →
    (∀ i : TorusSite (C.side n), MemLp (fun φ => (φ i : ℂ)) 2 (C.extLaw (n + 1))) →
    ∀ F : TorusField (C.side 0) → ℂ, MemLp F 2 (C.extLaw 0) →
      let P := C.spinsTo (n + 1) (by change n + 1 ≤ M; omega) F
      Differentiable ℝ P ∧ ∀ i, MemLp (fun ψ => classicalGrad P ψ i) 2 (C.extLaw (n + 1 + 1)) := by
  intro C A hA hVar hsites F hF P
  let H := flowEnergy b Q M mass g n
  let ν := C.extLaw (n + 1 + 1)
  let e := levelSide_succ Q b M n (show n < M from hn)
  let K := conditionalLaw b (C.stepEnergy n hn)
  let : IsProbabilityMeasure (C.extLaw (n + 1)) := ((hD b Q M mass g hg).2.2.1 n hn.le).isProbabilityMeasure
  have hH : HasGibbsDensity H := (hD b Q M mass g hg).2.2.1 n hn.le
  obtain ⟨hm, hb⟩ := backward_step_marginal hCons b Q M mass g hg (n + 1) (by omega)
  have he : C.stepEnergy n hn = transportEnergy e H := by
    have aux {L N : ℕ} (e : L = N) (H : TorusField L → ℝ) :
        (fun φ => H (castField e.symm φ)) = transportEnergy e H := by subst N; rfl
    exact aux e H
  have hp (ψ : TorusField (C.side (n + 1))) :
      IsProbabilityMeasure (C.stepLaw (n + 1) (by change n + 1 ≤ M; omega) ψ) := by
    have h := (hDom b Q M mass g hg (n + 1) 0 (by omega) ψ).1
    change IsProbabilityMeasure ((C.stepLaw (n + 1) (by change n + 1 ≤ M; omega) ψ).bind (fun x => Measure.dirac x)) at h
    rwa [Measure.bind_dirac] at h
  have hdom (ψ : TorusField (C.side (n + 1))) :
      ∃ B < ∞, C.stepLaw (n + 1) (by change n + 1 ≤ M; omega) ψ ≤ B • C.extLaw (n + 1) := by
    have h := (hDom b Q M mass g hg (n + 1) 0 (by omega) ψ).2
    change ∃ B < ∞, (C.stepLaw (n + 1) (by change n + 1 ≤ M; omega) ψ).bind (fun x => Measure.dirac x) ≤
      B • C.extLaw (n + 1) at h
    rwa [Measure.bind_dirac] at h
  obtain ⟨hN, hK, hMarg⟩ := native_law e ν K H hH hm hb
  have hN' : HasGibbsDensity (C.stepEnergy n hn) := he.symm ▸ hN
  have hMarg' : ν.bind K = gibbsLaw (C.stepEnergy n hn) := he.symm ▸ hMarg
  have hKp (ψ) : IsProbabilityMeasure (K ψ) := native_probability e _ (hp ψ)
  let U := predict b Q M mass g F n
  have hU : MemLp U 2 (C.extLaw (n + 1)) := by
    have hu := (condExpUp_memLp hD hCons b Q M mass g hg 0 (n + 1) (by omega) F hF).1
    have aux {d r : ℕ} (he : d = r) (V : TorusField (C.extSide d) → ℂ)
        (hV : MemLp V 2 (C.extLaw d)) :
        MemLp (fun ψ => V (castField (congrArg C.extSide he.symm) ψ)) 2 (C.extLaw r) := by
      subst r
      exact hV
    have hU' : MemLp (C.spinsTo n hn.le F) 2 (C.extLaw (n + 1)) :=
      aux (Nat.zero_add (n + 1)) _ hu
    have heU : C.spinsTo n hn.le F = U := (cubic_predict_eq_spinsTo b Q M mass g F n hn.le).symm
    exact heU ▸ hU'
  let V := transportFun e U
  have hV : MemLp V 2 (gibbsLaw (C.stepEnergy n hn)) := he.symm ▸ native_memLp e H U hU
  have hEq : P = fun ψ => ∫ φ, V φ ∂K ψ := by
    change C.spinsTo (n + 1) (by change n + 1 ≤ M; omega) F = _
    rw [← cubic_predict_eq_spinsTo b Q M mass g F (n + 1) (by omega)]
    have he' : stepEnergy b Q M mass g n = C.stepEnergy n hn := (stepEnergy_eq b Q M mass g n (by omega)).trans he.symm
    simp only [predict, dite_eq_left (show n + 1 ≤ M by omega), he']
    rfl
  let hfinite : IsFiniteMeasure (gibbsLaw (C.stepEnergy n hn)) :=
    ⟨by rw [hN'.isProbabilityMeasure.measure_univ]; exact ENNReal.one_lt_top⟩
  rw [hEq]
  have hVin : Integrable V (gibbsLaw (C.stepEnergy n hn)) :=
    MemLp.integrable (μ := gibbsLaw (C.stepEnergy n hn)) (f := V) (by norm_num) hV
  refine ⟨(conditional_mean_differentiable hN' hVin).1, fun i => ?_⟩
  obtain ⟨B, hB, hS⟩ := last_score_variance C n hn hsites hp hdom A hA hVar i
  exact conditional_grad_memLp hN' hK hMarg' hKp hV i hB (ae_of_all _ hS)

theorem spinsTo_gradient_of_positive (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (hDom : ChainDomination.Stmt) {b Q M : ℕ} [NeZero b] [NeZero Q]
    {mass g : ℝ} (hg : 0 < g) (j : ℕ) (hj : j ≤ M) (hj₀ : 0 < j) :
    let C := depthChain b Q M mass g
    (∀ n (_ : n < M), ∃ A : ℝ≥0∞, A < ∞ ∧
      (∀ F G, IsWeakGrad (C.extLaw (n + 1)) F G → ∀ ψ,
        C.condVarUp (n + 1) 1 (by change n + 1 + 1 ≤ M + 1; omega) F ψ ≤
          A * C.condSqUp (n + 1) 1 (by change n + 1 + 1 ≤ M + 1; omega)
            (fun φ => ∑ x, ‖G φ x‖ₑ ^ 2) ψ) ∧
      (∀ i : TorusSite (C.side n), MemLp (fun φ => (φ i : ℂ)) 2 (C.extLaw (n + 1)))) →
    ∀ F : TorusField (C.side 0) → ℂ, MemLp F 2 (C.extLaw 0) →
      let P := C.spinsTo j hj F
      Differentiable ℝ P ∧ ∀ i, MemLp (fun ψ => classicalGrad P ψ i) 2 (C.extLaw (j + 1)) := by
  intro C h F hF
  cases j with
  | zero => omega
  | succ n =>
    have hn : n < M := by omega
    obtain ⟨A, hA, hVar, hsites⟩ := h n hn
    exact spinsTo_gradient hD hCons hDom hg n hn A hA hVar hsites F hF

end Phi44.Proofs.S12Step
