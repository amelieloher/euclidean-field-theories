module

public import Phi44.Defs.S12.Setup
import Phi44.Proofs.S12.Step.LinearScore

/-! The one-step transfer variance bound applied to the linear observation score. -/

public section

open MeasureTheory
open scoped ENNReal Matrix

namespace Phi44.Proofs.S12Step

private theorem cast_linear_grad {L N : ℕ} [NeZero L] [NeZero N] (he : L = N)
    {μ : Measure (TorusField L)} [IsFiniteMeasure μ]
    (hμ : ∀ i : TorusSite L, MemLp (fun φ => (φ i : ℂ)) 2 μ) (a : TorusSite N → ℝ) :
    IsWeakGrad μ (fun φ => ∑ i, (a i : ℂ) * (castField he φ i : ℂ))
      (fun _ i => (a (castSite he i) : ℂ)) := by
  subst N
  exact weakGrad_linear_score hμ a

theorem last_score_variance (C : ObservationChain) (n : ℕ) (hn : n < C.M)
    [hfin : IsFiniteMeasure (C.extLaw (n + 1))]
    (hμ : ∀ i : TorusSite (C.side n), MemLp (fun φ => (φ i : ℂ)) 2 (C.extLaw (n + 1)))
    (hp : ∀ ψ, IsProbabilityMeasure (C.stepLaw (n + 1) (by omega) ψ))
    (hdom : ∀ ψ, ∃ A : ℝ≥0∞, A < ∞ ∧ C.stepLaw (n + 1) (by omega) ψ ≤ A • C.extLaw (n + 1))
    (A : ℝ≥0∞) (hA : A < ∞)
    (hVar : ∀ F G, IsWeakGrad (C.extLaw (n + 1)) F G → ∀ ψ,
      C.condVarUp (n + 1) 1 (by omega) F ψ ≤
        A * C.condSqUp (n + 1) 1 (by omega) (fun φ => ∑ x, ‖G φ x‖ₑ ^ 2) ψ)
    (i : TorusSite (C.side (n + 1))) :
    ∃ B ≥ 0, ∀ ψ,
      let K := conditionalLaw C.b (C.stepEnergy n hn) ψ
      let S (φ : TorusField (C.b * C.side (n + 1))) := (blockAvg C.b (C.side (n + 1)) *ᵥ φ) i
      MemLp S 2 K ∧ (∫⁻ φ, ‖S φ - ∫ x, S x ∂K‖ₑ ^ 2 ∂K) ≤ ENNReal.ofReal (B ^ 2) := by
  let e := C.side_step n hn
  let a := fun x => blockAvg C.b (C.side (n + 1)) i x
  let V (φ : TorusField (C.side n)) := ∑ x, (a x : ℂ) * (castField e φ x : ℂ)
  let G (_ : TorusField (C.side n)) (x : TorusSite (C.side n)) := (a (castSite e x) : ℂ)
  have hVG : IsWeakGrad (C.extLaw (n + 1)) V G := @cast_linear_grad _ _ _ _ e (C.extLaw (n + 1)) hfin hμ a
  let c : ℝ≥0∞ := ∑ x : TorusSite (C.side n), ‖(a (castSite e x) : ℂ)‖ₑ ^ 2
  have hc : c ≠ ∞ := ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.pow_ne_top enorm_ne_top
  let B := Real.sqrt (A * c).toReal
  refine ⟨B, Real.sqrt_nonneg _, fun ψ => ?_⟩
  let K := conditionalLaw C.b (C.stepEnergy n hn) ψ
  let P := C.stepLaw (n + 1) (by omega) ψ
  have hmap : K.map (castField e.symm) = P := rfl
  have measurableCast {u v : ℕ} (h : u = v) :
      Measurable (castField h : TorusField u → TorusField v) := by
    subst v
    exact measurable_id
  have hmeas := measurableCast e.symm
  obtain ⟨Cψ, hCψ, hPψ⟩ := hdom ψ
  have hV : MemLp V 2 P := hVG.1.of_measure_le_smul hCψ.ne hPψ
  have hV' : MemLp V 2 (K.map (castField e.symm)) := hmap.symm ▸ hV
  let S (φ : TorusField (C.b * C.side (n + 1))) := (blockAvg C.b (C.side (n + 1)) *ᵥ φ) i
  have he (φ : TorusField (C.b * C.side (n + 1))) : V (castField e.symm φ) = (S φ : ℂ) := by
    have hcancel {L N : ℕ} (h : L = N) (φ : TorusField N) : castField h (castField h.symm φ) = φ := by
      subst N
      rfl
    simp only [V, S, hcancel, Matrix.mulVec, dotProduct, Complex.ofReal_mul, Complex.ofReal_sum, a]
  have hVp : MemLp (fun φ => (S φ : ℂ)) 2 K := by
    have h := hV'.comp_of_map hmeas.aemeasurable
    exact (funext he : V ∘ castField e.symm = fun φ => (S φ : ℂ)) ▸ h
  have hS : MemLp S 2 K := by
    exact (funext (fun φ => Complex.ofReal_re (S φ)) : Complex.reCLM ∘ (fun φ => (S φ : ℂ)) = S) ▸
      Complex.reCLM.comp_memLp' hVp
  refine ⟨hS, ?_⟩
  have hTV := hVar V G hVG ψ
  have hUP : C.stepLawUp (n + 1) 1 (by omega) ψ = P := by
    change P.bind (fun φ => Measure.dirac φ) = P
    exact Measure.bind_dirac
  have hconst : C.condSqUp (n + 1) 1 (by omega) (fun φ => ∑ x, ‖G φ x‖ₑ ^ 2) ψ = c := by
    change (∫⁻ _, c ∂P) = c
    let : IsProbabilityMeasure P := hp ψ
    rw [lintegral_const, measure_univ, mul_one]
  have hTV' := hTV.trans (le_of_eq (congrArg (A * ·) hconst))
  have ht : (∫⁻ φ, ‖V φ - ∫ x, V x ∂P‖ₑ ^ 2 ∂P) ≤ A * c := by
    unfold ObservationChain.condVarUp at hTV'
    exact (congrArg (fun P => (∫⁻ φ, ‖V φ - ∫ x, V x ∂P‖ₑ ^ 2 ∂P) ≤ A * c) hUP).mp hTV'
  have hm : (∫ φ, V φ ∂P) = ((∫ φ, S φ ∂K : ℝ) : ℂ) := by
    calc
      _ = ∫ φ, V (castField e.symm φ) ∂K :=
        hmap ▸ integral_map hmeas.aemeasurable (hV'.aestronglyMeasurable)
      _ = ∫ φ, (S φ : ℂ) ∂K := integral_congr_ae (ae_of_all _ he)
      _ = _ := integral_ofReal
  have hnmeas : AEMeasurable (fun φ => ‖V φ - ∫ x, V x ∂P‖ₑ ^ 2) P :=
    ((hV.aestronglyMeasurable.sub aestronglyMeasurable_const).aemeasurable.enorm).pow_const _
  have hv : (∫⁻ φ, ‖V φ - ∫ x, V x ∂P‖ₑ ^ 2 ∂P) =
      ∫⁻ φ, ‖S φ - ∫ x, S x ∂K‖ₑ ^ 2 ∂K := by
    calc
      _ = ∫⁻ φ, ‖V (castField e.symm φ) - ∫ x, V x ∂P‖ₑ ^ 2 ∂K :=
        hmap ▸ lintegral_map' (hmap.symm ▸ hnmeas) hmeas.aemeasurable
      _ = _ := by
        apply lintegral_congr
        intro φ
        rw [he, hm, ← Complex.ofReal_sub, ← ofReal_norm, Complex.norm_real, ofReal_norm]
  rw [← hv, Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (ENNReal.mul_ne_top hA.ne hc)]
  exact ht

end Phi44.Proofs.S12Step
