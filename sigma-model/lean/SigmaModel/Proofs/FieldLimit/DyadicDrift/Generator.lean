module

public import SigmaModel.Defs.FieldLimit.Drift
public import SigmaModel.Proofs.Point.Weak.Weak
public import SigmaModel.Proofs.Field.Reverse.Generator
import all SigmaModel.Proofs.Bg.Process.Torus.Existence

/-! The generator pairing in the conditional box, L8056–L8059. -/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace SigmaModel.FieldDyadicDrift

open Bg Bg.TorusProcessExists FormCalc

variable {n R : ℕ} [NeZero R]

private theorem fullTest_grad (F : (Site R R → Amb n) → ℝ)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (q : Config (Site R R) n) (x : Site R R) (i : Fin n) :
    (fullTest (fun v => (F v : ℂ)) (Complex.ofRealCLM.contDiff.comp hF)).grad q x i =
      (fieldGradient F q (fun _ => (x,i)) : ℂ) := by
  rw [gradient_apply]
  change fderiv ℝ (fun v => (F v : ℂ)) (ambientConfig q)
    (Pi.single x (spinProj (q x) (EuclideanSpace.single i 1))) = _
  change fderiv ℝ (Complex.ofRealCLM ∘ F) (ambientConfig q)
    (Pi.single x (spinProj (q x) (EuclideanSpace.single i 1))) = _
  rw [(Complex.ofRealCLM.hasFDerivAt.comp _ ((hF.differentiable (by simp) _).hasFDerivAt)).fderiv]
  classical
  simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, fieldGradient,
    frame, ambFrame, tang, basisVec, spinProj]
  congr 2
  funext y
  by_cases hy : y = x <;> simp [Pi.single_apply, hy, ambient]

theorem generator_box_pairing (hn : 3 ≤ n) (hR : 3 ≤ R) {β r : ℝ}
    (hβ : 0 < β) (Q : Finset (Site R R)) (V F : (Site R R → Amb n) → ℝ)
    (hV : ContDiff ℝ (⊤ : ℕ∞) V) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hμ : torusLaw β R R n = spinEnergyLaw V)
    (hs : ∀ q x, x ∉ Q → ∀ i, fieldGradient F q (fun _ => (x,i)) = 0) :
    let μ := torusLaw β R R n
    let AF := fun q => -pointTime β r * spinDiffusionGen V F (ambient q)
    ∀ᵐ η ∂μ, ∀ G : LocalFun Q n,
      (∫ q, (AF (glue Q q η) : ℂ) * G.val q ∂condLaw β Q η) =
        pointTime β r * (∫ q, ∑ x : Q, ∑ j, (fieldGradient F (glue Q q η)
          (fun _ => (x, j)) : ℂ) * G.grad q x j ∂condLaw β Q η) := by
  intro μ AF
  have hn' : 0 < n := by omega
  let U (q : Config (Site R R) n) (x : Site R R) : Amb n :=
    WithLp.toLp 2 fun i => fieldGradient F q (fun _ => (x,i))
  let A (q : Config (Site R R) n) := -spinDiffusionGen V F (ambient q)
  have hA : Continuous A := ((FieldReverse.generator_smooth hV hF).continuous.comp
    continuous_ambientConfig).neg
  have hU : Continuous U := continuous_pi fun x => (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => Bg.Codifferential.continuous_frameDeriv hF (x,i))
  have hp : ∀ G : LocalFun (Site R R) n,
      (∫ q, (A q : ℂ) * G.val q ∂μ) =
        (∫ q, ∑ x, ∑ i, (U q x i : ℂ) * G.grad q x i ∂μ) -
          ∫ q, ((0 : ℝ) : ℂ) * G.val q ∂μ := by
    intro G
    have h : IsFiniteMeasure (spinEnergyLaw V) := hμ ▸ (inferInstance : IsFiniteMeasure μ)
    rw [show μ = spinEnergyLaw V from hμ]
    simp only [Complex.ofReal_zero, zero_mul, integral_zero, sub_zero]
    change (∫ q, ((-spinDiffusionGen V F (ambientConfig q) : ℝ) : ℂ) *
      ambientTest G (ambientConfig q) ∂spinEnergyLaw V) = _
    rw [← generator_pairing hn' hV hF (ambientTest_smooth G)]
    apply integral_congr_ae
    filter_upwards with q
    apply Finset.sum_congr rfl
    intro x _
    let L := fullTest (fun v => (F v : ℂ)) (Complex.ofRealCLM.contDiff.comp hF)
    calc
      _ = inner ℂ (L.grad q x) (G.grad q x) := by
        rw [inner_gradient]
        apply Finset.sum_congr rfl
        intro j _
        rw [show ambientTest L = fun v => (F v : ℂ) from rfl,
          rotation_ofReal hF, Complex.conj_ofReal]
      _ = _ := by
        rw [PiLp.inner_apply]
        apply Finset.sum_congr rfl
        intro i _
        rw [RCLike.inner_apply, fullTest_grad F hF, Complex.conj_ofReal, mul_comm]
  let hweak := PointWeak.proof n R hn hR β hβ Q A (fun _ => 0) U hA.measurable
    measurable_const hU.measurable
    (hA.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) (memLp_const 0)
    (hU.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun q x hx => by ext i; exact hs q x hx i) hp
  filter_upwards [hweak] with η hη
  intro G
  have hh := hη G
  simp only [Complex.ofReal_zero, zero_mul, integral_zero, sub_zero] at hh
  have he (q : Config Q n) :
      (AF (glue Q q η) : ℂ) * G.val q =
        (pointTime β r : ℂ) * ((A (glue Q q η) : ℂ) * G.val q) := by
    dsimp [AF, A]
    push_cast
    ring
  simp_rw [he]
  rw [integral_const_mul, hh]

end SigmaModel.FieldDyadicDrift
