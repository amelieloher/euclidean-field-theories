module

public import KPZ.Statements.Sec09a.Levels
public import KPZ.Statements.Sec09a.Tails
import KPZ.Proofs.Sec08.TailsMax
import KPZ.Proofs.Foundations.TwoEnded
import KPZ.Proofs.Foundations.Measurability.Bridge

/-!
# The normal score of a finite neighbour profile

The endpoint tests and additive free values in
Step 1 of the proof of Lemma 9.15.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Room

/-- Finite maxima of the neighbour height plus deterministic free values
have concave normal score and median bounded by the mean. -/
public theorem finite_profile_normalScore {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (η : Mollifier) {d v : ℝ} (hd : 0 < d) (hv : 0 < v)
    (ξ : NoiseSpace ⊤ → Ω → ℝ) (hξ : IsRegularWhiteNoise ⊤ ξ P)
    {s t : ℝ} (hst : s + 2 < t) (n : ℕ) (hn : 0 < n)
    (x y : Fin n → Plane) (α : Fin n → ℝ) :
    let V : Ω → ℝ := fun ω => ⨆ j, twoEndedHeight η d v ξ s t (x j) (y j) ω + α j
    Measurable V ∧ Integrable V P ∧
    1 / 2 ≤ P.real {ω | V ω ≤ ∫ ω', V ω' ∂P} ∧
    ∃ g : ℝ → ℝ, ConcaveOn ℝ univ g ∧
      ∀ z, P.real {ω | V ω ≤ z} = cdf (gaussianReal 0 1) (g z) := by
  let I := Icc (s + 1) (t - 1)
  have hI : I ⊆ Icc s t := fun _ hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hvol : 0 < volume (I ∩ Icc s t) := by
    rw [inter_eq_left.mpr hI]
    change 0 < volume (Icc (s + 1) (t - 1))
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_pos.mpr (by linarith)
  obtain ⟨hint, hmed, g, hg, hscore⟩ := concavityTails_partMax η d v ⊤ hd hv le_top
    Ω P ξ hξ n hn α (fun _ => I) (fun _ => s) (fun _ => t)
    (fun j => bridge s t (x j) (y j)) (fun _ => by linarith)
    (fun _ => measurableSet_Icc) (fun _ => hvol) (fun _ => inferInstance)
  let V : Ω → ℝ := fun ω => ⨆ j, twoEndedHeight η d v ξ s t (x j) (y j) ω + α j
  let W : Ω → ℝ := fun ω => ⨆ j,
    Real.log (lawMass η d v ξ I s t (bridge s t (x j) (y j)) ω).toReal + α j
  have hc := Foundations.twoEndedConvex η d v ⊤ hd hv.le le_top Ω P ξ
    hξ.toIsWhiteNoise s t hst.le
  have hmeas : Measurable V := Measurable.iSup fun j =>
    (hc.2.1 (x j) (y j)).add_const (α j)
  have heq : W =ᵐ[P] V := by
    filter_upwards [hc.1] with ω hω
    dsimp only [W, V]
    congr with j
    have hm : lawMass η d v ξ I s t (bridge s t (x j) (y j)) ω =
        twoEndedMass η d v ξ s t (x j) (y j) ω := by
      rw [twoEndedMass, mass, Kernel.const_apply, lintegral_dirac]
      rfl
    rw [hm, hω, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]
  have hcdf (z : ℝ) : P.real {ω | V ω ≤ z} = P.real {ω | W ω ≤ z} := by
    apply measureReal_congr
    filter_upwards [heq] with ω hω
    simp only [hω]
  refine ⟨hmeas, hint.congr heq, ?_, g, hg, fun z => (hcdf z).trans (hscore z)⟩
  rw [← integral_congr_ae heq, hcdf]
  simpa only [measureReal_def, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
    using ENNReal.toReal_mono (measure_ne_top P _) hmed

end KPZ.Room
