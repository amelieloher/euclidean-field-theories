module

public import KPZ.Proofs.Foundations.Flow.InterpolationMain.MassCoefficients
public import KPZ.Proofs.Foundations.Flow.InterpolationMain.StepExpectations
import KPZ.Proofs.Foundations.Flow.Adapted.AdaptedPathFunctionals
import KPZ.Proofs.Foundations.Flow.Interpolation.InverseStep

/-!
# Past versions of the mass-dependent coefficients

Past versions of the individual masses combine to give one for any measurable
function of the mass vector. The analogous fact for a fixed test follows
from adaptedness of path functionals.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Foundations.InterpolationMain

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {ξ : NoiseSpace l → Ω → ℝ} {k n : ℕ}

public theorem measurable_weight_section
    (hw : Measurable (fun p : (ℝ × Path) × Ω => weight η d v ξ (Icc 0 p.1.1) p.1.2 p.2))
    (t : ℝ) (ω : Ω) : Measurable (fun X => weight η d v ξ (Icc 0 t) X ω) := by
  let f (X : Path) : (ℝ × Path) × Ω := ((t, X), ω)
  have hf : Measurable f := (measurable_const.prodMk measurable_id).prodMk measurable_const
  let W (p : (ℝ × Path) × Ω) := weight η d v ξ (Icc 0 p.1.1) p.1.2 p.2
  change Measurable (W ∘ f)
  exact hw.comp hf

public theorem mass_hasPastVersion (hξ : IsWhiteNoise l ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (μ : Measure Path) [IsProbabilityMeasure μ] {s : ℝ} (hs : 0 ≤ s)
    (hw : Measurable (fun p : (ℝ × Path) × Ω => weight η d v ξ (Icc 0 p.1.1) p.1.2 p.2)) :
    HasPastVersion P ξ s (massAt η d v ξ s μ) :=
  InterpolationProof.adapted_mass adaptedPathFunctionals hξ hd hv hdl μ hs
    (measurable_weight_section hw s)

omit [IsProbabilityMeasure P] in
public theorem massVector_hasPastVersion (μ : Fin k → Measure Path)
    {s : ℝ} (h : ∀ a, HasPastVersion P ξ s (massAt η d v ξ s (μ a)))
    {G : (Fin k → ℝ) → ℝ} (hG : Measurable G) :
    HasPastVersion P ξ s (fun ω => G (massVector η d v ξ μ s ω)) := by
  choose z hm he using h
  let V (ω : Ω) (a : Fin k) := z a ω
  have hmV : Measurable[noiseSigma ξ (Icc 0 s ×ˢ univ)] V := by
    let : MeasurableSpace Ω := noiseSigma ξ (Icc 0 s ×ˢ univ)
    exact Measurable.of_eval hm
  refine ⟨G ∘ V, hG.comp hmV, ?_⟩
  filter_upwards [ae_all_iff.2 he] with ω hω
  exact congrArg G (funext hω)

public theorem test_hasPastVersion (hξ : IsWhiteNoise l ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (Λ : Measure (Fin n → Path)) [IsFiniteMeasure Λ] {s : ℝ} (hs : 0 ≤ s)
    {G : (Fin n → Path) → ℝ} (hG : Measurable G) {B : ℝ} (hB : ∀ X, ‖G X‖ ≤ B) :
    HasPastVersion P ξ s (testAt η d v ξ s Λ G) :=
  (adaptedPathFunctionals η d v l hd hv hdl Ω P ξ hξ n Λ (fun _ => G)
    (hG.comp measurable_snd) ⟨B, fun _ X => hB X⟩ s hs).1

end KPZ.Foundations.InterpolationMain
