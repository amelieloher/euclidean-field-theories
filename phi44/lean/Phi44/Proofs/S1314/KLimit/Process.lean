module

public import Phi44.Proofs.S1314.KLimit.Variation
public import Phi44.Proofs.S1314.KLimit.Moment
import Phi44.Proofs.P1.Walk
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Measurable first variations and the quadratic potential

Use the potential of paper line 4474 and the path bound (e.walkbound)
to control the time dependence of the expected first variation.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Phi44.Proofs.KLimit

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}

@[expose] public def potential (m g : ℝ) (φ : ℝ → Ω → ι → ℝ) (t : ℝ) (ω : Ω) (x : ι) : ℝ :=
  m + 3 * g * φ t ω x ^ 2

omit [MeasurableSpace Ω] in
public theorem potential_lower {m g : ℝ} (hg : 0 ≤ g) (φ : ℝ → Ω → ι → ℝ)
    (t : ℝ) (ω : Ω) (x : ι) : m ≤ potential m g φ t ω x :=
  le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) hg) (sq_nonneg _))

omit [MeasurableSpace Ω] in
public theorem potential_continuousOn {m g : ℝ} {φ : ℝ → Ω → ι → ℝ} {ω : Ω}
    (h : ∀ x, ContinuousOn (fun s => φ s ω x) (Ici 0)) (x : ι) :
    ContinuousOn (fun s => potential m g φ s ω x) (Ici 0) :=
  continuousOn_const.add (continuousOn_const.mul ((h x).pow 2))

public theorem potential_aemeasurable {m g : ℝ} {φ : ℝ → Ω → ι → ℝ} {t : ℝ} {x : ι}
    (h : AEMeasurable (fun ω => φ t ω x) P) :
    AEMeasurable (fun ω => potential m g φ t ω x) P :=
  ((h.pow_const 2).const_mul (3 * g)).const_add m

public theorem lintegral_potential_sub_le [IsProbabilityMeasure P] {m lam g : ℝ} (hg : 0 ≤ g)
    {f h : Ω → ℝ} (hf : AEMeasurable f P) (hh : AEMeasurable h P) :
    (∫⁻ ω, ENNReal.ofReal |(m + 3 * g * f ω ^ 2) - (lam + 3 * g * h ω ^ 2)| ∂P) ≤
      ENNReal.ofReal |m - lam| + ENNReal.ofReal (3 * g) *
        (eLpNorm (f - h) 2 P * (eLpNorm f 2 P + eLpNorm h 2 P)) := by
  have h3 : 0 ≤ 3 * g := mul_nonneg (by norm_num) hg
  have hmeas : AEMeasurable (fun ω => ENNReal.ofReal |f ω ^ 2 - h ω ^ 2|) P := by
    simp_rw [← Real.norm_eq_abs]
    exact ENNReal.measurable_ofReal.comp_aemeasurable ((hf.pow_const 2).sub (hh.pow_const 2)).norm
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal |m - lam| +
        ENNReal.ofReal (3 * g) * ENNReal.ofReal |f ω ^ 2 - h ω ^ 2| ∂P := by
      apply lintegral_mono
      intro ω
      dsimp only
      rw [← ENNReal.ofReal_mul h3, ← ENNReal.ofReal_add (abs_nonneg _) (mul_nonneg h3 (abs_nonneg _))]
      apply ENNReal.ofReal_le_ofReal
      rw [show (m + 3 * g * f ω ^ 2) - (lam + 3 * g * h ω ^ 2) =
        (m - lam) + 3 * g * (f ω ^ 2 - h ω ^ 2) by ring]
      exact (abs_add_le ..).trans_eq (by rw [abs_mul, abs_of_nonneg h3])
    _ ≤ _ := by
      have hh' : AEMeasurable (fun ω => ENNReal.ofReal (3 * g) * ENNReal.ofReal |f ω ^ 2 - h ω ^ 2|) P :=
        aemeasurable_const.mul hmeas
      rw [lintegral_add_right' (fun _ => ENNReal.ofReal |m - lam|) hh', lintegral_const,
        measure_univ, mul_one, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      gcongr
      exact lintegral_abs_sq_sub_le hf hh

@[expose] public noncomputable def spinVariation (m g : ℝ) (φ : ℝ → Ω → Field) (t : ℝ) (ω : Ω) : Field :=
  latticeVariation (fun s => potential m g φ s ω) t

public theorem spinVariation_solution {m g : ℝ} (hg : 0 ≤ g) {φ : ℝ → Ω → Field}
    (hc : ∀ᵐ ω ∂P, ∀ x, ContinuousOn (fun s => φ s ω x) (Ici 0)) :
    ∀ᵐ ω ∂P, IsLatticeWalkSolution (fun s => potential m g φ s ω) (fun s => spinVariation m g φ s ω) ∧
      ∀ T, weightedPathSize (fun s => spinVariation m g φ s ω) T < ⊤ := by
  filter_upwards [hc] with ω hw
  exact ⟨isLatticeWalkSolution_latticeVariation (potential_continuousOn hw)
    (fun s _ z => potential_lower hg φ s ω z), fun T =>
      latticeVariation_weightedPathSize (potential_continuousOn hw) (fun s _ z => potential_lower hg φ s ω z) T⟩

public theorem spinVariation_bounds (hseries : LatticeWalkSeriesDomain.Stmt) {m g : ℝ} (hg : 0 ≤ g)
    {φ : ℝ → Ω → Field}
    (hc : ∀ᵐ ω ∂P, ∀ x, ContinuousOn (fun s => φ s ω x) (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) (x : Site) :
    ∀ᵐ ω ∂P, 0 ≤ spinVariation m g φ t ω x ∧
      spinVariation m g φ t ω x ≤ Real.exp (|m| * t) * walkKernel t x ∧
      ‖spinVariation m g φ t ω x‖ ≤ Real.exp (|m| * t) := by
  have hs := (hseries.2 t ht).2.1
  have hwalk : walkKernel t x ≤ 1 := by
    rw [← hs.tsum_eq]
    exact hs.summable.le_tsum x fun y _ => ((hseries.2 t ht).1 y).1
  filter_upwards [hc] with ω hw
  obtain ⟨hpos, hu⟩ := latticeVariation_bounds (potential_continuousOn (m := m) (g := g) hw)
    (fun s _ z => potential_lower hg φ s ω z) ht x
  refine ⟨hpos, hu, ?_⟩
  rw [Real.norm_of_nonneg (show 0 ≤ spinVariation m g φ t ω x from hpos)]
  exact hu.trans (mul_le_of_le_one_right (Real.exp_pos _).le hwalk)

public theorem spinVariation_integrable [IsFiniteMeasure P] (hseries : LatticeWalkSeriesDomain.Stmt)
    {m g : ℝ} (hg : 0 ≤ g) {φ : ℝ → Ω → Field}
    (hc : ∀ᵐ ω ∂P, ∀ x, ContinuousOn (fun s => φ s ω x) (Ici 0))
    (hm : ∀ s, 0 ≤ s → ∀ x, AEMeasurable (fun ω => φ s ω x) P)
    {t : ℝ} (ht : 0 ≤ t) (x : Site) :
    Integrable (fun ω => spinVariation m g φ t ω x) P := by
  have hmeas : AEMeasurable (fun ω => spinVariation m g φ t ω x) P :=
    aemeasurable_latticeVariation (hc.mono fun _ hw => potential_continuousOn hw)
      (Filter.Eventually.of_forall fun ω s _ z => potential_lower hg φ s ω z)
      (fun s hs z => potential_aemeasurable (hm s hs z)) ht x
  exact (integrable_const (Real.exp (|m| * t))).mono' hmeas.aestronglyMeasurable
    ((spinVariation_bounds hseries hg hc ht x).mono fun _ h => h.2.2)

private theorem torusVariation_path_bound {L : ℕ} [NeZero L] {m : ℝ}
    {V u : ℝ → TorusField L}
    (hc : ∀ x, ContinuousOn (fun s => V s x) (Ici 0))
    (hl : ∀ t, 0 ≤ t → ∀ x, m ≤ V t x)
    (hu : IsTorusWalkSolution L V u) {t : ℝ} (ht : 0 ≤ t) (x : TorusSite L) :
    ‖u t x‖ ≤ Real.exp (|m| * t) := by
  let V' : ℝ → TorusField L := fun s => V (max s 0)
  have hc' (x : TorusSite L) : Continuous (fun t => V' t x) :=
    continuousOn_univ.mp ((hc x).comp (continuous_id.max continuous_const).continuousOn
      (fun s _ => le_max_right s 0))
  have hu' : IsTorusWalkSolution L V' u := by
    refine ⟨hu.1, fun x s hs => ?_⟩
    have he : V' s x = V s x := congrFun (congrArg V (max_eq_left hs)) x
    rw [he]
    exact hu.2 x s hs
  obtain ⟨hpos, hsum⟩ := Phi44.Proofs.walkBounds.2.1 L m V' u hc' (fun s => hl _ (le_max_right s 0)) hu' t ht
  rw [Real.norm_of_nonneg (hpos x)]
  exact (Finset.single_le_sum (fun y _ => hpos y) (Finset.mem_univ x)).trans hsum

public theorem continuousOn_expected_torusVariation [IsFiniteMeasure P] {L : ℕ} [NeZero L] {m : ℝ}
    {U u : ℝ → Ω → TorusField L}
    (hae : ∀ᵐ ω ∂P, (∀ x, ContinuousOn (fun t => U t ω x) (Ici 0)) ∧
      (∀ t, 0 ≤ t → ∀ x, m ≤ U t ω x) ∧ IsTorusWalkSolution L (fun t => U t ω) (fun t => u t ω))
    (hi : ∀ t, 0 ≤ t → ∀ x, Integrable (fun ω => u t ω x) P) (x : TorusSite L) :
    ContinuousOn (fun t => ∫ ω, u t ω x ∂P) (Ici 0) := by
  apply continuousOn_integral_of_bounded_paths
    (hae.mono fun _ hw t ht => (hw.2.2.2 x t ht).continuousWithinAt)
    (fun t ht => (hi t ht x).aemeasurable)
  intro T _
  refine ⟨Real.exp (|m| * T), hae.mono fun _ hw t ht => ?_⟩
  exact (torusVariation_path_bound hw.1 hw.2.1 hw.2.2 ht.1 x).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (abs_nonneg _)))

end Phi44.Proofs.KLimit
