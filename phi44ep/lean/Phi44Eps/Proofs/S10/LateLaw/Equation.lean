module

public import Phi44Eps.Proofs.S10.LatticeOperations.Atoms
public import Phi44Eps.Proofs.S7.Norms.Family
public import Phi44Eps.Proofs.S7.Norms.Jump
public import Phi44Eps.Statements.S10.Calculus
public import Phi44Eps.Statements.S7.FlowStatements
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Phi44Eps.Proofs.S10.Calculus.Signed
import Phi44Eps.Proofs.S10.LateLaw.Continuity
import Phi44Eps.Proofs.S7.Bounds.Pairing
import Phi44Eps.Proofs.S7.Bounds.Quartic
import Phi44Eps.Proofs.S7.Norms.Trees
import Phi44Eps.Proofs.S7.Scaled.Remainders

/-!
# The evolution of `E_{4,R}` against a test function

Paper `paper/phi44eps.tex`, lines 1795–1799, 1873–1881 and 3561–3565. The equation (e.flow.E4) of the weights gives the equation of `∫ F dE_{4,R}` for every bounded test function `F` in `C¹` with a bounded
derivative, in units of the length.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.LateFixed

open NormFlow Present

/-! ### Integrals against atoms -/

section Atoms

variable {ι X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]

private theorem integral_dirac_sum {w : ι → ℝ} (p : ι → X) {f : X → ℝ} (hf : Measurable f) (hs : Summable fun i => |w i * f (p i)|) :
    Integrable f (Measure.sum fun i => ENNReal.ofReal (w i) • Measure.dirac (p i)) ∧
      HasSum (fun i => max (w i) 0 * f (p i)) (∫ x, f x ∂Measure.sum fun i => ENNReal.ofReal (w i) • Measure.dirac (p i)) := by
  have hi : Integrable f (Measure.sum fun i => ENNReal.ofReal (w i) • Measure.dirac (p i)) := by
    refine ⟨hf.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_sum_measure]
    refine (ENNReal.tsum_le_tsum fun i => ?_).trans_lt hs.tsum_ofReal_ne_top.lt_top
    rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, abs_mul, ENNReal.ofReal_mul (abs_nonneg _), Real.enorm_eq_ofReal_abs]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (le_abs_self _)) le_rfl
  refine ⟨hi, ?_⟩
  simpa only [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal', smul_eq_mul] using hasSum_integral_measure hi

/-- The integral of a function that need not be bounded. -/
theorem integral_atoms_summable {w : ι → ℝ} (hw : Summable fun i => |w i|) (p : ι → X) {f : X → ℝ} (hf : Measurable f) (hs : Summable fun i => |w i * f (p i)|) :
    ∫ᵛ x, f x ∂•(LatticeOps.atoms w p) = ∑' i, w i * f (p i) := by
  have hfin {w : ι → ℝ} (hw : Summable fun i => |w i|) : IsFiniteMeasure (Measure.sum fun i => ENNReal.ofReal (w i) • Measure.dirac (p i)) := by
    constructor
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    exact (ENNReal.tsum_le_tsum fun i => ENNReal.ofReal_le_ofReal (le_abs_self _)).trans_lt hw.tsum_ofReal_ne_top.lt_top
  have h1 := hfin hw
  have h2 := hfin (w := fun i => -w i) (by simpa only [abs_neg] using hw)
  obtain ⟨i1, s1⟩ := integral_dirac_sum p hf hs
  obtain ⟨i2, s2⟩ := integral_dirac_sum (w := fun i => -w i) p hf (by simpa only [neg_mul, abs_neg] using hs)
  rw [LatticeOps.atoms, KernelNorm.integral_signedDiff _ _ i1 i2, ← (s1.sub s2).tsum_eq]
  refine tsum_congr fun i => ?_
  rw [← sub_mul]
  congr 1
  rcases le_total (w i) 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith only [h])]; ring
  · rw [max_eq_left h, max_eq_right (by linarith only [h])]; ring

end Atoms

/-- The law of `x/R` for a site `x` with the law `q`. -/
@[expose] noncomputable def siteLaw (R : ℝ) (q : Site → ℝ) : Measure Space := Measure.sum fun x => ENNReal.ofReal (q x) • Measure.dirac (scaledSite R x)

variable {R : ℝ} {q : Site → ℝ}

theorem siteLaw_probability (h0 : ∀ x, 0 ≤ q x) (h1 : HasSum q 1) : IsProbabilityMeasure (siteLaw R q) := by
  constructor
  rw [siteLaw, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg h0 h1.summable, h1.tsum_eq, ENNReal.ofReal_one]

theorem integral_siteLaw (h0 : ∀ x, 0 ≤ q x) (h1 : Summable q) {F : Space → ℝ} (hF : Measurable F) {A : ℝ} (hA : ∀ v, |F v| ≤ A) :
    ∫ v, F v ∂siteLaw R q = ∑' x, q x * F (scaledSite R x) := by
  have hs : Summable fun x => |q x * F (scaledSite R x)| := LatticeOps.summable_mul_bdd h1.abs fun x => hA _
  rw [siteLaw, ← (integral_dirac_sum (scaledSite R) hF hs).2.tsum_eq]
  exact tsum_congr fun x => by rw [max_eq_left (h0 x)]

/-! ### A test function in units of the length -/

variable {m : ℕ}

/-- The configuration `x/R`. -/
@[expose] noncomputable def unitConfig (R : ℝ) (x : Fin m → Site) : Fin m → Space := fun i => scaledSite R (x i)

private theorem norm_siteToSpace_le (x : Fin m → Site) : ‖fun i => siteToSpace (x i)‖ ≤ size x := by
  refine (pi_norm_le_iff_of_nonneg (size_pos x).le).2 fun i => ?_
  have h : siteNorm (x i) ≤ familyNorm x := le_ciSup (Set.finite_range fun i => siteNorm (x i)).bddAbove i
  exact h.trans (le_add_of_nonneg_left zero_le_one)

private theorem unitConfig_eq (R : ℝ) (x : Fin m → Site) : unitConfig R x = R⁻¹ • fun i => siteToSpace (x i) := rfl

private theorem lip_of_test {F : (Fin m → Space) → ℝ} (hF : IsEvolutionTest F) : ∃ A : ℝ, 0 ≤ A ∧ (∀ z, |F z| ≤ A) ∧ (∀ z, ‖fderiv ℝ F z‖ ≤ A) ∧ ∀ z z', |F z - F z'| ≤ A * ‖z - z'‖ := by
  obtain ⟨A, hA⟩ := hF.bounded
  refine ⟨A, (abs_nonneg _).trans (hA 0).1, fun z => (hA z).1, fun z => (hA z).2, fun z z' => ?_⟩
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun y _ => (hF.contDiff.differentiable one_ne_zero) y) (fun y _ => (hA y).2) (Set.mem_univ z') (Set.mem_univ z)

/-- The weights times a test function in units of the length. -/
private theorem test_lipFamily {E : ℝ → (Fin m → Site) → ℝ} (hR : 0 < R) (hE : MomentLip R E) {F : (Fin m → Space) → ℝ} (hF : IsEvolutionTest F) :
    LipFamily R (fun _ : PinnedFamily Site m => 1) fun r x => E r x.1 * F (unitConfig r x.1) := by
  obtain ⟨A, hA0, hA, -, hl⟩ := lip_of_test hF
  obtain ⟨M, hM, h⟩ := hE
  have hself := h.self_of_nhds
  refine ⟨fun x => (A + A * (2 / R ^ 2)) * M x, hM.mul_left _, ?_⟩
  filter_upwards [h, lt_mem_nhds (half_lt_self hR)] with r h hr x
  have hr0 : 0 < r := (half_pos hR).trans hr
  have hs := one_le_size x.1
  have hs0 := size_pos x.1
  have hM0 : 0 ≤ M x := (mul_nonneg (abs_nonneg _) hs0.le).trans (h x).1
  have h1 : |E r x.1| ≤ M x := (le_mul_of_one_le_right (abs_nonneg _) hs).trans (h x).1
  have h2 : |E r x.1 - E R x.1| ≤ |r - R| * M x := (le_mul_of_one_le_right (abs_nonneg _) hs).trans (h x).2
  have h3 : ‖unitConfig r x.1 - unitConfig R x.1‖ ≤ |r - R| * (2 / R ^ 2) * size x.1 := by
    rw [unitConfig_eq, unitConfig_eq, ← sub_smul, norm_smul]
    refine mul_le_mul ?_ (norm_siteToSpace_le x.1) (norm_nonneg _) (by positivity)
    rw [Real.norm_eq_abs, inv_sub_inv hr0.ne' hR.ne', abs_div, abs_sub_comm, abs_of_pos (mul_pos hr0 hR), div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [inv_le_comm₀ (by positivity) (by positivity), inv_div]
    nlinarith
  constructor
  · rw [mul_one, abs_mul]
    calc _ ≤ M x * A := mul_le_mul h1 (hA _) (abs_nonneg _) hM0
      _ ≤ (A + A * (2 / R ^ 2)) * M x := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hM0
  · rw [mul_one]
    have e : E r x.1 * F (unitConfig r x.1) - E R x.1 * F (unitConfig R x.1) =
        (E r x.1 - E R x.1) * F (unitConfig r x.1) + E R x.1 * (F (unitConfig r x.1) - F (unitConfig R x.1)) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h4 : |E r x.1 - E R x.1| * |F (unitConfig r x.1)| ≤ |r - R| * M x * A := mul_le_mul h2 (hA _) (abs_nonneg _) (by positivity)
    have h5 : |E R x.1| * |F (unitConfig r x.1) - F (unitConfig R x.1)| ≤ A * (|r - R| * (2 / R ^ 2)) * M x := by
      calc _ ≤ |E R x.1| * (A * (|r - R| * (2 / R ^ 2) * size x.1)) := mul_le_mul_of_nonneg_left ((hl _ _).trans (mul_le_mul_of_nonneg_left h3 hA0)) (abs_nonneg _)
        _ = A * (|r - R| * (2 / R ^ 2)) * (|E R x.1| * size x.1) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hself x).1 (by positivity)
    exact (add_le_add h4 h5).trans_eq (by ring)

private theorem hasDerivAt_unitConfig (hR : 0 < R) (x : Fin m → Site) : HasDerivAt (fun r => unitConfig r x) (-(R⁻¹ • unitConfig R x)) R := by
  have h := (hasDerivAt_inv hR.ne').smul_const fun i => siteToSpace (x i)
  refine h.congr_deriv ?_
  rw [unitConfig_eq, smul_smul, ← neg_smul]
  congr 1
  rw [sq, mul_inv]

/-- **The change of the unit of length** for a family of weights that is Lipschitz in the length. -/
theorem hasDerivAt_test {E : ℝ → (Fin m → Site) → ℝ} {D : (Fin m → Site) → ℝ} (hR : 0 < R) (hE : MomentLip R E) (hd : ∀ x, HasDerivAt (fun r => E r x) (R⁻¹ * D x) R)
    {F : (Fin m → Space) → ℝ} (hF : IsEvolutionTest F) :
    HasDerivAt (fun r => ∑' x : PinnedFamily Site m, E r x.1 * F (unitConfig r x.1))
      (∑' x : PinnedFamily Site m, R⁻¹ * (D x.1 * F (unitConfig R x.1) - E R x.1 * fderiv ℝ F (unitConfig R x.1) (unitConfig R x.1))) R := by
  have hd' (x : PinnedFamily Site m) : HasDerivAt (fun r => E r x.1 * F (unitConfig r x.1))
      (R⁻¹ * (D x.1 * F (unitConfig R x.1) - E R x.1 * fderiv ℝ F (unitConfig R x.1) (unitConfig R x.1))) R := by
    have h1 := ((hF.contDiff.differentiable one_ne_zero) (unitConfig R x.1)).hasFDerivAt.comp_hasDerivAt R (hasDerivAt_unitConfig hR x.1)
    refine ((hd x.1).mul h1).congr_deriv ?_
    rw [map_neg, map_smul, smul_eq_mul]
    simp only [Function.comp_apply]
    ring
  have h := (hasDerivAt_pairing (F := fun _ => 1) (C := 1) (test_lipFamily hR hE hF) hd' (fun x => by simp) zero_le_one).2.2
  simpa only [mul_one] using h

/-! ### The jumps -/

private theorem update_eq (z : Fin m → Space) (i : Fin m) (v : Space) : Function.update z i (z i + v) = z + Pi.single i v := by
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

/-- The test function after a jump of the point `i`. -/
theorem jump_test (h0 : ∀ x, 0 ≤ q x) (h1 : HasSum q 1) {F : (Fin m → Space) → ℝ} (hF : IsEvolutionTest F) (i : Fin m) (z : Fin m → Space) :
    ∫ v, F (z + Pi.single i v) ∂siteLaw R q = jumpTest q R i F z := by
  obtain ⟨A, -, hA, -⟩ := lip_of_test hF
  have hc : Continuous fun v : Space => F (z + Pi.single i v) := hF.contDiff.continuous.comp (continuous_const.add (continuous_single (A := fun _ : Fin m => Space) i))
  rw [integral_siteLaw h0 h1.summable hc.measurable fun v => hA _, jumpTest]
  exact tsum_congr fun x => by rw [update_eq]

theorem continuous_jumpTest (h0 : ∀ x, 0 ≤ q x) (h1 : HasSum q 1) {F : (Fin m → Space) → ℝ} (hF : IsEvolutionTest F) (i : Fin m) : Continuous (jumpTest q R i F) := by
  obtain ⟨A, -, hA, -⟩ := lip_of_test hF
  refine continuous_tsum (u := fun x => q x * A) (fun x => ?_) (h1.summable.mul_right A) fun x z => ?_
  · simp only [update_eq]
    exact continuous_const.mul (hF.contDiff.continuous.comp (continuous_id.add continuous_const))
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h0 x)]
    exact mul_le_mul_of_nonneg_left (hA _) (h0 x)

theorem abs_jumpTest_le (h0 : ∀ x, 0 ≤ q x) (h1 : HasSum q 1) {F : (Fin m → Space) → ℝ} {A : ℝ} (hA : ∀ z, |F z| ≤ A) (i : Fin m) (z : Fin m → Space) : |jumpTest q R i F z| ≤ A := by
  have h := tsum_of_norm_bounded (f := fun v => q v * F (Function.update z i (z i + scaledSite R v))) (h1.mul_right A) fun x => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h0 x)]
    exact mul_le_mul_of_nonneg_left (hA _) (h0 x)
  rwa [one_mul] at h

/-- `∫ F dμ^{(i)}` for a bounded test function. -/
theorem shapeIntegral_jump_bounded [NeZero m] (hR : 0 < R) (hq : StepMoment q) {w : (Fin m → Site) → ℝ} (hw : HasMoment w) (hi : Invariant w) {F : (Fin m → Space) → ℝ}
    (hF : IsEvolutionTest F) (i : Fin m) : shapeIntegral R (jumpShape q i w) F = shapeIntegral R w (jumpTest q R i F) := by
  obtain ⟨A, hA0, hA, -⟩ := lip_of_test hF
  have hA1 : 0 < A + 1 := by linarith
  have hg : Growth fun z => (A + 1)⁻¹ * F z := fun z => by
    rw [abs_mul, abs_of_pos (inv_pos.2 hA1)]
    refine le_trans ?_ (le_add_of_nonneg_right (sum_nonneg fun i _ => norm_nonneg _))
    rw [inv_mul_le_iff₀ hA1, mul_one]
    exact (hA z).trans (by linarith)
  have h := shapeIntegral_jump hR hq hw hi hg (fun z c => by rw [hF.translate]) i
  have e (w : (Fin m → Site) → ℝ) (f : (Fin m → Space) → ℝ) : shapeIntegral R w (fun z => (A + 1)⁻¹ * f z) = (A + 1)⁻¹ * shapeIntegral R w f := by
    rw [shapeIntegral, shapeIntegral, ← tsum_mul_left]
    exact tsum_congr fun x => mul_left_comm _ _ _
  have e2 : jumpTest q R i (fun z => (A + 1)⁻¹ * F z) = fun z => (A + 1)⁻¹ * jumpTest q R i F z := by
    funext z
    rw [jumpTest, jumpTest, ← tsum_mul_left]
    exact tsum_congr fun x => mul_left_comm _ _ _
  rw [e2, e, e] at h
  exact mul_left_cancel₀ (inv_pos.2 hA1).ne' h

/-! ### The equation of `E_{4,R}` -/

/-- The integral of a function of at most linear growth against a lattice measure. -/
theorem integral_lattice {w : (Fin m → Site) → ℝ} (hw : HasMoment w) {f : (Fin m → Space) → ℝ} (hf : Measurable f) {A : ℝ} (hA : ∀ x : Fin m → Site, |f (unitConfig R x)| ≤ A * size x) :
    Summable (fun x : PinnedFamily Site m => |w x.1 * f (unitConfig R x.1)|) ∧ ∫ᵛ z, f z ∂•(latticeMeasure R w) = shapeIntegral R w f := by
  have hs : Summable (fun x : PinnedFamily Site m => |w x.1 * f (unitConfig R x.1)|) := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun x => ?_) (hw.mul_left A)
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (hA x.1) (abs_nonneg _)).trans_eq (by ring)
  exact ⟨hs, integral_atoms_summable hw.summable.abs (fun x : PinnedFamily Site m => unitConfig R x.1) hf hs⟩

variable {ε : ℝ} {g : ℝ≥0∞} {lam : ℝ}

/-- The equation (e.flow.E4) against a test function, in units of the length. -/
theorem quartic_equation (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) (h0 : ∀ x, 0 ≤ jumpWeight ε g lam R x) (h1 : HasSum (jumpWeight ε g lam R) 1)
    (hq : StepMoment (jumpWeight ε g lam R)) {F : (Fin 4 → Space) → ℝ} (hF : IsEvolutionTest F) :
    HasDerivAt (fun r => ∫ᵛ z, F z ∂•(latticeMeasure r (quarticRemainder ε g lam r : (Fin 4 → Site) → ℝ)))
      (R⁻¹ * (alphaExp ε * runningMass ε g lam R *
          ∑ i : Fin 4, (∫ᵛ z, ((∫ v, F (z + Pi.single i v) ∂siteLaw R (jumpWeight ε g lam R)) - F z) ∂•(latticeMeasure R (quarticRemainder ε g lam R : (Fin 4 → Site) → ℝ))) +
        (ε + 4 * massLoop ε g lam R) * (∫ᵛ z, F z ∂•(latticeMeasure R (quarticRemainder ε g lam R : (Fin 4 → Site) → ℝ))) +
        (∫ᵛ z, F z ∂•(latticeMeasure R (quarticForcing ε g lam R))) -
        ∫ᵛ z, fderiv ℝ F z z ∂•(latticeMeasure R (quarticRemainder ε g lam R : (Fin 4 → Site) → ℝ)))) R := by
  obtain ⟨A, hA0, hA, hA', -⟩ := lip_of_test hF
  have hbig {r : ℝ} (x : Fin 4 → Site) : |F (unitConfig r x)| ≤ A * size x := (hA _).trans (le_mul_of_one_le_right hA0 (one_le_size x))
  have hE := quarticRemainder_momentLip hp hR hχ
  have hm := hE.hasMoment
  have hm0 := hm.self_of_nhds
  have hi := quarticRemainder_invariant hp hR
  set w : (Fin 4 → Site) → ℝ := quarticRemainder ε g lam R with hw
  have hFc := hF.contDiff.continuous
  -- the integrals as sums
  obtain ⟨s1, e1⟩ := integral_lattice (R := R) hm0 hFc.measurable hbig
  have hD : Measurable fun z : Fin 4 → Space => fderiv ℝ F z z := ((hF.contDiff.continuous_fderiv one_ne_zero).clm_apply continuous_id).measurable
  obtain ⟨s2, e2⟩ := integral_lattice (R := R) (A := A * R⁻¹) hm0 hD fun x => by
    refine ((fderiv ℝ F _).le_opNorm _).trans ?_
    rw [unitConfig_eq, norm_smul, norm_inv, Real.norm_of_nonneg hR.le, mul_assoc]
    exact mul_le_mul (hA' _) (mul_le_mul_of_nonneg_left (norm_siteToSpace_le x) (inv_nonneg.2 hR.le)) (by positivity) hA0
  have s3 : Summable fun x : PinnedFamily Site 4 => |quarticForcing ε g lam R x.1| := (forcing_dominated hp hR hχ).summable.abs
  have s3' := LatticeOps.summable_mul_bdd s3 (g := fun x => F (unitConfig R x.1)) fun x => hA _
  have e3 : ∫ᵛ z, F z ∂•(latticeMeasure R (quarticForcing ε g lam R)) = shapeIntegral R (quarticForcing ε g lam R) F :=
    integral_atoms_summable s3 (fun x : PinnedFamily Site 4 => unitConfig R x.1) hFc.measurable s3'
  have s4 (i : Fin 4) := (integral_lattice (R := R) (hm0.jump hq hi i) hFc.measurable hbig).1
  have e4 (i : Fin 4) : ∫ᵛ z, ((∫ v, F (z + Pi.single i v) ∂siteLaw R (jumpWeight ε g lam R)) - F z) ∂•(latticeMeasure R w) =
      shapeIntegral R (jumpShape (jumpWeight ε g lam R) i w) F - shapeIntegral R w F := by
    simp only [jump_test h0 h1 hF i]
    have hJ := abs_jumpTest_le (R := R) h0 h1 hA i
    have hJm := (continuous_jumpTest (R := R) h0 h1 hF i).measurable
    obtain ⟨s5, -⟩ := integral_lattice (R := R) hm0 hJm fun x => (hJ _).trans (le_mul_of_one_le_right hA0 (one_le_size x))
    rw [shapeIntegral_jump_bounded hR hq hm0 hi hF i]
    refine Eq.trans ?_ (s5.of_abs.tsum_sub s1.of_abs)
    refine (integral_lattice (R := R) (A := 2 * A) hm0 (hJm.sub hFc.measurable) fun x => ?_).2.trans (tsum_congr fun x => mul_sub _ _ _)
    exact ((abs_sub _ _).trans (add_le_add (hJ _) (hA _))).trans (by nlinarith [one_le_size x])
  -- the derivative
  have hd (x : Fin 4 → Site) := (remainderEquations ε g lam R hp hR hχ).2.1 x
  have h := hasDerivAt_test hR hE hd hF
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [hm] with r hr
    exact (integral_lattice (R := r) hr hFc.measurable hbig).2
  · simp only [e1, e2, e3, e4]
    have H1 := (hasSum_sum fun i (_ : i ∈ (univ : Finset (Fin 4))) => (s4 i).of_abs.hasSum.sub s1.of_abs.hasSum).mul_left (alphaExp ε * runningMass ε g lam R)
    have H := (((H1.add (s1.of_abs.hasSum.mul_left (ε + 4 * massLoop ε g lam R))).add s3'.of_abs.hasSum).sub s2.of_abs.hasSum).mul_left R⁻¹
    refine Eq.trans (tsum_congr fun x => ?_) H.tsum_eq
    simp only [jumpGenerator, ← sub_mul, ← sum_mul]
    ring

end Phi44Eps.Proofs.LateFixed
