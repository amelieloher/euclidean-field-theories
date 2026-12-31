module

public import Phi44Eps.Proofs.S10.Compare.Evolve
public import Phi44Eps.Proofs.S10.LateLaw.Equation
public import Phi44Eps.Statements.S10.LatticeOperations
import Phi44Eps.Proofs.S10.Calculus.Signed
import Phi44Eps.Proofs.S10.LatticeOperations.Integrals
import Phi44Eps.Proofs.S10.LateLaw.Sums

/-!
# The derivatives of lattice measures along the flow

Paper `paper/phi44eps.tex`, lines 1795–1799, 1873–1881 and 3561–3565. Weights that satisfy an equation of the form of (e.flow.E4) and (e.flow.E6) give measures with the derivative `μ̇` of (e.fix.evolution).
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.Compare

open LatticeOps KernelNorm LateFixed NormFlow

variable {m : ℕ} {R : ℝ} {q : Site → ℝ}

/-! ### Measures on sites -/

theorem siteLaw_signed (h0 : ∀ x, 0 ≤ q x) : signedDiff (siteLaw R q) 0 = siteMeasure R q := by
  have h (x : Site) : ENNReal.ofReal (-q x) • Measure.dirac (scaledSite R x) = 0 := by rw [ENNReal.ofReal_of_nonpos (by linarith [h0 x]), zero_smul]
  rw [siteMeasure, siteLaw]
  simp only [h, Measure.sum_zero]

theorem siteMeasure_conv {a b : Site → ℝ} (ha : Summable fun x => |a x|) (hb : Summable fun x => |b x|) :
    (Summable fun x => |siteConv a b x|) ∧ siteMeasure R (siteConv a b) = signedConv (siteMeasure R a) (siteMeasure R b) := by
  let e : Site × Site ≃ Site × Site :=
    { toFun := fun p => (p.1 + p.2, p.1)
      invFun := fun p => (p.2, p.1 - p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  obtain ⟨h1, h2⟩ := atoms_fiber (W := fun x y => a y * b (x - y)) (v := fun k : Site × Site => a k.1 * b k.2) (summable_mul_abs ha hb) (scaledSite R)
    (fun k => scaledSite R k.1 + scaledSite R k.2) e (fun k => by simp [e]) (fun k => by
      change _ = scaledSite R (k.1 + k.2)
      rw [scaledSite, scaledSite, scaledSite, ← smul_add]
      congr 1
      ext i
      simp [siteToSpace])
  exact ⟨h1, h2.trans (atoms_conv ha hb _ _).symm⟩

theorem site_moves {q : ℝ → Site → ℝ} (hR : 0 < R) (h : Dominated R q) : Moves R fun r => siteMeasure r (q r) :=
  ⟨Site, q, fun r x => scaledSite r x, h, fun _ => (continuousAt_inv₀ hR.ne').smul continuousAt_const, Eventually.of_forall fun _ => rfl⟩

theorem lattice_moves {w : ℝ → (Fin m → Site) → ℝ} (hR : 0 < R) (h : Dominated R fun r (x : PinnedFamily Site m) => w r x.1) : Moves R fun r => latticeMeasure r (w r) :=
  ⟨PinnedFamily Site m, _, fun r x => unitConfig r x.1, h, fun _ => (continuousAt_inv₀ hR.ne').smul continuousAt_const, Eventually.of_forall fun _ => rfl⟩

/-! ### The derivative -/

private theorem norm_unit_le (hR : 0 < R) (x : Fin m → Site) : ‖unitConfig R x‖ ≤ R⁻¹ * size x := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (inv_nonneg.2 hR.le) (size_pos x).le)).2 fun i => ?_
  have h : siteNorm (x i) ≤ familyNorm x := le_ciSup (Set.finite_range fun i => siteNorm (x i)).bddAbove i
  rw [unitConfig, scaledSite, norm_smul, norm_inv, Real.norm_of_nonneg hR.le]
  exact mul_le_mul_of_nonneg_left (h.trans (le_add_of_nonneg_left zero_le_one)) (inv_nonneg.2 hR.le)

/-- A general derivative of lattice weights. -/
theorem flowsAt_lattice (hR : 0 < R) {E : ℝ → (Fin m → Site) → ℝ} {D : (Fin m → Site) → ℝ} (hE : MomentLip R E) (hd : ∀ x, HasDerivAt (fun r => E r x) (R⁻¹ * D x) R)
    (hD : Summable fun x : PinnedFamily Site m => |D x.1|) : FlowsAt R (fun r => latticeMeasure r (E r)) (latticeMeasure R D) := fun F hF => by
  obtain ⟨A, hA'⟩ := hF.bounded
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA' 0).1
  have hA (z : Fin m → Space) : |F z| ≤ A := (hA' z).1
  have hbig {r : ℝ} (x : Fin m → Site) : |F (unitConfig r x)| ≤ A * size x := (hA _).trans (le_mul_of_one_le_right hA0 (one_le_size x))
  have hm := hE.hasMoment
  have hFc := hF.contDiff.continuous
  obtain ⟨s2, e2⟩ := integral_lattice (R := R) (A := A * R⁻¹) hm.self_of_nhds (continuous_radial hF).measurable fun x => by
    refine ((fderiv ℝ F _).le_opNorm _).trans ?_
    rw [mul_assoc]
    exact mul_le_mul (hA' _).2 (norm_unit_le hR x) (norm_nonneg _) hA0
  have s3 := summable_mul_bdd hD (g := fun x => F (unitConfig R x.1)) fun x => hA _
  have e3 : ∫ᵛ z, F z ∂•(latticeMeasure R D) = shapeIntegral R D F := integral_atoms_summable hD (fun x : PinnedFamily Site m => unitConfig R x.1) hFc.measurable s3
  refine ((hasDerivAt_test hR hE hd hF).congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [hm] with r hr
    exact (integral_lattice (R := r) hr hFc.measurable hbig).2
  · rw [e2, e3]
    exact ((s3.of_abs.hasSum.sub s2.of_abs.hasSum).mul_left R⁻¹).tsum_eq

private theorem tsum_combine {X : Type*} {J : Fin m → X → ℝ} {e f F : X → ℝ} (a b : ℝ) (hJ : ∀ i, Summable fun x => J i x * F x) (he : Summable fun x => e x * F x)
    (hf : Summable fun x => f x * F x) :
    ∑' x, (a * ∑ i, (J i x - e x) + b * e x + f x) * F x = a * ∑ i, (∑' x, J i x * F x - ∑' x, e x * F x) + b * ∑' x, e x * F x + ∑' x, f x * F x := by
  have H1 := (hasSum_sum fun i (_ : i ∈ (univ : Finset (Fin m))) => (hJ i).hasSum.sub he.hasSum).mul_left a
  rw [← ((H1.add (he.hasSum.mul_left b)).add hf.hasSum).tsum_eq]
  refine tsum_congr fun x => ?_
  have h : ∑ i, (J i x * F x - e x * F x) = (∑ i, (J i x - e x)) * F x := by simp only [← sub_mul, ← sum_mul]
  rw [h]
  ring

private theorem abs_le_size {F : (Fin m → Space) → ℝ} {A : ℝ} (hA0 : 0 ≤ A) (hA : ∀ z, |F z| ≤ A) (x : Fin m → Site) : |F (unitConfig R x)| ≤ A * size x :=
  (hA _).trans (le_mul_of_one_le_right hA0 (one_le_size x))

private theorem jump_difference [NeZero m] (hR : 0 < R) (h0 : ∀ x, 0 ≤ q x) (h1 : HasSum q 1) (hq : StepMoment q) {w : (Fin m → Site) → ℝ} (hm0 : HasMoment w) (hi : Invariant w)
    {F : (Fin m → Space) → ℝ} (hF : IsEvolutionTest F) {A : ℝ} (hA0 : 0 ≤ A) (hA : ∀ z, |F z| ≤ A) (i : Fin m) :
    ∫ᵛ z, ((∫ v, F (z + Pi.single i v) ∂siteLaw R q) - F z) ∂•(latticeMeasure R w) = shapeIntegral R (jumpShape q i w) F - shapeIntegral R w F := by
  have hFc := hF.contDiff.continuous
  obtain ⟨s1, -⟩ := integral_lattice (R := R) hm0 hFc.measurable (abs_le_size hA0 hA)
  simp only [jump_test h0 h1 hF i]
  have hJ := abs_jumpTest_le (R := R) h0 h1 hA i
  have hJm := (continuous_jumpTest (R := R) h0 h1 hF i).measurable
  obtain ⟨s5, -⟩ := integral_lattice (R := R) hm0 hJm (abs_le_size hA0 hJ)
  rw [shapeIntegral_jump_bounded hR hq hm0 hi hF i]
  refine Eq.trans ?_ (s5.of_abs.tsum_sub s1.of_abs)
  refine (integral_lattice (R := R) (A := 2 * A) hm0 (hJm.sub hFc.measurable) fun x => ?_).2.trans (tsum_congr fun x => mul_sub _ _ _)
  exact ((abs_sub _ _).trans (add_le_add (hJ _) (hA _))).trans (by nlinarith [one_le_size x])

/-- The right side of the equation of the weights. -/
private noncomputable def rightSide (q : Site → ℝ) (a b : ℝ) (w F₀ : (Fin m → Site) → ℝ) (x : Fin m → Site) : ℝ := a * ∑ i, (jumpShape q i w x - w x) + b * w x + F₀ x

private theorem summable_rightSide [NeZero m] (hq : StepMoment q) {w : (Fin m → Site) → ℝ} (hm0 : HasMoment w) (hi : Invariant w) (a b : ℝ) {F₀ : (Fin m → Site) → ℝ}
    (hF₀ : Summable fun x : PinnedFamily Site m => |F₀ x.1|) : Summable fun x : PinnedFamily Site m => |rightSide q a b w F₀ x.1| := by
  have h1 : Summable fun x : PinnedFamily Site m => ∑ i, (jumpShape q i w x.1 - w x.1) := summable_sum fun i _ => (hm0.jump hq hi i).summable.sub hm0.summable
  exact (((h1.mul_left a).add (hm0.summable.mul_left b)).add hF₀.of_abs).abs

private theorem integral_shape {w : (Fin m → Site) → ℝ} (hw : Summable fun x : PinnedFamily Site m => |w x.1|) {F : (Fin m → Space) → ℝ} (hF : Continuous F) {A : ℝ} (hA : ∀ z, |F z| ≤ A) :
    (Summable fun x : PinnedFamily Site m => w x.1 * F (unitConfig R x.1)) ∧ ∫ᵛ z, F z ∂•(latticeMeasure R w) = ∑' x : PinnedFamily Site m, w x.1 * F (unitConfig R x.1) :=
  ⟨(summable_mul_bdd hw fun _ => hA _).of_abs, integral_atoms hw (fun x : PinnedFamily Site m => unitConfig R x.1) hF.measurable hA⟩

private theorem integral_rightSide [NeZero m] (hR : 0 < R) (h0 : ∀ x, 0 ≤ q x) (h1 : HasSum q 1) (hq : StepMoment q) {w : (Fin m → Site) → ℝ} (hm0 : HasMoment w) (hi : Invariant w) (a b : ℝ)
    {F₀ : (Fin m → Site) → ℝ} (hF₀ : Summable fun x : PinnedFamily Site m => |F₀ x.1|) {F : (Fin m → Space) → ℝ} (hF : IsEvolutionTest F) {A : ℝ} (hA0 : 0 ≤ A) (hA : ∀ z, |F z| ≤ A) :
    ∫ᵛ z, F z ∂•(latticeMeasure R (rightSide q a b w F₀)) = ∫ᵛ z, F z ∂•(jumps (siteMeasure R q) a (latticeMeasure R w) + b • latticeMeasure R w + latticeMeasure R F₀) := by
  have hFc := hF.contDiff.continuous
  have := siteLaw_probability (R := R) h0 h1
  obtain ⟨s1, e1⟩ := integral_shape (R := R) hm0.summable.abs hFc hA
  obtain ⟨s2, e2⟩ := integral_shape (R := R) hF₀ hFc hA
  have s3 (i : Fin m) := (integral_shape (R := R) (hm0.jump hq hi i).summable.abs hFc hA).1
  have e3 := (integral_shape (R := R) (summable_rightSide hq hm0 hi a b hF₀) hFc hA).2
  rw [integral_add_bdd _ _ hFc.measurable hA, integral_add_bdd _ _ hFc.measurable hA, integral_smul_signed, ← siteLaw_signed h0, integral_jumps _ _ _ hFc hA,
    sum_congr rfl fun i _ => jump_difference hR h0 h1 hq hm0 hi hF hA0 hA i, e1, e2, e3]
  exact tsum_combine a b s3 s1 s2

/-- **The equation (e.fix.evolution) for lattice weights.** -/
theorem flowsAt_jumps [NeZero m] (hR : 0 < R) (h0 : ∀ x, 0 ≤ q x) (h1 : HasSum q 1) (hq : StepMoment q) {E : ℝ → (Fin m → Site) → ℝ} (hE : MomentLip R E) (hi : Invariant (E R)) {a b : ℝ}
    {F₀ : (Fin m → Site) → ℝ} (hF₀ : Summable fun x : PinnedFamily Site m => |F₀ x.1|)
    (hd : ∀ x, HasDerivAt (fun r => E r x) (R⁻¹ * (a * ∑ i, (jumpShape q i (E R) x - E R x) + b * E R x + F₀ x)) R) :
    FlowsAt R (fun r => latticeMeasure r (E r)) (jumps (siteMeasure R q) a (latticeMeasure R (E R)) + b • latticeMeasure R (E R) + latticeMeasure R F₀) := fun F hF => by
  have hm0 := hE.hasMoment.self_of_nhds
  obtain ⟨A, hA'⟩ := hF.bounded
  have key := integral_rightSide hR h0 h1 hq hm0 hi a b hF₀ hF ((abs_nonneg _).trans (hA' 0).1) fun z => (hA' z).1
  have h := flowsAt_lattice (D := rightSide q a b (E R) F₀) hR hE hd (summable_rightSide hq hm0 hi a b hF₀) F hF
  rw [key] at h
  exact h

end Phi44Eps.Proofs.Compare
