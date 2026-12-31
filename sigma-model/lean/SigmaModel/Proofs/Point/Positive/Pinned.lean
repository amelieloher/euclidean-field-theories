module

public import SigmaModel.Proofs.Point.Positive.Phase
public import SigmaModel.Proofs.Point.Positive.Exponential
public import SigmaModel.Proofs.Drift.TorusIntegrals.PinnedMeasure
public import Mathlib.MeasureTheory.Integral.Pi

/-! # Pinned ferromagnetic phase moments for PointPositive (L7811) -/

public section

open MeasureTheory Finset
open scoped ComplexConjugate

namespace SigmaModel.PointPositive

noncomputable section

variable {n : ℕ} {X B : Type} [Fintype X] [DecidableEq X] [Fintype B]

/-- The pole along a coordinate axis. -/
def axisSpin (a : Fin n) : Sph n :=
  ⟨EuclideanSpace.single a 1, by simp [PiLp.norm_single]⟩

theorem phase_axisSpin (a b : Fin n) (hab : a ≠ b) : phase a b (axisSpin a) = 1 := by
  simp [phase, axisSpin, hab.symm]

private theorem phaseCoordinate_axis (a b : Fin n) (hab : a ≠ b) (i : Fin n) :
    phaseCoordinate a b i (axisSpin a) = if i = a ∨ i = b then 1 else 0 := by
  by_cases ha : i = a <;> by_cases hb : i = b <;>
    simp [phaseCoordinate, phase, axisSpin, ha, hb, hab.symm]

private def pinnedCoordinate (a b : Fin n) (x : X) (z : X × Fin n)
    (q : Config (DriftTorus.FreeSites x) n) : ℂ :=
  phaseCoordinate a b z.2 (DriftTorus.insertPin x (axisSpin a) q z.1)

omit [Fintype X] in
private theorem continuous_pinnedCoordinate (a b : Fin n) (x : X) (z : X × Fin n) :
    Continuous (pinnedCoordinate a b x z) :=
  (continuous_phaseCoordinate a b z.2).comp (continuous_subtype_val.comp
    ((continuous_apply z.1).comp (DriftTorus.continuous_insertPin x (axisSpin a))))

private theorem pinned_monomial (a b : Fin n) (hab : a ≠ b) (x : X)
    (k : X × Fin n → ℕ) :
    0 ≤ (∫ q, monomial (pinnedCoordinate a b x) k q ∂
        productUnif (DriftTorus.FreeSites x) n).re := by
  classical
  let f (y : X) (v : Sph n) := ∏ i, phaseCoordinate a b i v ^ k (y, i)
  let g (q : Config (DriftTorus.FreeSites x) n) := DriftTorus.insertPin x (axisSpin a) q
  have he (q : Config (DriftTorus.FreeSites x) n) :
      monomial (pinnedCoordinate a b x) k q =
        f x (axisSpin a) * ∏ y : DriftTorus.FreeSites x, f y (q y) := by
    rw [monomial, ← univ_product_univ, prod_product]
    change (∏ y, f y (g q y)) = _
    rw [← mul_prod_erase _ _ (mem_univ x)]
    have hx : g q x = axisSpin a := by simp [g, DriftTorus.insertPin]
    rw [hx]
    congr 1
    rw [prod_subtype (p := fun y => y ≠ x) (univ.erase x)
      (fun y => by simp) (fun y => f y (g q y))]
    exact prod_congr rfl fun y _ => by simp [g, DriftTorus.insertPin, y.property]
  simp_rw [he]
  rw [integral_const_mul]
  let : IsFiniteMeasure (sphUnif n) := isFiniteMeasure_normalize _
  rw [productUnif, integral_fintype_prod_eq_prod]
  have hfx : ∃ r : ℝ, 0 ≤ r ∧ f x (axisSpin a) = (r : ℂ) := by
    refine ⟨∏ i, (if i = a ∨ i = b then (1 : ℝ) else 0) ^ k (x, i),
      prod_nonneg fun i _ => pow_nonneg (by split_ifs <;> norm_num) _, ?_⟩
    simp only [f, phaseCoordinate_axis a b hab]
    push_cast
    exact prod_congr rfl fun i _ => by split_ifs <;> simp
  obtain ⟨r, hr, hfx⟩ := hfx
  choose s hs hval using fun y : DriftTorus.FreeSites x =>
    integral_phaseMonomial a b hab (fun i => k (y, i))
  rw [hfx]
  simp_rw [show ∀ y : DriftTorus.FreeSites x,
    (∫ v, f y v ∂sphUnif n) = (s y : ℂ) from hval]
  rw [← Complex.ofReal_prod, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_nonneg hr (prod_nonneg fun y _ => hs y)

private def phaseWeight (a b i : Fin n) : ℝ := if i = a ∨ i = b then 1 / 2 else 1

private theorem inner_phase (a b : Fin n) (hab : a ≠ b) (v w : Amb n) :
    (inner ℝ v w : ℂ) = ∑ i, (phaseWeight a b i : ℂ) *
      (phaseCoordinate a b i v * phaseCoordinate a b (Equiv.swap a b i) w) := by
  let S := (univ.erase a).erase b
  have splitSum (f : Fin n → ℂ) :
      (∑ i, f i) = (∑ i ∈ S, f i) + f b + f a := by
    rw [sum_erase_add _ _ (mem_erase.mpr ⟨hab.symm, mem_univ b⟩),
      sum_erase_add _ _ (mem_univ a)]
  simp only [PiLp.inner_apply, Real.inner_apply, Complex.ofReal_sum, Complex.ofReal_mul]
  rw [splitSum, splitSum (fun i => (phaseWeight a b i : ℂ) *
    (phaseCoordinate a b i v * phaseCoordinate a b (Equiv.swap a b i) w))]
  have hS : (∑ i ∈ S, (phaseWeight a b i : ℂ) *
      (phaseCoordinate a b i v * phaseCoordinate a b (Equiv.swap a b i) w)) =
      ∑ i ∈ S, (w i : ℂ) * (v i : ℂ) := by
    refine sum_congr rfl fun i hi => ?_
    have ha := ne_of_mem_erase (mem_of_mem_erase hi)
    have hb := ne_of_mem_erase hi
    simp [phaseWeight, phaseCoordinate, Equiv.swap_apply_of_ne_of_ne ha hb, ha, hb, mul_comm]
  rw [hS]
  simp [phaseWeight, phaseCoordinate, Equiv.swap_apply_left, Equiv.swap_apply_right,
    hab, hab.symm, phase, map_add, map_mul, Complex.conj_I]
  have hcomm : (∑ i ∈ S, (v i : ℂ) * (w i : ℂ)) =
      ∑ i ∈ S, (w i : ℂ) * (v i : ℂ) := sum_congr rfl fun i _ => mul_comm _ _
  rw [hcomm]
  ring_nf
  rw [Complex.I_sq]
  ring

private theorem monomial_single {Ω J : Type} [Fintype J] [DecidableEq J]
    (f : J → Ω → ℂ) (j : J) (l : ℕ) (q : Ω) : monomial f (Pi.single j l) q = f j q ^ l := by
  unfold monomial
  rw [Fintype.prod_eq_single j]
  · rw [Pi.single_eq_same]
  · intro i hi
    rw [Pi.single_eq_of_ne hi, pow_zero]

/-- The unnormalized ferromagnetic interaction on a finite graph with weighted edges. -/
@[expose] def interaction (s t : B → X) (c : B → ℝ) (q : Config X n) : ℝ :=
  ∑ i, c i * inner ℝ (q (s i) : Amb n) (q (t i) : Amb n)

omit [DecidableEq X] [Fintype X] in
theorem continuous_interaction (s t : B → X) (c : B → ℝ) :
    Continuous (interaction (n := n) s t c) := by
  unfold interaction
  fun_prop

/-- The phase test has nonnegative weighted mean on a graph with ferromagnetic edges,
when one spin is pinned to the first coordinate axis. -/
theorem pinned_phase_nonneg (a b : Fin n) (hab : a ≠ b) (x y : X) (l : ℕ)
    (s t : B → X) (c : B → ℝ) (hc : ∀ i, 0 ≤ c i) :
    0 ≤ ∫ q : Config (DriftTorus.FreeSites x) n,
      Real.exp (interaction s t c (DriftTorus.insertPin x (axisSpin a) q)) *
        (phase a b (DriftTorus.insertPin x (axisSpin a) q y) ^ l).re ∂
          productUnif (DriftTorus.FreeSites x) n := by
  classical
  let μ := productUnif (DriftTorus.FreeSites x) n
  let f := pinnedCoordinate a b x
  let E (q : Config (DriftTorus.FreeSites x) n) :=
    interaction s t c (DriftTorus.insertPin x (axisSpin a) q)
  let C (i : B × Fin n) := c i.1 * phaseWeight a b i.2
  let K (i : B × Fin n) : X × Fin n → ℕ :=
    Pi.single (s i.1, i.2) 1 + Pi.single (t i.1, Equiv.swap a b i.2) 1
  have hE : Continuous E :=
    (continuous_interaction s t c).comp (DriftTorus.continuous_insertPin x (axisSpin a))
  have hC (i : B × Fin n) : 0 ≤ C i := by
    unfold C phaseWeight
    exact mul_nonneg (hc _) (by split_ifs <;> norm_num)
  have he (q : Config (DriftTorus.FreeSites x) n) :
      (E q : ℂ) = ∑ i, (C i : ℂ) * monomial f (K i) q := by
    simp only [E, interaction, Complex.ofReal_sum, Complex.ofReal_mul,
      inner_phase a b hab, mul_sum, Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [C, K, monomial_add, monomial_single, pow_one, Complex.ofReal_mul]
    unfold f pinnedCoordinate
    ring
  let : IsFiniteMeasure (sphUnif n) := isFiniteMeasure_normalize _
  let : IsFiniteMeasure μ := by unfold μ productUnif; infer_instance
  have hp := integral_exp_monomial_nonneg μ f (continuous_pinnedCoordinate a b x)
      (pinned_monomial a b hab x) E hE C hC K he (Pi.single (y, a) l)
  simp only [monomial_single, f, pinnedCoordinate, phaseCoordinate, ite_true] at hp
  let G (q : Config (DriftTorus.FreeSites x) n) :=
    (Real.exp (E q) : ℂ) * phase a b (DriftTorus.insertPin x (axisSpin a) q y) ^ l
  have hpcont : Continuous (fun q : Config (DriftTorus.FreeSites x) n =>
      phase a b (DriftTorus.insertPin x (axisSpin a) q y)) := by
    have h := continuous_pinnedCoordinate a b x (y, a)
    change Continuous (fun q : Config (DriftTorus.FreeSites x) n =>
      phaseCoordinate a b a (DriftTorus.insertPin x (axisSpin a) q y)) at h
    simpa only [phaseCoordinate, ite_true] using h
  have hG : Continuous G := (Complex.continuous_ofReal.comp hE.rexp).mul (hpcont.pow l)
  have hGi := hG.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  change 0 ≤ Complex.reCLM (∫ q, G q ∂μ) at hp
  rw [← Complex.reCLM.integral_comp_comm hGi] at hp
  have hRe (q : Config (DriftTorus.FreeSites x) n) :
      Complex.reCLM (G q) = Real.exp (E q) *
        (phase a b (DriftTorus.insertPin x (axisSpin a) q y) ^ l).re := by
    change (G q).re = _
    simp only [G, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  simpa only [hRe, E, μ] using hp

end

end SigmaModel.PointPositive
