module

public import Phi44.Statements.S9.ExtremalMeasures
public import Phi44.Proofs.Foundations.GPPS.Mag.Comparison
import Phi44.Proofs.Foundations.GPPS.Perc.Spins
import Phi44.Proofs.Foundations.GPPS.Limit.Box

/-! # Spin moments in the finite and infinite switching comparisons -/

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace Phi44.Proofs.GPPSMag

open Phi44.GPPS Phi44.Proofs.GPPSLimit Phi44.Proofs.GPPSPerc

@[expose] public noncomputable def oneMark (x : Site) : Moment Site := by
  classical
  exact fun z => if z = x then 1 else 0

public theorem local_monomial_moments {μ : ℕ → Measure Field} {ν : Measure Field}
    (h : ConvergesLocallyWithMoments μ ν) (S : Finset Site) (A : Moment Site) :
    Integrable (fun φ => monomial S A (restrictTo S φ)) ν ∧
      Tendsto (fun r => ∫ φ, monomial S A (restrictTo S φ) ∂μ r) atTop
        (𝓝 (∫ φ, monomial S A (restrictTo S φ) ∂ν)) := by
  classical
  have hc : Continuous (monomial S A) := by unfold monomial; fun_prop
  have hp : PolyBounded (monomial S A) := by
    refine ⟨1, ∑ u : S, A u, fun a => ?_⟩
    rw [monomial, Finset.abs_prod, one_mul, ← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
    intro u _
    rw [abs_pow]
    have hu := Finset.single_le_sum (f := fun z : S => |a z|)
      (fun z _ => abs_nonneg (a z)) (Finset.mem_univ u)
    exact pow_le_pow_left₀ (abs_nonneg _) (by linarith only [hu]) _
  exact ⟨(h S _ hc hp).1, (h S _ hc hp).2.2⟩

private theorem oneMark_monomial {U : Finset Site} {x : Site} (hx : x ∈ U) (φ : U → ℝ) :
    monomial U (oneMark x) φ = φ ⟨x, hx⟩ := by
  classical
  unfold monomial oneMark
  rw [Finset.prod_eq_single (⟨x, hx⟩ : U)]
  · simp
  · intro u _ hu
    have hne : u.val ≠ x := fun h => hu (Subtype.ext h)
    simp [hne]
  · simp

private theorem site_moments {μ : ℕ → Measure Field} {ν : Measure Field}
    (h : ConvergesLocallyWithMoments μ ν) (x : Site) :
    Tendsto (fun r => ∫ φ, φ x ∂μ r) atTop (𝓝 (∫ φ, φ x ∂ν)) := by
  have hh (φ : Field) : monomial {x} (oneMark x) (restrictTo {x} φ) = φ x :=
    oneMark_monomial (Finset.mem_singleton_self x) _
  simpa only [hh] using (local_monomial_moments h {x} (oneMark x)).2

public theorem plus_monomial_ratio {g lam : ℝ} (h : GPPSCurrentExpansion.Stmt) (hg : 0 < g)
    (r : ℕ) (A : Moment Site) :
    let U := box r
    let K := latticeCoupling U (plusBoundary r)
    (currentMass g lam U true K A / currentMass g lam U true K 0).toReal =
      ∫ φ, monomial U A (restrictTo U φ) ∂specification g lam 0 U (plusBoundary r) := by
  intro U K
  obtain ⟨_, _, hExp, hSpec, _⟩ := h g hg lam
  have hLaw := (hSpec U (plusBoundary r) (fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg r) _)).2
  obtain ⟨_, hInt, _, _, _, hEq⟩ := hExp Site U true K A
  rw [← hEq, ← hLaw]
  have hmap : Measurable (restrictTo U) := by unfold restrictTo; fun_prop
  rw [← hLaw] at hInt
  exact integral_map hmap.aemeasurable hInt.aestronglyMeasurable

private theorem plus_one_ratio {g lam : ℝ} (h : GPPSCurrentExpansion.Stmt) (hg : 0 < g)
    {r : ℕ} {x : Site} (hx : x ∈ box r) :
    let U := box r
    let K := latticeCoupling U (plusBoundary r)
    (currentMass g lam U true K (oneMark x) / currentMass g lam U true K 0).toReal =
      ∫ φ, φ x ∂specification g lam 0 U (plusBoundary r) := by
  simpa only [oneMark_monomial hx, restrictTo] using plus_monomial_ratio (lam := lam) h hg r (oneMark x)

/-- The plus two-point function bounds the product of the one-point means. -/
public theorem plus_two_point_lower {g lam : ℝ} (hExpand : GPPSCurrentExpansion.Stmt)
    (hSwitch : GPPSTangledSwitching.Stmt) (hg : 0 < g)
    {ρ : TanglingFamily} (hρ : IsTanglingLimit g lam ρ) {γ : Measure Field}
    (hγ : ConvergesLocallyWithMoments (fun r => specification g lam 0 (box r) (plusBoundary r)) γ)
    (x y : Site) :
    (∫ φ, φ x ∂γ) * (∫ φ, φ y ∂γ) ≤ ∫ φ, φ x * φ y ∂γ := by
  classical
  apply le_of_tendsto_of_tendsto ((site_moments hγ x).mul (site_moments hγ y))
    (two_point_moments hγ x y).2
  filter_upwards [eventually_mem_box x, eventually_mem_box y] with r hx hy
  let U := box r
  let K := latticeCoupling U (plusBoundary r)
  let m := currentMass g lam U true K
  have hf : oneMark x + oneMark y = pairMoment x y := by
    ext z
    simp [oneMark, pairMoment]
  have hM := (hExpand g hg lam).2.2.1 Site U true K (pairMoment x y)
  have hc := plus_mass_comparison hSwitch hg hρ U K (oneMark x) (oneMark y)
    (fun z hz => by
      have hne : z ≠ y := fun e => hz (e.symm ▸ hy)
      simp [oneMark, hne])
  change m (oneMark x) * m (oneMark y) ≤ m (oneMark x + oneMark y) * m 0 at hc
  rw [hf] at hc
  have hm := mul_le_mul_left hc ((m 0)⁻¹ * (m 0)⁻¹)
  have hi := ENNReal.mul_inv_cancel hM.2.2.1.ne' hM.2.2.2.1.ne
  have ht := ENNReal.div_ne_top hM.2.2.2.2.1.ne hM.2.2.1.ne'
  have he : (m (oneMark x) / m 0) * (m (oneMark y) / m 0) ≤ m (pairMoment x y) / m 0 := by
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
    calc
      _ = (m (oneMark x) * m (oneMark y)) * ((m 0)⁻¹ * (m 0)⁻¹) := by ac_rfl
      _ ≤ (m (pairMoment x y) * m 0) * ((m 0)⁻¹ * (m 0)⁻¹) := hm
      _ = m (pairMoment x y) * (m 0)⁻¹ := by rw [← mul_assoc, mul_assoc (m (pairMoment x y)), hi, mul_one]
  simpa only [m, U, K, ENNReal.toReal_mul, plus_one_ratio hExpand hg hx,
    plus_one_ratio hExpand hg hy, plus_current_ratio hExpand hg hx hy] using ENNReal.toReal_mono ht he

/-- Translation invariance identifies the two one-point factors. -/
public theorem mean_eq_origin {γ : Measure Field} (h : IsTranslationInvariant γ) (x : Site) :
    (∫ φ, φ x ∂γ) = ∫ φ, φ 0 ∂γ := by
  have hm : Measurable (fun φ : Field => φ 0) := measurable_pi_apply _
  have ht : Measurable (shiftField x) := by unfold shiftField; fun_prop
  have he := integral_map (μ := γ) ht.aemeasurable hm.aestronglyMeasurable
  rw [h x] at he
  simpa only [shiftField, zero_add] using he.symm

end Phi44.Proofs.GPPSMag
