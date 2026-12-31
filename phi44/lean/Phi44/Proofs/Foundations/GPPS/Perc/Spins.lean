module

public import Phi44.Proofs.Foundations.GPPS.Perc.Weights
import Phi44.Proofs.Foundations.GPPS.Cluster.Moments
import Phi44.Proofs.Foundations.GPPS.Limit.CylinderAtoms

/-! # Spin moments and the normalized finite current masses -/

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace Phi44.Proofs.GPPSPerc

open Phi44.GPPS Phi44.Proofs.GPPSLimit Phi44.Proofs.GPPSCluster

/-- Two-point integrability and convergence from the local moment limit. -/
public theorem two_point_moments {μ : ℕ → Measure Field} {ν : Measure Field}
    (h : ConvergesLocallyWithMoments μ ν) (x y : Site) :
    Integrable (fun φ => φ x * φ y) ν ∧
      Tendsto (fun r => ∫ φ, φ x * φ y ∂μ r) atTop (𝓝 (∫ φ, φ x * φ y ∂ν)) := by
  classical
  let V : Finset Site := {x, y}
  let i : V := ⟨x, by simp [V]⟩
  let j : V := ⟨y, by simp [V]⟩
  let T (a : V → ℝ) := a i * a j
  have hp : PolyBounded T := by
    refine ⟨1, 2, fun a => ?_⟩
    rw [one_mul]
    have hb (z : V) : |a z| ≤ 1 + ∑ u, |a u| := by
      have hh := Finset.single_le_sum (f := fun u : V => |a u|)
        (fun u _ => abs_nonneg (a u)) (Finset.mem_univ z)
      linarith only [hh]
    simpa only [T, abs_mul, pow_two] using
      mul_le_mul (hb i) (hb j) (abs_nonneg _) ((abs_nonneg _).trans (hb i))
  have hT := h V T ((continuous_apply i).mul (continuous_apply j)) hp
  exact ⟨hT.1, hT.2.2⟩

/-- By translation invariance the same second moment bounds all plus
two-point functions. Use the pointwise inequality 2ab ≤ a²+b². -/
public theorem two_point_upper {μ : ℕ → Measure Field} {γ : Measure Field}
    (h : ConvergesLocallyWithMoments μ γ) (hγ : IsTranslationInvariant γ) (x y : Site) :
    (∫ φ, φ x * φ y ∂γ) ≤ ∫ φ, φ 0 * φ 0 ∂γ := by
  have hI z := (two_point_moments h z z).1
  have hs (z : Site) : (∫ φ, φ z * φ z ∂γ) = ∫ φ, φ 0 * φ 0 ∂γ := by
    have hm : Measurable (fun φ : Field => φ 0 * φ 0) := by fun_prop
    have ht : Measurable (shiftField z) := by unfold shiftField; fun_prop
    have he := integral_map (μ := γ) ht.aemeasurable hm.aestronglyMeasurable
    rw [hγ z] at he
    simpa only [shiftField, zero_add] using he.symm
  have hle : (∫ φ, φ x * φ y ∂γ) ≤ ∫ φ, (φ x * φ x + φ y * φ y) / 2 ∂γ := by
    apply integral_mono (two_point_moments h x y).1 ((hI x).add (hI y) |>.div_const _)
    intro φ
    change φ x * φ y ≤ (φ x * φ x + φ y * φ y) / 2
    nlinarith only [sq_nonneg (φ x - φ y)]
  rw [integral_div, integral_add (hI x) (hI y), hs x, hs y, add_self_div_two] at hle
  exact hle

private theorem moment_monomial (U : Finset Site) {x y : Site} (hx : x ∈ U) (hy : y ∈ U)
    (φ : U → ℝ) : monomial U (pairMoment x y) φ = φ ⟨x, hx⟩ * φ ⟨y, hy⟩ := by
  classical
  have he (z : Site) (hz : z ∈ U) :
      ∏ u : U, φ u ^ (if u.val = z then 1 else 0 : ℕ) = φ ⟨z, hz⟩ := by
    rw [Finset.prod_eq_single (⟨z, hz⟩ : U)]
    · simp
    · intro u _ hu
      have hne : u.val ≠ z := fun h => hu (Subtype.ext h)
      simp [hne]
    · simp
  simp only [monomial, pairMoment, pow_add, Finset.prod_mul_distrib, he x hx, he y hy]

public theorem plus_current_ratio {g lam : ℝ} (h1 : GPPSCurrentExpansion.Stmt) (hg : 0 < g)
    {r : ℕ} {x y : Site} (hx : x ∈ box r) (hy : y ∈ box r) :
    let U := box r
    let K := latticeCoupling U (plusBoundary r)
    (currentMass g lam U true K (pairMoment x y) / currentMass g lam U true K 0).toReal =
      ∫ φ, φ x * φ y ∂specification g lam 0 U (plusBoundary r) := by
  intro U K
  obtain ⟨_, _, hExp, hSpec, _⟩ := h1 g hg lam
  have hLaw := (hSpec U (plusBoundary r) (fun z _ => by exact Real.rpow_nonneg (Nat.cast_nonneg r) _)).2
  have hM := hExp Site U true K (pairMoment x y)
  rw [← hM.2.2.2.2.2, ← hLaw]
  have hmap : Measurable (restrictTo U) := by unfold restrictTo; fun_prop
  have hprod : Measurable (monomial U (pairMoment x y)) := by
    rw [show monomial U (pairMoment x y) = (fun φ => φ ⟨x, hx⟩ * φ ⟨y, hy⟩) from
      funext (moment_monomial U hx hy)]
    fun_prop
  rw [integral_map hmap.aemeasurable hprod.aestronglyMeasurable]
  simp only [moment_monomial U hx hy, restrictTo]

public theorem free_current_ratio {g lam : ℝ} (h1 : GPPSCurrentExpansion.Stmt) (hg : 0 < g)
    {r : ℕ} (η : Field) {x y : Site} (hx : x ∈ box r) (hy : y ∈ box r) :
    let U := box r
    let K := latticeCoupling U η
    (currentMass g lam U false K (pairMoment x y) / currentMass g lam U false K 0).toReal =
      ∫ φ, φ x * φ y ∂boxGibbs g lam r := by
  intro U K
  obtain ⟨_, _, hExp, hSpec, _⟩ := h1 g hg lam
  have hLaw := (hSpec U 0 (fun _ _ => le_rfl)).2
  have hM := hExp Site U false K (pairMoment x y)
  rw [← hM.2.2.2.2.2, free_spinLaw, ← hLaw]
  have hmap : Measurable (restrictTo U) := by unfold restrictTo; fun_prop
  have hprod : Measurable (monomial U (pairMoment x y)) := by
    rw [show monomial U (pairMoment x y) = (fun φ => φ ⟨x, hx⟩ * φ ⟨y, hy⟩) from
      funext (moment_monomial U hx hy)]
    fun_prop
  rw [integral_map hmap.aemeasurable hprod.aestronglyMeasurable]
  simp only [moment_monomial U hx hy, restrictTo, boxGibbs, U]

/-- At coincident sites the finite-volume second moment is bounded below
by the second moment of the one-spin reference law. -/
public theorem free_diagonal_lower (h1 : GPPSCurrentExpansion.Stmt) {g lam : ℝ} (hg : 0 < g)
    {r : ℕ} {x : Site} (hx : x ∈ box r) :
    singleMoment g lam 2 ≤ ∫ φ, φ x * φ x ∂boxGibbs g lam r := by
  classical
  obtain ⟨hp, hmom, hExp, _⟩ := h1 g hg lam
  let : IsProbabilityMeasure (singleLaw g lam) := hp
  let U := box r
  let K := latticeCoupling U (0 : Field)
  let A := pairMoment x x
  have he : A = fun z => if z ∈ ({x} : Finset Site) then 2 else 0 := by
    ext z
    by_cases hz : z = x <;> simp [A, pairMoment, hz]
  have hweight := add_two_marks_lower hmom (Finset.singleton_subset_iff.mpr hx) (ghost := false) K
  simp only [Finset.card_singleton, pow_one, ← he] at hweight
  have hmass := ENNReal.tsum_le_tsum hweight
  rw [ENNReal.tsum_mul_left] at hmass
  change ENNReal.ofReal (singleMoment g lam 2) * currentMass g lam U false K 0 ≤
    currentMass g lam U false K A at hmass
  have hExp' := hExp Site U false K A
  have h0 := hExp'.2.2.1.ne'
  have hfin := hExp'.2.2.2.1.ne
  have hmass' := mul_le_mul_left hmass ((currentMass g lam U false K 0)⁻¹)
  rw [mul_assoc, ENNReal.mul_inv_cancel h0 hfin, mul_one, ← div_eq_mul_inv] at hmass'
  have htop : currentMass g lam U false K A / currentMass g lam U false K 0 ≠ ⊤ :=
    ENNReal.div_ne_top hExp'.2.2.2.2.1.ne h0
  have hreal := ENNReal.toReal_mono htop hmass'
  rw [ENNReal.toReal_ofReal (even_moment_pos hmom 1).le,
    free_current_ratio h1 hg 0 hx hx] at hreal
  exact hreal

end Phi44.Proofs.GPPSPerc
