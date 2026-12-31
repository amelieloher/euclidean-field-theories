module

public import Phi44Eps.Proofs.S1314.SpecificHeat.IsingMass.Split
import Phi44Eps.Proofs.Foundations.CumulantDerivative.Derivative
import Phi44Eps.Proofs.Foundations.FerroLaw.Derivative
import Phi44Eps.Proofs.Foundations.LogLaplace.Reindex
import Phi44Eps.Proofs.S5.Field.Monotone
import Phi44Eps.Proofs.S5.FreeState.Volume
import Phi44Eps.Proofs.S5.Sources.Box
import Phi44Eps.Proofs.S5.GrowingSource.BoxLaws
import Phi44Eps.Proofs.S5.GrowingSource.LocalFunctions
import Phi44Eps.Proofs.S7.FiniteFlow.Entry
import Phi44Eps.Proofs.S9.LogZ.Box
import Phi44Eps.Proofs.S9.LogZ.BoxFlow
import Phi44Eps.Proofs.S9.LogZ.Cumulants
import Phi44Eps.Proofs.S9.LogZ.Jet

/-!
# The derivative of `log Z` in a box along a path of kernels and sources

Paper `paper/phi44eps.tex`, lines 5163, 5381 and 5404. Along a path of interaction kernels with the derivative `K` and of sources with the derivative `u` the derivative of a cumulant `W[q]` of the law in a box is
`½ ∑_{y,z} K(y-z) cum(φ(y)φ(z), q) + ∑_x u(x) W[q,δ_x]`. All sums are finite; they are written as sums over `ℤ³`, since the fields vanish outside the box.
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.SpecificHeat.IsingMass

open GrowingSource LogZ

variable {n : ℕ} {g : ℝ≥0∞} {b : ℝ} {Λ : Finset Site}

/-- A cumulant with an entry `0` vanishes. -/
private theorem cum_eq_zero {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ] [DecidableEq κ] (μ : Measure Ω) {F : κ → Ω → ℝ} (k : κ) (hk : ∀ ω, F k ω = 0) : jointCumulant μ F = 0 := by
  refine sum_eq_zero fun π _ => mul_eq_zero_of_right _ (prod_eq_zero (π.part_mem.mpr (mem_univ k)) ?_)
  have h (ω : Ω) : ∏ i ∈ π.part k, F i ω = 0 := prod_eq_zero (π.mem_part_self.mpr (mem_univ k)) (hk ω)
  simp only [h, integral_zero]

/-- The coefficients of the derivative of the exponent along the path. -/
private noncomputable def coeff (Λ : Finset Site) (K : Site → ℝ) (u : Field) : (Λ × Λ) ⊕ Λ → ℝ := Sum.elim (fun p => K (p.1.1 - p.2.1) / 2) fun x => u x.1

/-- The products and the spins in the derivative of the exponent along the path. -/
private noncomputable def entry (Λ : Finset Site) : (Λ × Λ) ⊕ Λ → Field → ℝ := Sum.elim (fun p φ => φ p.1.1 * φ p.2.1) fun x φ => φ x.1

private theorem isLocal_entry (k : (Λ × Λ) ⊕ Λ) : IsLocal (entry Λ k) := by
  rcases k with p | x
  · exact (isLocal_apply _).mul (isLocal_apply _)
  · exact isLocal_apply _

private theorem exponent_extendZero (K : Site → ℝ) (u : Field) (φ : Λ → ℝ) :
    ∑ k, coeff Λ K u k * entry Λ k (extendZero Λ φ) = ferroExponent (kernelMatrix K Λ) (fun x => u x) φ := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, ferroExponent, sum_div]
  refine congrArg₂ (· + ·) (sum_congr rfl fun x _ => ?_) (sum_congr rfl fun x _ => by simp [extendZero, coeff, entry])
  rw [sum_div]
  exact sum_congr rfl fun y _ => by
    have h1 (z : Λ) : extendZero Λ φ z = φ z := by simp [extendZero]
    simp only [kernelMatrix, coeff, entry, Sum.elim_inl, h1]
    ring

private theorem measurable_exponent (K : Site → ℝ) (u : Field) : Measurable fun φ => ∑ k, coeff Λ K u k * entry Λ k φ :=
  Finset.measurable_fun_sum _ fun k _ => (isLocal_entry k).continuous.measurable.const_mul _

private theorem isLocal_comp_extendZero {F : Field → ℝ} (hF : IsLocal F) (Λ : Finset Site) : IsLocal fun φ : Λ → ℝ => F (extendZero Λ φ) := by
  classical
  obtain ⟨hc, s, C, -, hC, hb⟩ := hF
  refine ⟨hc.comp (continuous_extendZero Λ), univ, C, fun φ φ' h => by rw [funext fun x => h x (mem_univ x)], hC, fun φ => (hb _).trans ?_⟩
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hC)) hC
  calc ∑ x ∈ s, |extendZero Λ φ x| ≤ ∑ x ∈ s ∪ Λ, |extendZero Λ φ x| := sum_le_sum_of_subset_of_nonneg subset_union_left fun _ _ _ => abs_nonneg _
    _ = ∑ x ∈ Λ, |extendZero Λ φ x| := (sum_subset subset_union_right fun x _ hx => by simp [extendZero, hx]).symm
    _ = ∑ x : Λ, |φ x| := by
      rw [← sum_coe_sort Λ]
      exact sum_congr rfl fun x _ => by simp [extendZero]

/-- The derivative as a cumulant with one more entry. -/
private theorem path_hasDerivAt (hgb : IsFerroParam g b) {J : ℝ → Site → ℝ} {h : ℝ → Field} {K : Site → ℝ} {u : Field} {t₀ : ℝ} (hJ : ∀ z, HasDerivAt (fun t => J t z) (K z) t₀)
    (hh : ∀ x, HasDerivAt (fun t => h t x) (u x) t₀) (Λ : Finset Site) (hn : 1 ≤ n) {q : Fin n → Field} (hq : ∀ i, (q i).support.Finite) :
    HasDerivAt (fun t => logZDeriv (boxLaw g b (J t) Λ (h t)) q)
      (∑ k, coeff Λ K u k * jointCumulant (boxLaw g b (J t₀) Λ (h t₀)) fun o : Option (Fin n) => o.elim (entry Λ k) fun i => fieldPairing (q i)) t₀ := by
  have hN : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hE := Sources.hasExpMoments_boxLaw hgb.1 b (J t₀) Λ (h t₀)
  have hF (i : Fin n) := isLocal_fieldPairing (hq i)
  have key := jointCumulantFamilyDerivative Field (fun t => boxLaw g b (J t) Λ (h t)) (Fin n) (fun i => fieldPairing (q i)) (fun φ => ∑ k, coeff Λ K u k * entry Λ k φ) Set.univ t₀ fun B _ => by
    have hB := isLocal_prod B hF
    have hB' := isLocal_comp_extendZero hB Λ
    have h1 := ferroLawDerivative Λ g b (fun t => kernelMatrix (J t) Λ) (fun t x => h t x) (kernelMatrix K Λ) (fun x => u x) t₀ hgb (fun x y => hJ _) (fun x => hh _) _ hB'.continuous hB'.expBounded
    rw [covariance_ferroLaw hgb.1 b _ _ hB'.continuous hB'.expBounded (continuous_ferroExponent _ _) (expBounded_ferroExponent _ _)] at h1
    have h2 := FreeState.integral_boxLaw g b (J t₀) Λ (h t₀) (F := fun φ => (∏ i ∈ B, fieldPairing (q i) φ) * ∑ k, coeff Λ K u k * entry Λ k φ) (hB.continuous.measurable.mul (measurable_exponent K u))
    simp only [exponent_extendZero] at h2
    rw [h2]
    simp only [FreeState.integral_boxLaw _ _ _ _ _ hB.continuous.measurable, FreeState.integral_boxLaw _ _ _ _ _ (measurable_exponent K u), exponent_extendZero]
    exact h1.hasDerivWithinAt
  rw [hasDerivWithinAt_univ] at key
  refine key.congr_deriv (FiniteFlow.jointCumulant_sum_entry _ _ _ _ fun k B => ?_)
  refine (isLocal_prod B fun o => ?_).integrable hE
  rcases o with _ | i
  · exact isLocal_entry k
  · exact hF i

private theorem pairCum_option (μ : Measure Field) (y z : Site) (q : Fin n → Field) :
    pairCum μ y z q = jointCumulant μ fun o : Option (Fin n) => o.elim (fun φ => φ y * φ z) fun i => fieldPairing (q i) := by
  rw [pairCum, ← LogLaplace.jointCumulant_equiv μ (finSuccEquiv n).symm]
  congr 1
  funext o φ
  rcases o with _ | i <;> simp

private theorem extendZero_of_notMem {x : Site} (hx : x ∉ Λ) (φ : Λ → ℝ) : extendZero Λ φ x = 0 := by simp [extendZero, hx]

private theorem pairCum_box_eq_zero (J : Site → ℝ) (h : Field) {q : Fin n → Field} (hq : ∀ i, (q i).support.Finite) {y z : Site} (hyz : y ∉ Λ ∨ z ∉ Λ) :
    pairCum (boxLaw g b J Λ h) y z q = 0 := by
  rw [pairCum_option, jointCumulant_boxLaw h]
  · refine cum_eq_zero _ none fun φ => ?_
    rcases hyz with hy | hy <;> simp [extendZero_of_notMem hy]
  · rintro (_ | i)
    · exact ((isLocal_apply y).mul (isLocal_apply z)).continuous.measurable
    · exact (isLocal_fieldPairing (hq i)).continuous.measurable

private theorem snoc_box_eq_zero (J : Site → ℝ) (h : Field) {q : Fin n → Field} (hq : ∀ i, (q i).support.Finite) {x : Site} (hx : x ∉ Λ) :
    logZDeriv (boxLaw g b J Λ h) (Fin.snoc (α := fun _ => Field) q (Pi.single x 1)) = 0 := by
  rw [logZDeriv_snoc, jointCumulant_boxLaw h]
  · exact cum_eq_zero _ none fun φ => (fieldPairing_single x _).trans (extendZero_of_notMem hx φ)
  · rintro (_ | i)
    · exact (isLocal_fieldPairing (finite_support_single x)).continuous.measurable
    · exact (isLocal_fieldPairing (hq i)).continuous.measurable

/-- **The derivative of a cumulant in a box along a path of kernels and sources.** -/
theorem box_hasDerivAt (hgb : IsFerroParam g b) {J : ℝ → Site → ℝ} {h : ℝ → Field} {K : Site → ℝ} {u : Field} {t₀ : ℝ} (hJ : ∀ z, HasDerivAt (fun t => J t z) (K z) t₀)
    (hh : ∀ x, HasDerivAt (fun t => h t x) (u x) t₀) (Λ : Finset Site) (hn : 1 ≤ n) {q : Fin n → Field} (hq : ∀ i, (q i).support.Finite) :
    HasDerivAt (fun t => logZDeriv (boxLaw g b (J t) Λ (h t)) q)
      ((1 / 2) * ∑' p : Site × Site, K (p.1 - p.2) * pairCum (boxLaw g b (J t₀) Λ (h t₀)) p.1 p.2 q +
        ∑' x, u x * logZDeriv (boxLaw g b (J t₀) Λ (h t₀)) (Fin.snoc (α := fun _ => Field) q (Pi.single x 1))) t₀ := by
  refine (path_hasDerivAt hgb hJ hh Λ hn hq).congr_deriv ?_
  rw [Fintype.sum_sum_type]
  congr 1
  · rw [tsum_eq_sum (s := Λ ×ˢ Λ) fun p hp => by
      rw [pairCum_box_eq_zero (J t₀) (h t₀) hq (by rwa [mem_product, not_and_or] at hp), mul_zero], sum_product, Fintype.sum_prod_type, ← sum_coe_sort Λ, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_coe_sort Λ, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [pairCum_option]
    simp only [coeff, entry, Sum.elim_inl]
    ring
  · rw [tsum_eq_sum (s := Λ) fun x hx => by rw [snoc_box_eq_zero (J t₀) (h t₀) hq hx, mul_zero], ← sum_coe_sort Λ]
    refine sum_congr rfl fun x _ => ?_
    rw [logZDeriv_snoc]
    simp only [coeff, entry, Sum.elim_inr]
    refine congrArg _ (congrArg _ (funext fun o => ?_))
    rcases o with _ | i
    · exact funext fun φ => (fieldPairing_single x.1 φ).symm
    · rfl

end Phi44Eps.Proofs.SpecificHeat.IsingMass
