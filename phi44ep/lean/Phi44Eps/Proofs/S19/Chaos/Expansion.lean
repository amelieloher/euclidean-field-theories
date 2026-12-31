module

public import Phi44Eps.Proofs.S19.Chaos.Gaussian
public import Phi44Eps.Proofs.S19.Chaos.Modes
import Phi44Eps.Proofs.S7.Flow.Signs
import Mathlib.MeasureTheory.Integral.Pi

/-!
# The linear and the quadratic part of `Ψ`

Paper `paper/phi44eps.tex`, lines 8449–8456. `Y(t)` is a polynomial of degree two in `k̃(t)`, and the conditional mean given `k̃(0) = q` replaces `k̃(t)` by `e^{-t𝒮} q` in the Wick ordered polynomial. So `Ψ(q)` is the sum of a linear and a Wick
ordered quadratic form in `q`, whose kernels are the images of the kernels `kerOne` and `kerTwo` of `Y₁` and `Y₂` under the operation `Model.op` (`Psi_eq`).
-/

public section

open MeasureTheory Finset
open scoped Matrix

namespace Phi44Eps.Proofs.Chaos

open BlockSymbol

variable {B : UpperBlock} {C₀ c₀ : ℝ}

theorem V₂_swap (B : UpperBlock) (x y z w : TorusSite B.N) : B.V₂ ![x, y, z, w] = B.V₂ ![x, y, w, z] := by
  have e : (![x, y, w, z] : Fin 4 → TorusSite B.N) = ![x, y, z, w] ∘ Equiv.swap (2 : Fin 4) 3 := by
    funext i
    fin_cases i <;> rfl
  rw [e]
  exact (FlowEquations.signedCumulant_comp_equiv (B.law 0) (Equiv.swap (2 : Fin 4) 3) ![x, y, z, w]).symm

/-- The kernel of `Y₁` (line 8453). -/
@[expose] noncomputable def kerOne (B : UpperBlock) (v h : B.Fld) (x w : TorusSite B.N) : ℝ := ∑ y, v y * (B.d * ∑ z, B.V₂ ![x, y, z, w] * h z)

/-- The kernel of `Y₂` (line 8454). -/
@[expose] noncomputable def kerTwo (B : UpperBlock) (v : B.Fld) (x : TorusSite B.N) (j : TorusSite B.N × TorusSite B.N) : ℝ := ∑ y, v y * (B.d / 2 * B.V₂ ![x, y, j.1, j.2])

theorem kerTwo_swap (B : UpperBlock) (v : B.Fld) (x z w : TorusSite B.N) : kerTwo B v x (z, w) = kerTwo B v x (w, z) := by
  simp only [kerTwo, V₂_swap B x _ z w]

/-- The polynomial `𝒬₂(h + k) v`. -/
private theorem Q₂_eq (B : UpperBlock) (v h k : B.Fld) (x : TorusSite B.N) :
    (B.Q₂ (h + k) *ᵥ v) x = (B.Q₂ h *ᵥ v) x + (∑ w, kerOne B v h x w * k w + ∑ j, kerTwo B v x j * (k j.1 * k j.2)) := by
  have h1 : ∑ w, kerOne B v h x w * k w = ∑ y, B.d * (∑ z, ∑ w, B.V₂ ![x, y, z, w] * h z * k w) * v y := by
    simp only [kerOne, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_comm (f := fun z w => B.V₂ ![x, y, z, w] * h z * k w), mul_sum, sum_mul]
    refine sum_congr rfl fun w _ => ?_
    rw [← sum_mul]
    ring
  have h2 : ∑ j, kerTwo B v x j * (k j.1 * k j.2) = ∑ y, B.d / 2 * (∑ z, ∑ w, B.V₂ ![x, y, z, w] * k z * k w) * v y := by
    simp only [kerTwo, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [Fintype.sum_prod_type, mul_sum, sum_mul]
    refine sum_congr rfl fun z _ => ?_
    rw [mul_sum, sum_mul]
    exact sum_congr rfl fun w _ => by ring
  rw [h1, h2, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  have h3 : ∑ z, ∑ w, B.V₂ ![x, y, z, w] * k z * h w = ∑ z, ∑ w, B.V₂ ![x, y, z, w] * h z * k w := by
    rw [sum_comm]
    exact sum_congr rfl fun w _ => sum_congr rfl fun z _ => by rw [V₂_swap]; ring
  have h4 : ∑ z, ∑ w, B.V₂ ![x, y, z, w] * (h + k) z * (h + k) w = ∑ z, ∑ w, B.V₂ ![x, y, z, w] * h z * h w + ∑ z, ∑ w, B.V₂ ![x, y, z, w] * h z * k w +
      (∑ z, ∑ w, B.V₂ ![x, y, z, w] * k z * h w + ∑ z, ∑ w, B.V₂ ![x, y, z, w] * k z * k w) := by
    simp only [← sum_add_distrib]
    exact sum_congr rfl fun z _ => sum_congr rfl fun w _ => by rw [Pi.add_apply, Pi.add_apply]; ring
  simp only [UpperBlock.Q₂]
  rw [h4, h3]
  ring

/-- The polynomial minus its mean, for a linear image of the field. -/
private theorem centred_eq (hB : BlockFacts C₀ c₀ B) (hS : IsUnit B.S.det) (v h q : B.Fld) (E : B.Mat) (x : TorusSite B.N) :
    (B.Q₂ (h + E *ᵥ q) *ᵥ v) x - ∫ q', (B.Q₂ (h + E *ᵥ q') *ᵥ v) x ∂B.gauss =
      ∑ u, (∑ i, kerOne B v h x i * E i u) * q u + ∑ j, (∑ i, kerTwo B v x i * (E i.1 j.1 * E i.2 j.2)) * wick (cov B) q j := by
  have hC := cov_posSemidef hB hS
  have h1 (q : B.Fld) : (B.Q₂ (h + E *ᵥ q) *ᵥ v) x =
      (B.Q₂ h *ᵥ v) x + (∑ u, (∑ i, kerOne B v h x i * E i u) * q u + ∑ j : TorusSite B.N × TorusSite B.N, (∑ i, kerTwo B v x i * (E i.1 j.1 * E i.2 j.2)) * (q j.1 * q j.2)) := by
    rw [Q₂_eq]
    congr 2
    · simp only [Matrix.mulVec, dotProduct, mul_sum, sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun u _ => sum_congr rfl fun i _ => by ring
    · simp only [Matrix.mulVec, dotProduct, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [Fintype.sum_prod_type, ← sum_mul, sum_mul_sum, mul_sum]
      refine sum_congr rfl fun u _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun w _ => by ring
  have i1 : Integrable (fun q : B.Fld => ∑ u, (∑ i, kerOne B v h x i * E i u) * q u) (centredGaussian (cov B)) := integrable_finsetSum _ fun u _ => (integrable_one _ u).const_mul _
  have i2 : Integrable (fun q : B.Fld => ∑ j : TorusSite B.N × TorusSite B.N, (∑ i, kerTwo B v x i * (E i.1 j.1 * E i.2 j.2)) * (q j.1 * q j.2)) (centredGaussian (cov B)) :=
    integrable_finsetSum _ fun j _ => (integrable_two _ j.1 j.2).const_mul _
  have i12 : Integrable (fun q : B.Fld => ∑ u, (∑ i, kerOne B v h x i * E i u) * q u +
      ∑ j : TorusSite B.N × TorusSite B.N, (∑ i, kerTwo B v x i * (E i.1 j.1 * E i.2 j.2)) * (q j.1 * q j.2)) (centredGaussian (cov B)) := i1.add i2
  have hP : IsProbabilityMeasure (centredGaussian (cov B)) := isProbabilityMeasure_gauss _
  have h2 : ∫ q', (B.Q₂ (h + E *ᵥ q') *ᵥ v) x ∂B.gauss = (B.Q₂ h *ᵥ v) x + ∑ j : TorusSite B.N × TorusSite B.N, (∑ i, kerTwo B v x i * (E i.1 j.1 * E i.2 j.2)) * cov B j.1 j.2 := by
    change ∫ q', _ ∂centredGaussian (cov B) = _
    simp only [h1]
    rw [integral_add (integrable_const _) i12, integral_add i1 i2, integral_const, probReal_univ, one_smul,
      integral_finsetSum _ fun u _ => (integrable_one _ u).const_mul _, integral_finsetSum _ fun j _ => (integrable_two _ j.1 j.2).const_mul _]
    simp only [integral_const_mul, integral_one, integral_two hC, mul_zero, sum_const_zero, zero_add]
  rw [h1, h2]
  simp only [wick, mul_sub, sum_sub_distrib]
  ring

/-- `Y(0)` (line 8359). -/
private theorem Y_eq (hB : BlockFacts C₀ c₀ B) (hS : IsUnit B.S.det) (h v q : B.Fld) (x : TorusSite B.N) :
    B.Y h v q x = ∑ u, kerOne B (B.vbar v) (B.hbar h) x u * q u + ∑ j, kerTwo B (B.vbar v) x j * wick (cov B) q j := by
  have h1 := centred_eq hB hS (B.vbar v) (B.hbar h) q 1 x
  have e1 (u : TorusSite B.N) : ∑ i, kerOne B (B.vbar v) (B.hbar h) x i * (1 : B.Mat) i u = kerOne B (B.vbar v) (B.hbar h) x u := by
    simp [Matrix.one_apply]
  have e2 (j : TorusSite B.N × TorusSite B.N) : ∑ i, kerTwo B (B.vbar v) x i * ((1 : B.Mat) i.1 j.1 * (1 : B.Mat) i.2 j.2) = kerTwo B (B.vbar v) x j := by
    rw [sum_eq_single j]
    · rw [Matrix.one_apply_eq, Matrix.one_apply_eq, mul_one, mul_one]
    · intro i _ hi
      by_cases h2 : i.1 = j.1
      · rw [Matrix.one_apply_ne fun h3 => hi (Prod.ext h2 h3), mul_zero, mul_zero]
      · rw [Matrix.one_apply_ne h2, zero_mul, mul_zero]
    · exact fun h => absurd (mem_univ j) h
  simp only [Matrix.one_mulVec, e1, e2] at h1
  exact h1

private theorem Ymean_eq (hB : BlockFacts C₀ c₀ B) (hS : IsUnit B.S.det) (h v q : B.Fld) (t : ℝ) (x : TorusSite B.N) :
    B.Ymean h v t q x = ∑ u, (∑ i, kerOne B (B.vbar v) (B.hbar h) x i * heat B t i u) * q u +
      ∑ j, (∑ i, kerTwo B (B.vbar v) x i * (heat B t i.1 j.1 * heat B t i.2 j.2)) * wick (cov B) q j :=
  centred_eq hB hS (B.vbar v) (B.hbar h) q (heat B t) x

/-- **The two parts of `Ψ`** (line 8449). -/
theorem Psi_eq (hB : BlockFacts C₀ c₀ B) (hS : IsUnit B.S.det) (hSi : ∀ x y, 0 ≤ B.S⁻¹ x y) (h v q : B.Fld) (x : TorusSite B.N) :
    B.Ψ h v q x = ∑ u, (modelOne hB hS hSi).op (kerOne B (B.vbar v) (B.hbar h)) x u * q u + ∑ j, (modelTwo hB hS hSi).op (kerTwo B (B.vbar v)) x j * wick (cov B) q j := by
  set K₁ := kerOne B (B.vbar v) (B.hbar h) with hK₁
  set K₂ := kerTwo B (B.vbar v) with hK₂
  -- the components of the integrand
  have hI (F : ℝ → TorusSite B.N → ℝ) (hF : ∀ (f : ℝ → ℝ), Continuous f → (∀ t, 0 < t → |f t| ≤ 1) → ∀ a, IntegrableOn (fun t => F t a * f t) (Set.Ioi 0)) (a : TorusSite B.N) :
      IntegrableOn (fun t => F t a * B.Ymean h v t q a) (Set.Ioi 0) := by
    have e : (fun t => F t a * B.Ymean h v t q a) = fun t => ∑ u, ∑ i, F t a * heat B t i u * (K₁ a i * q u) + ∑ j, ∑ i, F t a * (heat B t i.1 j.1 * heat B t i.2 j.2) * (K₂ a i * wick (cov B) q j) := by
      funext t
      rw [Ymean_eq hB hS, mul_add, mul_sum, mul_sum]
      congr 1
      · refine sum_congr rfl fun u _ => ?_
        rw [sum_mul, mul_sum]
        exact sum_congr rfl fun i _ => by ring
      · refine sum_congr rfl fun u _ => ?_
        rw [sum_mul, mul_sum]
        exact sum_congr rfl fun i _ => by ring
    rw [e]
    exact (integrable_finsetSum _ fun u _ => integrable_finsetSum _ fun i _ => (hF _ (heat_bounds hB i u).1 (heat_bounds hB i u).2 a).mul_const _).add
      (integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun i _ => (hF _ (heat_mul_bounds hB i j).1 (heat_mul_bounds hB i j).2 a).mul_const _)
  have h1 (b : TorusSite B.N) : Integrable (fun t => (NormedSpace.exp (-t • B.S) *ᵥ B.Ymean h v t q) b) (volume.restrict (Set.Ioi 0)) :=
    integrable_finsetSum _ fun a _ => hI (fun t => heat B t b) (fun f hf hf1 a => integrableOn_heat hB b a hf hf1) a
  have h2 : ((1 - B.S) *ᵥ ∫ t in Set.Ioi (0 : ℝ), NormedSpace.exp (-t • B.S) *ᵥ B.Ymean h v t q) x = ∫ t in Set.Ioi (0 : ℝ), ∑ a, heatW B t x a * B.Ymean h v t q a := by
    rw [Matrix.mulVec, dotProduct]
    simp only [eval_integral h1, ← integral_const_mul]
    rw [← integral_finsetSum _ fun b _ => (h1 b).const_mul _]
    refine integral_congr_ae (.of_forall fun t => ?_)
    change ∑ b, (1 - B.S) x b * ∑ a, heat B t b a * B.Ymean h v t q a = ∑ a, (∑ b, (1 - B.S) x b * heat B t b a) * B.Ymean h v t q a
    simp only [mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  have j1 (u : TorusSite B.N) : Integrable (fun t => ∑ a, ∑ i, heatW B t x a * heat B t i u * K₁ a i) (volume.restrict (Set.Ioi 0)) :=
    integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun i _ => ((modelOne hB hS hSi).integrable x a i u).mul_const _
  have j2 (j : TorusSite B.N × TorusSite B.N) : Integrable (fun t => ∑ a, ∑ i, heatW B t x a * (heat B t i.1 j.1 * heat B t i.2 j.2) * K₂ a i) (volume.restrict (Set.Ioi 0)) :=
    integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun i _ => ((modelTwo hB hS hSi).integrable x a i j).mul_const _
  have h3 : ∫ t in Set.Ioi (0 : ℝ), ∑ a, heatW B t x a * B.Ymean h v t q a =
      ∑ u, (∫ t in Set.Ioi (0 : ℝ), ∑ a, ∑ i, heatW B t x a * heat B t i u * K₁ a i) * q u +
        ∑ j : TorusSite B.N × TorusSite B.N, (∫ t in Set.Ioi (0 : ℝ), ∑ a, ∑ i, heatW B t x a * (heat B t i.1 j.1 * heat B t i.2 j.2) * K₂ a i) * wick (cov B) q j := by
    simp only [← integral_mul_const]
    rw [← integral_finsetSum _ fun u _ => (j1 u).mul_const _, ← integral_finsetSum _ fun j _ => (j2 j).mul_const _,
      ← integral_add (integrable_finsetSum _ fun u _ => (j1 u).mul_const _) (integrable_finsetSum _ fun j _ => (j2 j).mul_const _)]
    refine integral_congr_ae (.of_forall fun t => ?_)
    simp only [Ymean_eq hB hS, mul_add, sum_add_distrib, mul_sum, sum_mul]
    congr 1
    · rw [sum_comm]
      refine sum_congr rfl fun u _ => sum_congr rfl fun a _ => sum_congr rfl fun i _ => ?_
      ring
    · rw [sum_comm]
      refine sum_congr rfl fun u _ => sum_congr rfl fun a _ => sum_congr rfl fun i _ => ?_
      ring
  rw [UpperBlock.Ψ, Pi.add_apply, h2, h3, Y_eq hB hS]
  simp only [Model.op_eq, add_mul, sum_add_distrib]
  change _ = ∑ u, K₁ x u * q u + ∑ u, (∫ t in Set.Ioi (0 : ℝ), ∑ a, ∑ i, heatW B t x a * heat B t i u * K₁ a i) * q u +
    (∑ j, K₂ x j * wick (cov B) q j + ∑ j : TorusSite B.N × TorusSite B.N, (∫ t in Set.Ioi (0 : ℝ), ∑ a, ∑ i, heatW B t x a * (heat B t i.1 j.1 * heat B t i.2 j.2) * K₂ a i) * wick (cov B) q j)
  ring

/-- The mean of `|Ψ|²` is the sum of the contributions of the two parts, which are orthogonal. -/
theorem integral_sqNorm_Psi (hB : BlockFacts C₀ c₀ B) (hS : IsUnit B.S.det) (hSi : ∀ x y, 0 ≤ B.S⁻¹ x y) (h v : B.Fld) :
    Integrable (fun q => sqNorm (B.Ψ h v q)) B.gauss ∧ ∫ q, sqNorm (B.Ψ h v q) ∂B.gauss =
      ∑ x, ∑ i, ∑ j, (modelOne hB hS hSi).op (kerOne B (B.vbar v) (B.hbar h)) x i * (modelOne hB hS hSi).op (kerOne B (B.vbar v) (B.hbar h)) x j * cov B i j +
      2 * ∑ x, ∑ i, ∑ j, (modelTwo hB hS hSi).op (kerTwo B (B.vbar v)) x i * (modelTwo hB hS hSi).op (kerTwo B (B.vbar v)) x j * (cov B i.1 j.1 * cov B i.2 j.2) := by
  have hsym (x z w : TorusSite B.N) : (modelTwo hB hS hSi).op (kerTwo B (B.vbar v)) x (z, w) = (modelTwo hB hS hSi).op (kerTwo B (B.vbar v)) x (w, z) := by
    simp only [Model.op_eq]
    rw [kerTwo_swap]
    congr 1
    refine integral_congr_ae (.of_forall fun t => sum_congr rfl fun a _ => ?_)
    change ∑ i : TorusSite B.N × TorusSite B.N, heatW B t x a * (heat B t i.1 z * heat B t i.2 w) * kerTwo B (B.vbar v) a i =
      ∑ i : TorusSite B.N × TorusSite B.N, heatW B t x a * (heat B t i.1 w * heat B t i.2 z) * kerTwo B (B.vbar v) a i
    rw [← Equiv.sum_comp (Equiv.prodComm (TorusSite B.N) (TorusSite B.N))]
    refine sum_congr rfl fun i _ => ?_
    rw [Equiv.prodComm_apply, Prod.swap, kerTwo_swap]
    ring
  have hm (x : TorusSite B.N) := second_moment (cov_posSemidef hB hS) (fun u => (modelOne hB hS hSi).op (kerOne B (B.vbar v) (B.hbar h)) x u)
    (fun j => (modelTwo hB hS hSi).op (kerTwo B (B.vbar v)) x j) (hsym x)
  have e : (fun q => sqNorm (B.Ψ h v q)) = fun q => ∑ x, (∑ u, (modelOne hB hS hSi).op (kerOne B (B.vbar v) (B.hbar h)) x u * q u +
      ∑ j, (modelTwo hB hS hSi).op (kerTwo B (B.vbar v)) x j * wick (cov B) q j) ^ 2 := by
    funext q
    simp only [sqNorm, Psi_eq hB hS hSi]
  rw [e]
  refine ⟨integrable_finsetSum _ fun x _ => (hm x).1, ?_⟩
  refine (integral_finsetSum _ fun x _ => (hm x).1).trans ?_
  simp only [(hm _).2, sum_add_distrib, ← mul_sum]

end Phi44Eps.Proofs.Chaos
