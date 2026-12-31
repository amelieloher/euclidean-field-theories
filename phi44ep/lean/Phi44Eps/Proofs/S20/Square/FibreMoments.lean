module

public import Phi44Eps.Statements.S20.GainStatements
import Phi44Eps.Proofs.S20.Square.Normalized
import Phi44Eps.Proofs.S20.Free.Law
import Phi44Eps.Proofs.S20.Weights.Covariance
import Phi44Eps.Proofs.S20.Kernels.Levels
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# The conditional fourth-moment estimate

Paper lines 9008–9011. Apply the normalized Gaussian comparison to the two
observations, with scales `Ξ^C r_t^{-(3-α)/2} ρ_0(x)^9`. The free chain is
constructed for almost every path with the prescribed base.
-/

public section

open MeasureTheory ProbabilityTheory Finset Set
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.LowerSquare

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

private theorem scaled_comparison {U V X Y : Ω → ℝ} {δ A D : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 3) (hA : 0 < A) (hD : 0 < D)
    (hG : HasGaussianLaw (fun ω => (X ω, Y ω)) P)
    (hUm : AEMeasurable U P) (hVm : AEMeasurable V P)
    (hU : Integrable (fun ω => |U ω - X ω| ^ 4) P)
    (hV : Integrable (fun ω => |V ω - Y ω| ^ 4) P)
    (hU' : ∫ ω, |U ω - X ω| ^ 4 ∂P ≤ (A * δ) ^ 4)
    (hV' : ∫ ω, |V ω - Y ω| ^ 4 ∂P ≤ (D * δ) ^ 4)
    (hx : |∫ ω, X ω ∂P| ≤ A * δ) (hy : |∫ ω, Y ω ∂P| ≤ D * δ)
    (hvx : Var[X; P] ≤ A ^ 2) (hvy : Var[Y; P] ≤ D ^ 2) :
    Integrable (fun ω => U ω ^ 2 * V ω ^ 2) P ∧
      |(∫ ω, U ω ^ 2 * V ω ^ 2 ∂P) -
        (Var[X; P] * Var[Y; P] + 2 * cov[X, Y; P] ^ 2)| ≤ 5950 * δ * (A ^ 2 * D ^ 2) := by
  let u := fun ω => U ω / A
  let v := fun ω => V ω / D
  let x := fun ω => X ω / A
  let y := fun ω => Y ω / D
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    ((A⁻¹ : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((D⁻¹ : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hG' : HasGaussianLaw (fun ω => (x ω, y ω)) P := by
    convert hG.map_fun L using 1
    funext ω
    simp only [x, y, L, ContinuousLinearMap.prod_apply, smul_apply,
      smul_eq_mul, div_eq_inv_mul]
    rfl
  have hDU : (fun ω => |u ω - x ω| ^ 4) = fun ω => (|U ω - X ω| ^ 4) / A ^ 4 := by
    funext ω
    rw [show u ω - x ω = (U ω - X ω) / A by dsimp only [u, x]; ring, abs_div,
      abs_of_pos hA, div_pow]
  have hDV : (fun ω => |v ω - y ω| ^ 4) = fun ω => (|V ω - Y ω| ^ 4) / D ^ 4 := by
    funext ω
    rw [show v ω - y ω = (V ω - Y ω) / D by dsimp only [v, y]; ring, abs_div,
      abs_of_pos hD, div_pow]
  have hu' : ∫ ω, |u ω - x ω| ^ 4 ∂P ≤ δ ^ 4 := by
    rw [hDU, integral_div]
    apply (div_le_iff₀ (by positivity)).2
    rw [mul_comm, ← mul_pow]
    exact hU'
  have hv' : ∫ ω, |v ω - y ω| ^ 4 ∂P ≤ δ ^ 4 := by
    rw [hDV, integral_div]
    apply (div_le_iff₀ (by positivity)).2
    rw [mul_comm, ← mul_pow]
    exact hV'
  have hx' : |∫ ω, x ω ∂P| ≤ δ := by
    rw [show x = fun ω => X ω / A from rfl, integral_div, abs_div, abs_of_pos hA]
    exact (div_le_iff₀ hA).2 (by linarith)
  have hy' : |∫ ω, y ω ∂P| ≤ δ := by
    rw [show y = fun ω => Y ω / D from rfl, integral_div, abs_div, abs_of_pos hD]
    exact (div_le_iff₀ hD).2 (by linarith)
  have hvx' : Var[x; P] = Var[X; P] / A ^ 2 := by
    simp only [x, div_eq_inv_mul, variance_const_mul, inv_pow]
  have hvy' : Var[y; P] = Var[Y; P] / D ^ 2 := by
    simp only [y, div_eq_inv_mul, variance_const_mul, inv_pow]
  have hcv : cov[x, y; P] = cov[X, Y; P] / (A * D) := by
    simp only [x, y, covariance_fun_div_left, covariance_fun_div_right]
    ring
  have h := normalized_comparison hδ hδ' hG' (hUm.div_const A) (hVm.div_const D)
    (hDU ▸ hU.div_const _) (hDV ▸ hV.div_const _) hu' hv' hx' hy'
    (hvx' ▸ (div_le_one (by positivity : 0 < A ^ 2)).2 hvx)
    (hvy' ▸ (div_le_one (by positivity : 0 < D ^ 2)).2 hvy)
  have he : (fun ω => (A ^ 2 * D ^ 2) * (u ω ^ 2 * v ω ^ 2)) = fun ω => U ω ^ 2 * V ω ^ 2 := by
    funext ω
    dsimp only [u, v]
    field_simp
  have hi := h.1.const_mul (A ^ 2 * D ^ 2)
  rw [he] at hi
  refine ⟨hi, ?_⟩
  have hmult : |(A ^ 2 * D ^ 2) * ((∫ ω, u ω ^ 2 * v ω ^ 2 ∂P) -
      (Var[x; P] * Var[y; P] + 2 * cov[x, y; P] ^ 2))| ≤ 5950 * δ * (A ^ 2 * D ^ 2) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ A ^ 2 * D ^ 2), mul_comm (5950 * δ)]
    exact mul_le_mul_of_nonneg_left h.2 (by positivity)
  have hv : (A ^ 2 * D ^ 2) * (Var[x; P] * Var[y; P] + 2 * cov[x, y; P] ^ 2) =
      Var[X; P] * Var[Y; P] + 2 * cov[X, Y; P] ^ 2 := by
    rw [hvx', hvy', hcv]
    field_simp
  rw [mul_sub, hv, ← integral_const_mul, he] at hmult
  exact hmult

variable {B : LowerBlock}

/-- The observations `u_t` of a Gaussian chain are a Gaussian process. -/
theorem gaussian_u {Q : Ω → ℝ → B.Fld}
    (h : IsGaussianProcess (fun (i : Ici (0 : ℝ) × TorusSite B.N) ω => Q ω i.1 i.2) P) :
    IsGaussianProcess (fun (i : Ici (0 : ℝ) × TorusSite B.N) ω => B.u i.1 (Q ω i.1) i.2) P := by
  classical
  apply h.of_isGaussianProcess
  intro i
  let I : Finset (Ici (0 : ℝ) × TorusSite B.N) := Finset.univ.image (fun z : TorusSite B.N => (i.1, z))
  let L : (I → ℝ) →L[ℝ] ℝ := ∑ z : TorusSite B.N,
    ((B.d i.1)⁻¹ * B.mat (B.symF i.1) i.2 z) •
      ContinuousLinearMap.proj (⟨(i.1, z), by exact Finset.mem_image.2 ⟨z, Finset.mem_univ _, rfl⟩⟩ : I)
  refine ⟨I, L, fun ω => ?_⟩
  simp only [LowerBlock.u, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    L, _root_.sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
    Finset.restrict_def, mul_sum, mul_assoc]

/-- The conditional fourth-moment estimate, before multiplication by the two
coefficients `σ`. The scale and error are displayed separately. -/
theorem fibre_fourth {k : B.Fld} {φ : Ω → B.Fld} {H : ℝ → Ω → B.Fld}
    (hε : 0 < B.ε) (hε1 : B.ε ≤ 1 / 5) (hg : IsFerroParam B.g (-B.lam)) (hr : 0 < B.r₀)
    (hch : B.IsChainFrom 0 k φ H P) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s)
    (x y : TorusSite B.N) {A D : ℝ} (hA : 0 < A) (hD : 0 < D)
    (hcomp : ∀ Q : Ω → ℝ → B.Fld, (∀ᵐ ω ∂P, B.IsFreeChain (B.path H ω) (Q ω)) →
      Integrable (fun ω => |B.u t (B.path H ω t) x - B.u t (Q ω t) x| ^ 4) P ∧
      Integrable (fun ω => |B.u s (B.path H ω s) y - B.u s (Q ω s) y| ^ 4) P ∧
      (∫ ω, |B.u t (B.path H ω t) x - B.u t (Q ω t) x| ^ 4 ∂P) ≤ (A * B.ε) ^ 4 ∧
      (∫ ω, |B.u s (B.path H ω s) y - B.u s (Q ω s) y| ^ 4 ∂P) ≤ (D * B.ε) ^ 4 ∧
      |∫ ω, B.u t (Q ω t) x ∂P| ≤ A * Real.exp (-(B.α * t)) ∧
      |∫ ω, B.u s (Q ω s) y ∂P| ≤ D * Real.exp (-(B.α * s)) ∧
      Var[fun ω => B.u t (Q ω t) x; P] ≤ A ^ 2 ∧
      Var[fun ω => B.u s (Q ω s) y; P] ≤ D ^ 2) :
    Integrable (fun ω => B.u t (B.path H ω t) x ^ 2 * B.u s (B.path H ω s) y ^ 2) P ∧
      |(∫ ω, B.u t (B.path H ω t) x ^ 2 * B.u s (B.path H ω s) y ^ 2 ∂P) -
        (B.op (B.symCovU t t) 0 * B.op (B.symCovU s s) 0 +
          2 * B.op (B.symCovU t s) (x - y) ^ 2)| ≤
        5950 * (B.ε + Real.exp (-(B.α * t)) + Real.exp (-(B.α * s))) * (A ^ 2 * D ^ 2) := by
  classical
  obtain ⟨β, -, hrep⟩ := LowerFree.exists_representation hε hε1 hg hr hch
  have hcont : ∀ᵐ ω ∂P, ContinuousOn (B.path H ω) (Ici 0) := hrep.mono fun ω hω => hω.1
  have hEx := (freeChain B hε hε1 hg hr).1
  have hex : ∀ᵐ ω ∂P, ∃ q, B.IsFreeChain (B.path H ω) q := hcont.mono fun ω hω =>
    let ⟨q, hq, _⟩ := hEx _ hω; ⟨q, hq⟩
  let Q : Ω → ℝ → B.Fld := fun ω => if h : ∃ q, B.IsFreeChain (B.path H ω) q then h.choose else 0
  have hQ : ∀ᵐ ω ∂P, B.IsFreeChain (B.path H ω) (Q ω) := by
    filter_upwards [hex] with ω hω
    simpa only [Q, dite_eq_left hω] using hω.choose_spec
  obtain ⟨hG, -, -, hc⟩ := (freeChain B hε hε1 hg hr).2 k Ω P φ H hch Q hQ
  have hG' := (gaussian_u hG).hasGaussianLaw_prodMk (s := (⟨t, ht⟩, x)) (t := (⟨s, hs⟩, y))
  let δ := B.ε + Real.exp (-(B.α * t)) + Real.exp (-(B.α * s))
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hα : 0 ≤ B.α := by unfold LowerBlock.α alphaExp; positivity
  have hδ' : δ ≤ 3 := by
    dsimp only [δ]
    linarith [Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hα ht)),
      Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hα hs))]
  obtain ⟨hi1, hi2, hi3, hi4, hm1, hm2, hv1, hv2⟩ := hcomp Q hQ
  have hge : B.ε ≤ δ := by dsimp only [δ]; linarith [Real.exp_pos (-(B.α * t)), Real.exp_pos (-(B.α * s))]
  have hm (r : ℝ) (hr' : 0 ≤ r) (z : TorusSite B.N) : AEMeasurable (fun ω => B.u r (B.path H ω r) z) P := by
    have hl : B.len r ∈ chainLengths (ENNReal.ofReal (B.len 0)) :=
      ⟨B.len_pos hr r, ENNReal.ofReal_le_ofReal (LowerKernel.len_anti hr hr')⟩
    change AEMeasurable (fun ω => (B.d r)⁻¹ * ∑ z', B.mat (B.symF r) z z' * H (B.len r) ω z') P
    exact (Finset.aemeasurable_fun_sum _ fun z' _ => ((measurable_pi_apply z').comp (hch.measurable_obs _ hl)).aemeasurable.const_mul _).const_mul _
  have h := scaled_comparison hδ hδ' hA hD hG' (hm t ht x) (hm s hs y) hi1 hi2
    (hi3.trans (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hge hA.le) _))
    (hi4.trans (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hge hD.le) _))
    (hm1.trans (mul_le_mul_of_nonneg_left (by dsimp only [δ]; linarith [Real.exp_pos (-(B.α * s))]) hA.le))
    (hm2.trans (mul_le_mul_of_nonneg_left (by dsimp only [δ]; linarith [Real.exp_pos (-(B.α * t))]) hD.le)) hv1 hv2
  rw [← covariance_self hG'.fst.aemeasurable, ← covariance_self hG'.snd.aemeasurable,
    hc t t ht ht x x, hc s s hs hs y y, hc t s ht hs x y, sub_self, sub_self] at h
  exact h

end Phi44Eps.Proofs.LowerSquare
