module

public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.Foundations.S12.Existence
public import Phi44.Defs.S12.Setup
import Phi44.Proofs.S1314.TwoGrad.AveragedProduct
import Phi44.Proofs.S1314.TwoGrad.OneStepConditional
import Phi44.Proofs.S1314.TwoGrad.Posterior
import Phi44.Proofs.S1314.TwoGrad.TransferNorms
import Phi44.Proofs.S1314.TwoGrad.ScalarNorm
import Phi44.Proofs.S1314.TwoGrad.DisjointEnergy
import Phi44.Proofs.S12.OneForm.L2Calculus

/-!
# Summing the averaged products over the sites

For the third term at line 5311, the profile supports are
disjoint. After conditioning, at each site only one local
product remains. This gives the volume factor in line 5321.
-/

open Filter MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.TwoGrad

private theorem product_memLp_of_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f u : X → ℂ} (hf : AEStronglyMeasurable f μ) (hu : MemLp u 2 μ)
    {a : ℝ} (ha : 0 ≤ a) (h : ∀ φ, ‖f φ‖ ≤ a) :
    MemLp (fun φ => f φ * u φ) 2 μ := by
  apply (hu.const_mul (a : ℂ)).mono (hf.mul hu.aestronglyMeasurable)
  exact ae_of_all _ fun φ => by
    change ‖f φ * u φ‖ ≤ ‖(a : ℂ) * u φ‖
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha]
    exact mul_le_mul_of_nonneg_right (h φ) (norm_nonneg _)

/-- Conditioning the sum of profile products bounds its squared
norm by the number of sites times the single-site variance estimate. -/
public theorem averaged_profile_product_le (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ) (hg : 0 < g)
    (e d : ℕ) (he : e + d ≤ M + 1) {I X : Type*} [Fintype I] [Fintype X] :
    let C := depthChain b Q M mass g
    let μ := C.extLaw e
    let ν := C.extLaw (e + d)
    ∀ (θ : TorusField (C.extSide e) → I → ℂ) (u : TorusField (C.extSide e) → X → ℂ)
      (p : I → X → ℝ),
      (∀ i, MemLp (fun φ => θ φ i) 2 μ) → (∀ x, MemLp (fun φ => u φ x) 2 μ) →
      (∀ i j, i ≠ j → ∀ x, p i x = 0 ∨ p j x = 0) →
      ∀ a v B R ℓ : ℝ, 0 ≤ a → 0 ≤ v → 0 ≤ B → 0 ≤ R → 0 ≤ ℓ →
      (∀ i x, |p i x| ≤ ℓ) →
      (∀ φ i, ‖θ φ i‖ ≤ a) →
      (∀ i, ∀ᵐ ψ ∂ν, C.condVarUp e d he (fun φ => θ φ i) ψ ≤ ENNReal.ofReal v) →
      (∀ x, (sqNorm ν (C.condExpUp e d he (fun φ => u φ x))).toReal ≤ B) →
      (∀ x, (sqNorm μ (fun φ => u φ x)).toReal ≤ R) →
      let V (φ : TorusField (C.extSide e)) (x : X) := ∑ i, (p i x : ℂ) * (θ φ i * u φ x)
      (sqNormField ν (C.condExpUpField e d he V)).toReal ≤
        (Fintype.card X : ℝ) * ℓ ^ 2 * (2 * a ^ 2 * B + 2 * v * R) := by
  intro C μ ν θ u p hθ hu hsep a v B R ℓ ha hv hB hR hℓ hp hθB hVar hUM hUN V
  have hP (i x) : MemLp (fun φ => θ φ i * u φ x) 2 μ :=
    product_memLp_of_bound (hθ i).aestronglyMeasurable (hu x) ha (fun φ => hθB φ i)
  have hVm (x) : MemLp (fun φ => V φ x) 2 μ :=
    memLp_finsetSum _ fun i _ => (hP i x).const_mul _
  have hY (x) := (condExpUp_memLp hD hCons b Q M mass g hg e d he _ (hVm x)).1
  let P₀ := C.condExpUpField e d he V
  have hQ (x) : MemLp (fun ψ => P₀ ψ x) 2 ν := hY x
  have hQbd (x : X) : (sqNorm ν (fun ψ => P₀ ψ x)).toReal ≤ ℓ ^ 2 * (2 * a ^ 2 * B + 2 * v * R) := by
    classical
    by_cases h : ∃ i, p i x ≠ 0
    · obtain ⟨i, hi⟩ := h
      have hEq : (fun φ => V φ x) = fun φ => (p i x : ℂ) * (θ φ i * u φ x) := by
        funext φ
        apply Finset.sum_eq_single i
        · intro j _ hj
          rw [(hsep j i hj x).resolve_right hi, Complex.ofReal_zero, zero_mul]
        · intro H
          exact (H (Finset.mem_univ _)).elim
      let F := C.condExpUp e d he (fun φ => θ φ i * u φ x)
      have hF : MemLp F 2 ν := (condExpUp_memLp hD hCons b Q M mass g hg e d he _ (hP i x)).1
      have hFbd := backward_product_sq_le hD hCons b Q M mass g hg e d he
        (fun φ => θ φ i) (fun φ => u φ x) (hθ i) (hu x) a v ha hv (fun φ => hθB φ i) (hVar i)
      have ht (F : ℝ≥0∞) (hF : F ≠ ∞) {r : ℝ} (_hr : 0 ≤ r) : ENNReal.ofReal r * F ≠ ∞ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hF
      have hmU := (condExpUp_memLp hD hCons b Q M mass g hg e d he _ (hu x)).1
      have hFin := ENNReal.add_ne_top.mpr
        ⟨ht _ (scalar_sqNorm_ne_top hmU) (show 0 ≤ 2 * a^2 by positivity),
          ht _ (scalar_sqNorm_ne_top (hu x)) (show 0 ≤ 2*v by positivity)⟩
      have hr' := ENNReal.toReal_mono hFin hFbd
      rw [ENNReal.toReal_add (ht _ (scalar_sqNorm_ne_top hmU) (by positivity))
        (ht _ (scalar_sqNorm_ne_top (hu x)) (by positivity)), ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (show 0 ≤ 2 * a ^ 2 by positivity), ENNReal.toReal_ofReal (show 0 ≤ 2 * v by positivity)] at hr'
      have hF' : (sqNorm ν F).toReal ≤ 2 * a^2 * B + 2 * v * R :=
        hr'.trans (add_le_add (mul_le_mul_of_nonneg_left (hUM x) (by positivity))
          (mul_le_mul_of_nonneg_left (hUN x) (by positivity)))
      have hpE : (fun ψ => P₀ ψ x) =ᵐ[ν] fun ψ => (p i x : ℂ) * F ψ := by
        have h₁ := condExpUp_ae_posterior hD hCons b Q M mass g hg e d he _ (hVm x)
        have h₂ := condExpUp_ae_posterior hD hCons b Q M mass g hg e d he _ (hP i x)
        filter_upwards [h₁,h₂] with ψ h₁ h₂
        change C.condExpUp e d he (fun φ => V φ x) ψ = _
        rw [h₁.2, hEq, integral_const_mul]
        exact congrArg ((p i x : ℂ) * ·) h₂.2.symm
      have hNorm := congrArg ENNReal.toReal (lintegral_congr_ae (hpE.mono fun _ hy =>
        congrArg (fun z : ℂ => ‖z‖ₑ ^ 2) hy))
      change (sqNorm ν (fun ψ => P₀ ψ x)).toReal = (sqNorm ν (fun ψ => (p i x : ℂ) * F ψ)).toReal at hNorm
      have hI : (sqNorm ν (fun ψ => (p i x : ℂ) * F ψ)).toReal =
          ∫ ψ, ‖(p i x : ℂ) * F ψ‖ ^ 2 ∂ν := OneForm.sqNormReal (hF.const_mul _)
      have hJ : (sqNorm ν F).toReal = ∫ ψ, ‖F ψ‖ ^ 2 ∂ν := OneForm.sqNormReal hF
      rw [hNorm, hI]
      simp_rw [norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
      rw [integral_const_mul, ← hJ]
      exact mul_le_mul ((sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (hp i x) 2))
        hF' ENNReal.toReal_nonneg (sq_nonneg _)
    · have hEq : (fun φ => V φ x) = 0 := by
        funext φ
        have h0 (i : I) : p i x = 0 := not_ne_iff.mp fun hi => h ⟨i,hi⟩
        simp only [V, h0, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, Pi.zero_apply]
      have h0 : (fun ψ => P₀ ψ x) =ᵐ[ν] 0 := by
        filter_upwards [condExpUp_ae_posterior hD hCons b Q M mass g hg e d he _ (hVm x)] with ψ hψ
        change C.condExpUp e d he (fun φ => V φ x) ψ = 0
        rw [hψ.2, hEq]
        exact integral_zero _ ℂ
      have he := lintegral_congr_ae (h0.mono fun _ hy => congrArg (fun z : ℂ => ‖z‖ₑ ^ 2) hy)
      change sqNorm ν (fun ψ => P₀ ψ x) = sqNorm ν 0 at he
      rw [he]
      simp only [sqNorm, Pi.zero_apply, enorm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), lintegral_zero, ENNReal.toReal_zero]
      positivity
  change (sqNormField ν P₀).toReal ≤ _
  rw [field_norm_sum hQ]
  exact (Finset.sum_le_sum fun x _ => hQbd x).trans_eq (by simp; ring)

end Phi44.Proofs.TwoGrad
