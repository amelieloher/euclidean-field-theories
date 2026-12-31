module

public import Phi44.Statements.S12.Integration
public import Phi44.Proofs.S1314.Columns.Bonds
import Phi44.Proofs.S1314.HRes.Form
import Phi44.Proofs.S1314.HRes.Hessian
import Phi44.Proofs.S12.Testing.Calculus

/-!
# Energy identities on the corrector form domain

The one-form identity at paper line 5172, and the integrated bond
identity used at lines 5156 and 5166.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal ComplexConjugate

namespace Phi44.Proofs.Columns

open HRes

variable {L : ℕ} [NeZero L]

public abbrev SiteField (L : ℕ) := TorusField L → TorusSite L → ℂ
public abbrev SiteGrad (L : ℕ) := TorusSite L → SiteField L

variable {μ : Measure (TorusField L)}

@[expose] public def siteMul (w : TorusSite L → ℝ) (u : SiteField L) : SiteField L :=
  fun φ x => (w x : ℂ) * u φ x

@[expose] public def siteMulGrad (w : TorusSite L → ℝ) (G : SiteGrad L) : SiteGrad L :=
  fun x φ y => (w x : ℂ) * G x φ y

public theorem domain_siteMul {u : SiteField L} {G : SiteGrad L} (hu : HVecDomain μ u G)
    (w : TorusSite L → ℝ) : HVecDomain μ (siteMul w u) (siteMulGrad w G) := by
  intro x
  refine ⟨?_, ?_⟩
  · have hz : IsWeakGrad μ (0 : TorusField L → ℂ) (0 : SiteField L) := by
      simp [IsWeakGrad, partialAt]
    have h := S12Testing.weakGrad_sub_smul hz (hu x).1 (-(w x : ℂ))
    change IsWeakGrad μ (fun φ => (w x : ℂ) * u φ x) (fun φ y => (w x : ℂ) * G x φ y)
    simpa only [zero_sub, neg_smul, neg_neg, Pi.smul_def, smul_eq_mul] using h
  · have he (φ : TorusField L) : (φ x : ℂ) * siteMul w u φ x =
        (w x : ℂ) * ((φ x : ℂ) * u φ x) := mul_left_comm _ _ _
    simp_rw [he]
    exact (hu x).2.const_mul _

public theorem site_norm_sq {u : SiteField L}
    (hu : ∀ x, MemLp (fun φ => u φ x) 2 μ) :
    (sqNormField μ u).toReal = ∑ x, (sqNorm μ (fun φ => u φ x)).toReal := by
  have htop (x : TorusSite L) : sqNorm μ (fun φ => u φ x) ≠ ⊤ := by
    have h := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
      (p := (2 : ℝ≥0∞)) (by norm_num) (by norm_num) (MemLp.eLpNorm_lt_top (hu x))
    simpa only [sqNorm, ENNReal.toReal_ofNat, ENNReal.rpow_two] using h.ne
  rw [sqNormField, lintegral_finsetSum']
  · exact ENNReal.toReal_sum fun x _ => htop x
  · exact fun x _ => (hu x).aemeasurable.enorm.pow_const 2

public theorem field_self_re {u : SiteField L} (hu : ∀ x, MemLp (fun φ => u φ x) 2 μ) :
    (l2InnerField μ u u).re = (sqNormField μ u).toReal := by
  rw [site_norm_sq hu, l2InnerField, integral_finsetSum]
  · simp only [Complex.re_sum]
    exact Finset.sum_congr rfl fun x _ =>
      congrArg Complex.re (S12Testing.scalar_self (hu x))
  · exact fun x _ => hres_pair_integrable (hu x) (hu x)

omit [NeZero L] in
private theorem integral_complex_re {f : TorusField L → ℂ} (hf : Integrable f μ) :
    (∫ φ, f φ ∂μ).re = ∫ φ, (f φ).re ∂μ :=
  (integral_re (𝕜 := ℂ) hf).symm

public theorem hForm_nonneg (h : OneFormIdentity.Stmt) (mass g : ℝ) (hg : 0 < g)
    {u : SiteField L} {G : SiteGrad L} (hu : HVecDomain (torusGibbs L mass g) u G) :
    0 ≤ (hForm (torusGibbs L mass g) mass g u G u G).re := by
  obtain ⟨_, _, hi⟩ := h L mass g hg Finset.univ u (fun φ x y => G x φ y)
    (by simp) (fun x => (hu x).1)
  simp_rw [← hres_gibbsHessian_eq] at hi
  rw [hForm, Complex.add_re, integral_complex_re (hres_hessian_integrable mass g hu hu)]
  have he : (∑ x, l2InnerField (torusGibbs L mass g) (G x) (G x)).re =
      ∑ x, ∑ y, (∫⁻ φ, ‖G x φ y‖ₑ ^ 2 ∂torusGibbs L mass g).toReal := by
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [field_self_re (hu x).1.2.1, site_norm_sq (hu x).1.2.1]
    rfl
  rw [he, hi]
  positivity

private theorem gradient_weight {G : SiteGrad L} (w : TorusSite L → ℝ) (x : TorusSite L) :
    l2InnerField μ (siteMulGrad w G x) (siteMulGrad w G x) =
      l2InnerField μ (siteMulGrad (fun x => w x ^ 2) G x) (G x) := by
  unfold l2InnerField
  apply integral_congr_ae (ae_of_all _ fun φ => ?_)
  apply Finset.sum_congr rfl
  intro y _
  simp only [siteMulGrad, map_mul, Complex.ofReal_pow, map_pow, Complex.conj_ofReal]
  ring

public theorem hForm_bonds_re (mass g : ℝ) {u : SiteField L} {G : SiteGrad L}
    (hu : HVecDomain μ u G) (w : TorusSite L → ℝ) :
    (hForm μ mass g (siteMul w u) (siteMulGrad w G) (siteMul w u) (siteMulGrad w G)).re -
      (hForm μ mass g (siteMul (fun x => w x ^ 2) u) (siteMulGrad (fun x => w x ^ 2) G) u G).re =
    ∫ φ, ∑ x, ∑ k : Fin 4, (w (x + unitSite k) - w x) ^ 2 *
      (conj (u φ x) * u φ (x + unitSite k)).re ∂μ := by
  have h₁ := hres_hessian_integrable mass g (domain_siteMul hu w) (domain_siteMul hu w)
  have h₂ := hres_hessian_integrable mass g (domain_siteMul hu (fun x => w x ^ 2)) hu
  rw [hForm, hForm]
  simp_rw [gradient_weight w, Complex.add_re]
  rw [add_sub_add_left_eq_sub, integral_complex_re h₁, integral_complex_re h₂]
  have i₁ : Integrable (fun φ => (∑ x, ∑ y, conj (siteMul w u φ x) *
    (gibbsHessian L mass g φ x y : ℂ) * siteMul w u φ y).re) μ := h₁.re
  have i₂ : Integrable (fun φ => (∑ x, ∑ y, conj (siteMul (fun x => w x ^ 2) u φ x) *
    (gibbsHessian L mass g φ x y : ℂ) * u φ y).re) μ := h₂.re
  rw [← integral_sub i₁ i₂]
  apply integral_congr_ae (ae_of_all _ fun φ => ?_)
  exact hessian_weight_re mass g φ w (u φ)

end Phi44.Proofs.Columns
