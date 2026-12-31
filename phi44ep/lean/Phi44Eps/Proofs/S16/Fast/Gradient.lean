module

public import Phi44Eps.Proofs.S16.Fast.Inputs
public import Phi44Eps.Proofs.S16.Variance.Gradient
import Phi44Eps.Proofs.S16.Cost.Kernel
import Phi44Eps.Proofs.S16.CostDual.Main
import Phi44Eps.Proofs.S16.CostDual.Pairing
import Phi44Eps.Proofs.S16.Dependence.Weights
import Phi44Eps.Proofs.S16.Fast.Algebra
import Phi44Eps.Proofs.S16.Fast.Sites
import Phi44Eps.Proofs.S16.Form.Law
import Phi44Eps.Proofs.S16.MeanDerivative.ByParts
import Phi44Eps.Proofs.S16.MeanDerivative.Laws
import Phi44Eps.Proofs.S16.MeanDerivative.Main
import Phi44Eps.Proofs.S16.Response.Conditional
import Phi44Eps.Proofs.S16.Response.Freezing
import Phi44Eps.Proofs.S16.Response.Tower

/-!
# The gradient at a short length

Paper `paper/phi44eps.tex`, lines 6766–6786. For `f_r = K_r^{1/2} ∂E_{r,h_r}[Ũ_z]` there are three bounds: with the weight `1/ς_{r,x}(h_r)` from the cost (e.obs.fa, `integral_weighted_grad_le`), of the mean
(e.obs.fb, a part of `Inputs`) and of the fourth moment (e.obs.fc, `fourth_grad_le`). They give the bound of `E[|f_r|²]` (`gradSq_le`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.FastPart

open ObsForm ObsResponse

variable {M : ObsModel}

/-- `f_r = K_r^{1/2} ∂E_{r,h_r}[Ũ_z]`, as a function of `h_r = k`. -/
@[expose] noncomputable def siteGrad (M : ObsModel) (ρ : ℝ) (h : M.Fld) (κ : ℝ) (z : TorusSite M.N) (r : ℝ) (k : M.Fld) : M.Fld :=
  M.smooth r *ᵥ M.meanGrad (.ofReal r) (slowSite M ρ h κ z) k

private theorem measurable_size (M : ObsModel) (s : ℝ) (x : TorusSite M.N) : Measurable fun k : M.Fld => M.size s x k := by
  refine Measurable.const_add (Measurable.iSup fun z => ?_) 1
  have h1 : Measurable fun k : M.Fld => |k z| := (by fun_prop : Continuous fun k : M.Fld => |k z|).measurable
  exact (h1.const_mul _).div_const _

/-- For almost every `h_r` the function `Ũ_z` is square integrable, and the two gradients of its mean agree. -/
private theorem ae_grad (hM : M.IsAdmissible) {ρ r : ℝ} (hr : 4 * M.s₀ ≤ r) (hrρ : r ≤ ρ) (h : M.Fld) (κ : ℝ) (z : TorusSite M.N) :
    ∀ᵐ k ∂M.obsLaw r (.ofReal ρ) h, MemLp (slowSite M ρ h κ z) 2 (M.etaLaw (.ofReal r) k) ∧
      ObsVariance.gradVec M r (fun p => slowSite M ρ h κ z p.2) k = siteGrad M ρ h κ z r k := by
  have hss : M.s₀ < r := by linarith [hM.s₀_pos]
  have hb := (isLongBase hM (hr.trans hrρ) h).base
  obtain ⟨ν, hν, hνe, hmix⟩ := exists_etaKernel hM hss.le
  have h1 := memLp_slowSite (M := M) ρ h κ z
  rw [hmix _ h hb.chain (ENNReal.ofReal_le_ofReal hrρ)] at h1
  filter_upwards [ae_memLp h1] with k hk
  rw [hνe] at hk
  exact ⟨hk, congrArg (M.smooth r *ᵥ ·) ((meanDerivative M hM r k hss).2.1 _ hk).2.2.1⟩

/-- **The fourth moment** (e.obs.fc, line 6772). -/
private theorem fourth_grad_le (hM : M.IsAdmissible) {c₁ C Rmax : ℝ} (hC : 0 ≤ C) (hI : Inputs c₁ C M Rmax) {ρ r : ℝ} (hr : 4 * M.s₀ ≤ r) (hrρ : r ≤ ρ) (hR : ρ ≤ Rmax) (h : M.Fld)
    {κ : ℝ} (hκ : 0 < κ) (hκθ : κ ≤ M.θ) (z x : TorusSite M.N) :
    Integrable (fun k => siteGrad M ρ h κ z r k x ^ 4) (M.obsLaw r (.ofReal ρ) h) ∧
      ∫ k, siteGrad M ρ h κ z r k x ^ 4 ∂M.obsLaw r (.ofReal ρ) h ≤ C ^ 6 * (r ^ (-((3 - M.α) / 2)) * ρ ^ (-((3 - M.α) / 2))) ^ 4 := by
  have h0 := hM.s₀_pos
  have hss : M.s₀ < r := by linarith
  have hr0 : 0 < r := by linarith
  have hb := (isLongBase hM (hr.trans hrρ) h).base
  have hq : 0 ≤ r ^ (M.α - 3) := Real.rpow_nonneg hr0.le _
  obtain ⟨ν, hν, hνe, hmix⟩ := exists_etaKernel hM hss.le
  have hmix := hmix _ h hb.chain (ENNReal.ofReal_le_ofReal hrρ)
  obtain ⟨i4, h4⟩ := fourth_slowSite_le hM hC hI (hr.trans hrρ) hR h hκ z
  have hF := memLp_slowSite (M := M) ρ h κ z
  have hF2 : MemLp (fun η => slowSite M ρ h κ z η ^ 2) 2 (M.etaLaw (.ofReal ρ) h) := by
    refine (memLp_two_iff_integrable_sq (hF.aestronglyMeasurable.pow 2)).2 (i4.congr (.of_forall fun η => ?_))
    simp only [Pi.pow_apply]
    ring
  rw [hmix] at hF2 i4
  have j1 := integrable_mean i4
  have j2 := integral_mean i4
  simp only [hνe] at j1 j2
  rw [← hmix] at j2
  have hpt : ∀ᵐ k ∂M.obsLaw r (.ofReal ρ) h, siteGrad M ρ h κ z r k x ^ 4 ≤ (C * r ^ (M.α - 3)) ^ 2 * ∫ η, slowSite M ρ h κ z η ^ 4 ∂M.etaLaw (.ofReal r) k := by
    filter_upwards [ae_grad hM hr hrρ h κ z, ae_memLp hF2] with k hk hk2
    rw [hνe] at hk2
    have hP := isProbabilityMeasure_etaLaw hM (.ofReal r) k
    have a1 := hI.grad r k hr (hrρ.trans hR) _ (MeanDeriv.memLp_comp_snd hk.1) x
    have a2 : (M.smooth r *ᵥ M.meanGradPair (.ofReal r) (fun p => slowSite M ρ h κ z p.2) k) = siteGrad M ρ h κ z r k := hk.2
    have a3 : Var[fun p : M.Fld × M.Fld => slowSite M ρ h κ z p.2; M.fieldEtaLaw (.ofReal r) k] = Var[slowSite M ρ h κ z; M.etaLaw (.ofReal r) k] := by
      rw [← MeanDeriv.map_snd_fieldEtaLaw] at hk ⊢
      exact (variance_map hk.1.aestronglyMeasurable.aemeasurable measurable_snd.aemeasurable).symm
    rw [a2, a3] at a1
    have a4 : Var[slowSite M ρ h κ z; M.etaLaw (.ofReal r) k] ≤ ∫ η, slowSite M ρ h κ z η ^ 2 ∂M.etaLaw (.ofReal r) k := by
      rw [variance_eq_sub hk.1]
      exact sub_le_self _ (sq_nonneg _)
    have a5 : (∫ η, slowSite M ρ h κ z η ^ 2 ∂M.etaLaw (.ofReal r) k) ^ 2 ≤ ∫ η, slowSite M ρ h κ z η ^ 4 ∂M.etaLaw (.ofReal r) k := by
      have a6 := variance_nonneg (fun η => slowSite M ρ h κ z η ^ 2) (M.etaLaw (.ofReal r) k)
      rw [variance_eq_sub hk2, sub_nonneg] at a6
      refine a6.trans_eq (integral_congr_ae (.of_forall fun η => ?_))
      simp only [Pi.pow_apply, ← pow_mul]
    have hv := variance_nonneg (slowSite M ρ h κ z) (M.etaLaw (.ofReal r) k)
    calc siteGrad M ρ h κ z r k x ^ 4 = (siteGrad M ρ h κ z r k x ^ 2) ^ 2 := by ring
      _ ≤ (C * r ^ (M.α - 3) * Var[slowSite M ρ h κ z; M.etaLaw (.ofReal r) k]) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) a1 2
      _ = (C * r ^ (M.α - 3)) ^ 2 * Var[slowSite M ρ h κ z; M.etaLaw (.ofReal r) k] ^ 2 := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hv a4 2).trans a5) (sq_nonneg _)
  have hm := ((hI.first ρ r hr hrρ hR h κ hκ hκθ z).2 x).1.aestronglyMeasurable
  have hi : Integrable (fun k => siteGrad M ρ h κ z r k x ^ 4) (M.obsLaw r (.ofReal ρ) h) := by
    refine (j1.const_mul ((C * r ^ (M.α - 3)) ^ 2)).mono' (hm.pow 4) ?_
    filter_upwards [hpt] with k hk
    rw [Real.norm_of_nonneg (by positivity)]
    exact hk
  refine ⟨hi, (integral_mono_ae hi (j1.const_mul _) hpt).trans ?_⟩
  rw [integral_const_mul, j2]
  refine (mul_le_mul_of_nonneg_left h4 (sq_nonneg _)).trans_eq ?_
  have e : r ^ (M.α - 3) = (r ^ (-((3 - M.α) / 2))) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le]
    congr 1
    push_cast
    ring
  rw [e]
  ring

/-- **The bound from the cost** (e.obs.fa, line 6770). -/
private theorem integral_weighted_grad_le (hM : M.IsAdmissible) {c₁ C Rmax : ℝ} (hI : Inputs c₁ C M Rmax) {ρ r : ℝ} (hr : 4 * M.s₀ ≤ r) (hrρ : r ≤ ρ) (hR : ρ ≤ Rmax) (h : M.Fld)
    {κ : ℝ} (hκ : 0 < κ) (hκθ : κ ≤ M.θ) (z : TorusSite M.N) {B : ℝ} (hB : 0 ≤ B) (hN : M.cost r ≤ .ofReal B) :
    Integrable (fun k => ∑ x, siteGrad M ρ h κ z r k x ^ 2 / M.size r x k) (M.obsLaw r (.ofReal ρ) h) ∧
      ∫ k, ∑ x, siteGrad M ρ h κ z r k x ^ 2 / M.size r x k ∂M.obsLaw r (.ofReal ρ) h ≤ B * r ^ (2 * M.α) * (κ * (C * ρ ^ (M.α - 3))) := by
  have h0 := hM.s₀_pos
  have hss : M.s₀ < r := by linarith
  have hr0 : 0 < r := by linarith
  have hb := (isLongBase hM (hr.trans hrρ) h).base
  obtain ⟨g1, g2⟩ := energy_slowSite_le hM hI (hr.trans hrρ) hR h hκ z
  obtain ⟨e1, e2, e3⟩ := energy_freezing hM hb hss (ENNReal.ofReal_le_ofReal hrρ) g1
  set V := M.slowGrad (.ofReal ρ) h κ (bump M ρ z)
  have hp : 0 ≤ r ^ (2 * M.α) := Real.rpow_nonneg hr0.le _
  have hsz (x : TorusSite M.N) (k : M.Fld) : 0 < M.size r x k := zero_lt_one.trans_le (one_le_obsSize hr0.le x k)
  have hpt : ∀ᵐ k ∂M.obsLaw r (.ofReal ρ) h, ∑ x, siteGrad M ρ h κ z r k x ^ 2 / M.size r x k ≤ B * r ^ (2 * M.α) * M.energy (.ofReal r) k V V := by
    filter_upwards [e1] with k hk
    have hE := CostDual.energy_nonneg hM (isBase_ofReal hM hss k) V
    have a1 := (costDual M hM r k hr _ _ hk).trans (mul_le_mul_left hN _)
    rw [← ENNReal.ofReal_mul hB, ENNReal.ofReal_le_ofReal_iff (by positivity)] at a1
    exact a1.trans_eq (by ring)
  have hm (x : TorusSite M.N) := ((hI.first ρ r hr hrρ hR h κ hκ hκθ z).2 x).1.aestronglyMeasurable
  have hi : Integrable (fun k => ∑ x, siteGrad M ρ h κ z r k x ^ 2 / M.size r x k) (M.obsLaw r (.ofReal ρ) h) := by
    refine (e2.const_mul (B * r ^ (2 * M.α))).mono'
      (Finset.aestronglyMeasurable_fun_sum _ fun x _ => ((hm x).pow 2).aemeasurable.div (measurable_size M r x).aemeasurable |>.aestronglyMeasurable) ?_
    filter_upwards [hpt] with k hk
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun x _ => div_nonneg (sq_nonneg _) (hsz x k).le)]
    exact hk
  refine ⟨hi, (integral_mono_ae hi (e2.const_mul _) hpt).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (e3.trans g2) (by positivity)

/-- **The mean square of the gradient** (line 6784), with the constant `D` that depends on `c₁` and `C` only. -/
theorem gradSq_le {c₁ C : ℝ} (hc : 0 < c₁) (hc1 : c₁ ≤ 1 / 8) (hC : 1 ≤ C) : ∃ D : ℝ, 0 < D ∧ ∀ (M : ObsModel) (Rmax : ℝ), M.IsAdmissible → 2 ≤ M.s₀ → Inputs c₁ C M Rmax →
    ∀ r ℓ ρ a 𝒩 : ℝ, 4 * M.s₀ ≤ r → r ≤ ℓ → ℓ ≤ ρ → ρ ≤ Rmax → 1 ≤ a → 1 ≤ 𝒩 → M.cost r ≤ .ofReal (𝒩 * a) → 1 / (a * ℓ ^ M.α) ≤ M.θ → ∀ (h : M.Fld) (z : TorusSite M.N),
      ObsVariance.gradSq M (.ofReal ρ) h (fun p => slowSite M ρ h (1 / (a * ℓ ^ M.α)) z p.2) r ≤
        D * (𝒩 * M.size ρ z h * ρ ^ (M.α - 3) * (ρ / ℓ) ^ (M.α / 2)) * ((r / ℓ) ^ (M.α / 2) * r ^ M.α) := by
  obtain ⟨S, hS, hshift⟩ := CostBounds.exists_size_shift (show 0 < c₁ / 20 by positivity)
  set A₀ : ℝ := 512 * (6 / (c₁ / 4)) ^ 3 with hA₀
  have hA₀0 : 0 < A₀ := by positivity
  have hC0 : 0 < C := by linarith
  set G : ℝ := C + C + C ^ 6 with hG
  have hG0 : 0 < G := by positivity
  refine ⟨C + G * S ^ 5 * A₀, by positivity, fun M Rmax hM hs2 hI r ℓ ρ a 𝒩 hr hrℓ hℓρ hR ha hN hcost hκθ h z => ?_⟩
  have h0 := hM.s₀_pos
  have hr0 : 0 < r := by linarith
  have hℓ0 : 0 < ℓ := hr0.trans_le hrℓ
  have hρ0 : 0 < ρ := hℓ0.trans_le hℓρ
  have hrρ : r ≤ ρ := hrℓ.trans hℓρ
  have ha0 : 0 < a := by linarith
  have hN0 : 0 < 𝒩 := by linarith
  have hα : 3 / 2 ≤ M.α := by
    rw [ObsModel.α, alphaExp]
    linarith [hM.ε_nonneg]
  have hq3 : 0 ≤ (3 - M.α) / 2 := by
    rw [ObsModel.α, alphaExp]
    linarith [hM.ε_le]
  have hℓα : 0 < ℓ ^ M.α := Real.rpow_pos_of_pos hℓ0 _
  set κ : ℝ := 1 / (a * ℓ ^ M.α) with hκdef
  have hκ : 0 < κ := by positivity
  set X : ℝ := M.size ρ z h with hX
  have hX1 : 1 ≤ X := one_le_obsSize hρ0.le z h
  have hX0 : 0 < X := by linarith
  set Q : ℝ := (ρ / r) ^ (M.α / 2) with hQ
  have hQ0 : 0 < Q := Real.rpow_pos_of_pos (div_pos hρ0 hr0) _
  set φ : ℝ := r ^ (-((3 - M.α) / 2)) * ρ ^ (-((3 - M.α) / 2)) with hφ
  have hφ0 : 0 < φ := mul_pos (Real.rpow_pos_of_pos hr0 _) (Real.rpow_pos_of_pos hρ0 _)
  have hsq {y : ℝ} (hy : 0 < y) : (y ^ (-((3 - M.α) / 2))) ^ 2 = y ^ (M.α - 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le]
    congr 1
    push_cast
    ring
  have hφ2 : φ ^ 2 = r ^ (M.α - 3) * ρ ^ (M.α - 3) := by rw [hφ, mul_pow, hsq hr0, hsq hρ0]
  have hρφ : ρ ^ (M.α - 3) ≤ φ := by
    rw [← hsq hρ0, sq, hφ]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hr0 hrρ (neg_nonpos.2 hq3)) (Real.rpow_nonneg hρ0.le _)
  let f : M.Fld → M.Fld := siteGrad M ρ h κ z r
  let μ : Measure M.Fld := M.obsLaw r (.ofReal ρ) h
  -- the terms with the fifth power of the size
  obtain ⟨f0, f1⟩ := hI.first ρ r hr hrρ hR h κ hκ hκθ z
  have hw (x : TorusSite M.N) : Integrable (fun k => M.size r x k ^ 5 * f k x ^ 2) μ ∧
      ∫ k, M.size r x k ^ 5 * f k x ^ 2 ∂μ ≤ G * (M.size ρ x h ^ 5 * φ ^ 2) * √(decayWeight c₁ ρ (x - z)) := by
    obtain ⟨a1, a2⟩ := fourth_grad_le hM hC0.le hI hr hrρ hR h hκ hκθ z x
    obtain ⟨b1, b2⟩ := hI.size ρ r hr hrρ hR h x
    refine integral_weighted_sq_le (f0.mono fun k hk => hk x) (measurable_size M r x).aestronglyMeasurable (f1 x).1 a1 b1 (zero_lt_one.trans_le (one_le_obsSize hρ0.le x h)) hφ0
      (Dependence.decayWeight_pos _ _ _) ((f1 x).2.trans ?_) a2 b2
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hρφ hC0.le) (Dependence.decayWeight_pos _ _ _).le
  have hw' (x : TorusSite M.N) : ∫ k, M.size r x k ^ 5 * f k x ^ 2 ∂μ ≤ G * S ^ 5 * (X ^ 5 * φ ^ 2) * decayWeight (c₁ / 4) ρ (z - x) := by
    refine (hw x).2.trans ?_
    have a1 := pow_le_pow_left₀ (zero_le_one.trans (one_le_obsSize hρ0.le x h)) (hshift M ρ h z x hρ0) 5
    have a2 : √(decayWeight c₁ ρ (x - z)) = decayWeight (c₁ / 2) ρ (z - x) := by
      rw [← neg_sub z x, Dependence.decayWeight_neg, Real.sqrt_eq_rpow, Dependence.decayWeight_rpow]
      ring_nf
    have a3 : Real.exp (c₁ / 20 / ρ * torusNorm (z - x)) ^ 5 * decayWeight (c₁ / 2) ρ (z - x) = decayWeight (c₁ / 4) ρ (z - x) := by
      rw [decayWeight, decayWeight, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [a2]
    calc _ ≤ G * ((S * Real.exp (c₁ / 20 / ρ * torusNorm (z - x)) * X) ^ 5 * φ ^ 2) * decayWeight (c₁ / 2) ρ (z - x) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right a1 (sq_nonneg _)) hG0.le) (Dependence.decayWeight_pos _ _ _).le
      _ = G * S ^ 5 * (X ^ 5 * φ ^ 2) * (Real.exp (c₁ / 20 / ρ * torusNorm (z - x)) ^ 5 * decayWeight (c₁ / 2) ρ (z - x)) := by ring
      _ = _ := by rw [a3]
  have hsum : ∑ x, ∫ k, M.size r x k ^ 5 * f k x ^ 2 ∂μ ≤ G * S ^ 5 * (X ^ 5 * φ ^ 2) * (A₀ * ρ ^ 3) := by
    refine (Finset.sum_le_sum fun x _ => hw' x).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (Dependence.sum_decayWeight_le (by positivity) (by linarith) (by linarith) z) (by positivity)
  -- the terms with the inverse size
  obtain ⟨g1, g2⟩ := integral_weighted_grad_le hM hI hr hrρ hR h hκ hκθ z (by positivity) hcost
  have hsplit : ∀ᵐ k ∂μ, sqNorm (ObsVariance.gradVec M r (fun p => slowSite M ρ h κ z p.2) k) ≤
      X * Q * (∑ x, f k x ^ 2 / M.size r x k) + ((X * Q) ^ 5)⁻¹ * ∑ x, M.size r x k ^ 5 * f k x ^ 2 := by
    filter_upwards [ae_grad hM hr hrρ h κ z] with k hk
    rw [hk.2, sqNorm, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun x _ => sq_le_split (zero_lt_one.trans_le (one_le_obsSize hr0.le x k)) (by positivity)
  have hF : MemLp (fun p : M.Fld × M.Fld => slowSite M ρ h κ z p.2) 2 (M.fieldEtaLaw (.ofReal ρ) h) := MeanDeriv.memLp_comp_snd (memLp_slowSite ρ h κ z)
  have hb := (isLongBase hM (hr.trans hrρ) h).base
  have i0 := ObsVariance.integrable_gradVec hM hb (show M.s₀ < r by linarith) (ENNReal.ofReal_le_ofReal hrρ) hF
  have i5 : Integrable (fun k => ∑ x, M.size r x k ^ 5 * f k x ^ 2) μ := integrable_finsetSum _ fun x _ => (hw x).1
  have hmain := integral_mono_ae i0 ((g1.const_mul (X * Q)).add (i5.const_mul ((X * Q) ^ 5)⁻¹)) hsplit
  simp only [Pi.add_apply] at hmain
  rw [integral_add (g1.const_mul _) (i5.const_mul _), integral_const_mul, integral_const_mul, integral_finsetSum _ fun x _ => (hw x).1] at hmain
  refine hmain.trans ?_
  -- the powers
  set P : ℝ := (r / ℓ) ^ (M.α / 2) * r ^ M.α with hP
  have hP0 : 0 < P := mul_pos (Real.rpow_pos_of_pos (div_pos hr0 hℓ0) _) (Real.rpow_pos_of_pos hr0 _)
  set T : ℝ := (ρ / ℓ) ^ (M.α / 2) with hT
  have hT1 : 1 ≤ T := Real.one_le_rpow ((one_le_div hℓ0).2 hℓρ) (by linarith)
  set W : ℝ := ρ ^ (M.α - 3) with hW
  have hW0 : 0 < W := Real.rpow_pos_of_pos hρ0 _
  have t1 : X * Q * ∫ k, ∑ x, f k x ^ 2 / M.size r x k ∂μ ≤ C * (𝒩 * X * W * T) * P := by
    refine (mul_le_mul_of_nonneg_left g2 (by positivity)).trans_eq ?_
    have e1 := rpow_first (α := M.α) hr0 hℓ0 hρ0
    have e2 : a * κ = ℓ ^ (-M.α) := by
      rw [hκdef, Real.rpow_neg hℓ0.le]
      field_simp
    calc _ = X * 𝒩 * C * W * (Q * (r ^ (2 * M.α) * (a * κ))) := by ring
      _ = X * 𝒩 * C * W * (T * (r / ℓ) ^ (M.α / 2) * r ^ M.α) := by rw [e2, e1]
      _ = _ := by rw [hP]; ring
  have t2 : ((X * Q) ^ 5)⁻¹ * ∑ x, ∫ k, M.size r x k ^ 5 * f k x ^ 2 ∂μ ≤ G * S ^ 5 * A₀ * (𝒩 * X * W * T) * P := by
    refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans ?_
    have e1 := rpow_second hα hr0 hrℓ hℓρ
    rw [← hφ2] at e1
    have e2 : W * P ≤ 𝒩 * X * W * T * P := by
      refine mul_le_mul_of_nonneg_right ?_ hP0.le
      calc W = 1 * 1 * W * 1 := by ring
        _ ≤ 𝒩 * X * W * T := by gcongr
    calc _ = G * S ^ 5 * A₀ * ((Q ^ 5)⁻¹ * (ρ ^ 3 * φ ^ 2)) := by field_simp
      _ ≤ G * S ^ 5 * A₀ * (𝒩 * X * W * T * P) := mul_le_mul_of_nonneg_left (e1.trans e2) (by positivity)
      _ = _ := by ring
  exact (add_le_add t1 t2).trans_eq (by ring)

end Phi44Eps.Proofs.FastPart
