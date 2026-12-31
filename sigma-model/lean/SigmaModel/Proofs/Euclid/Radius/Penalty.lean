module

public import SigmaModel.Proofs.Euclid.Radius.PenaltyTests
public import SigmaModel.Proofs.Euclid.Gibbs.IBP
public import SigmaModel.Proofs.Euclid.Radius.PenaltyArithmetic
public import SigmaModel.Proofs.Euclid.Radius.MomentHolder

/-!
# EuclidPenaltyMoment
The weighted radial test and Hölder estimate, P2:L2552–2557.
-/

public section

open MeasureTheory Finset
open scoped NNReal ENNReal
open SigmaModel.Bg.Homotopy SigmaModel.EuclidRadius

namespace SigmaModel.EuclidRadius

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

private theorem radial_force_lower
    (W f G : EuclidCoords ι d → ℝ) (hW : Bg.HasPolynomialJets W)
    (hf : Bg.HasPolynomialJets f) (hG : Bg.HasPolynomialJets G)
    (b : ℝ) (hb : 0 < b) (z z0 : EuclidCoords ι d) (x : ι)
    (hResidual : 0 ≤ ∑ k, (z (x,k)-z0 (x,k)) *
      euclidGrad (fun u => W u-b⁻¹*f u-G u) z (x,k)) :
    let dot := fun (F : EuclidCoords ι d → ℝ) =>
      ∑ k, (z (x,k)-z0 (x,k))*euclidGrad F z (x,k)
    dot f - b*‖euclidSite (z-z0) x‖*‖euclidSite (euclidGrad G z) x‖ ≤ b*dot W := by
  dsimp only
  have hdW := hW.1.differentiable (by simp)
  have hdf := hf.1.differentiable (by simp)
  have hdG := hG.1.differentiable (by simp)
  have hd1 : Differentiable ℝ (fun u => b⁻¹*f u) := hdf.const_mul _
  have hd2 : Differentiable ℝ (fun u => W u-b⁻¹*f u) := hdW.sub hd1
  have he (k : Fin d) : euclidGrad (fun u => W u-b⁻¹*f u-G u) z (x,k) =
      euclidGrad W z (x,k)-b⁻¹*euclidGrad f z (x,k)-euclidGrad G z (x,k) := by
    simp only [euclidGrad, coord_sub hd2 hdG, coord_sub hdW hd1, coord_const_mul hdf]
  simp only [he, mul_sub, sum_sub_distrib, ← mul_assoc] at hResidual
  simp_rw [mul_comm (_ - _) b⁻¹, mul_assoc, ← mul_sum] at hResidual
  have h := site_dot_le (-(z-z0)) (euclidGrad G z) x
  have he' : euclidSite (-(z-z0)) x = -euclidSite (z-z0) x := by ext k; rfl
  rw [he', norm_neg] at h
  simp only [Pi.neg_apply, Pi.sub_apply, neg_mul, sum_neg_distrib] at h
  have hh := mul_le_mul_of_nonneg_left hResidual hb.le
  rw [mul_sub, mul_sub, ← mul_assoc, mul_inv_cancel₀ hb.ne', one_mul] at hh
  have hg := mul_le_mul_of_nonneg_left h hb.le
  linarith

private theorem penalty_integral_bound (hn : EuclidNormalize.Stmt) (hi : EuclidIBP.Stmt)
    (j : ℕ) (γ b A : ℝ) (W f G : EuclidCoords ι d → ℝ) (z0 : EuclidCoords ι d) (x : ι)
    (hb : 0 < b) (hA : 0 ≤ A) (hW : EuclidPotential W γ)
    (hf : Bg.HasPolynomialJets f) (hG : Bg.HasPolynomialJets G)
    (hConv : ∀ z, 0 ≤ f z ∧ f z ≤ ∑ k, (z (x,k)-z0 (x,k))*euclidGrad f z (x,k))
    (hResidual : ∀ z, 0 ≤ ∑ k, (z (x,k)-z0 (x,k))*
      euclidGrad (fun u => W u-b⁻¹*f u-G u) z (x,k))
    (hSmall : ∀ z, f z ≤ 2*j →
      |∑ k, (z (x,k)-z0 (x,k))*euclidGrad f z (x,k)| ≤
        A*(1+‖euclidSite (z-z0) x‖^2)) :
    let μ := euclidLaw b W
    let H := fun z => 1+f z
    let R := fun z => ‖euclidSite (z-z0) x‖
    let L := fun z => (d : ℝ)+1+b*R z*‖euclidSite (euclidGrad G z) x‖
    let K := ((2*j+1 : ℕ) : ℝ)
    (∫ z, H z^(j+1) ∂μ) ≤
      2*(∫ z, H z^j*L z ∂μ) + K^(j+1) + 2*j*K^j*A*(1+∫ z, R z^2 ∂μ) := by
  dsimp only
  let μ := euclidLaw b W
  let H := fun z => 1+f z
  let R := fun z => ‖euclidSite (z-z0) x‖
  let N := fun z => ‖euclidSite (euclidGrad G z) x‖
  let L := fun z => (d : ℝ)+1+b*R z*N z
  let K := ((2*j+1 : ℕ) : ℝ)
  let F := fun (k : Fin d) z => (z (x,k)-z0 (x,k))*H z^j
  let Q := fun z => ∑ k, Bg.coordDeriv (x,k) (F k) z
  let T := fun z => ∑ k, F k z * euclidGrad W z (x,k)
  let dot := fun (U : EuclidCoords ι d → ℝ) z =>
    ∑ k, (z (x,k)-z0 (x,k))*euclidGrad U z (x,k)
  have hH0 (z) : 0 ≤ H z := by dsimp [H]; linarith [(hConv z).1]
  have hHJ : Bg.HasPolynomialJets H := jets_add (jets_const _) hf
  have hRI : Integrable (fun z => R z^2) μ := memLp_one_iff_integrable.mp (by
    have hJ := site_norm_sq_jets (fun z : EuclidCoords ι d => z-z0) x
      (fun c => jets_sub (jets_proj c) (jets_const (z0 c)))
    simpa using (hn d γ b W hb hW).2.2.2 _ hJ 1)
  have hHI : Integrable (fun z => H z^(j+1)) μ := memLp_one_iff_integrable.mp (by
    simpa using (hn d γ b W hb hW).2.2.2 _ (jets_pow hHJ (j+1)) 1)
  have hHL : Integrable (fun z => H z^j*L z) μ := by
    have h1 : MemLp (fun z => H z^j) 2 μ := by
      simpa using (hn d γ b W hb hW).2.2.2 _ (jets_pow hHJ j) 2
    have h2 : MemLp L 2 μ := by simpa using regular_force_memLp hn γ b W G hb hW hG z0 x 2
    exact h1.integrable_mul h2
  let : IsProbabilityMeasure μ := (hn d γ b W hb hW).2.2.1
  obtain ⟨hQI, hTI, hIBP⟩ := penalty_site_ibp hi γ b W f hb hW hf z0 x j
  have hQ (z) : Q z = (d : ℝ)*H z^j + (j : ℝ)*H z^(j-1)*dot f z :=
    penalty_test_derivative f hf z z0 x j
  have hT (z) : T z = H z^j*dot W z := by
    simp only [T, F, dot, mul_sum]
    exact sum_congr rfl (fun k _ => by ring)
  have hpoint (z) : H z^(j+1) ≤
      2*(b*T z-Q z) + 2*(H z^j*L z) + K^(j+1) + 2*j*K^j*A*(1+R z^2) := by
    have hp := penalty_pointwise j (f z) (dot f z) (A*(1+R z^2))
      (hConv z).1 (hConv z).2 (by positivity)
      (fun h => (le_abs_self _).trans (hSmall z h))
    have hgrad := radial_force_lower W f G hW.2.1 hf hG b hb z z0 x (hResidual z)
    change dot f z - b*R z*N z ≤ b*dot W z at hgrad
    have hprod := mul_le_mul_of_nonneg_left hgrad (pow_nonneg (hH0 z) j)
    have hnon : 0 ≤ H z^j := pow_nonneg (hH0 z) _
    rw [hQ, hT]
    change H z^(j+1) ≤ 2*(H z^j*dot f z - (j : ℝ)*H z^(j-1)*dot f z) +
      H z^j + K^(j+1) + 2*j*K^j*(A*(1+R z^2)) at hp
    dsimp [L]
    linarith only [hp, hprod, hnon]
  have hI1 : Integrable (fun z => 2*(b*T z-Q z)) μ :=
    ((hTI.const_mul b).sub hQI).const_mul 2
  have hI2 : Integrable (fun z => 2*(H z^j*L z)) μ := hHL.const_mul 2
  have hI3 : Integrable (fun _ : EuclidCoords ι d => K^(j+1)) μ := integrable_const _
  have hI4 : Integrable (fun z => 2*j*K^j*A*(1+R z^2)) μ :=
    ((integrable_const (1 : ℝ)).add hRI).const_mul _
  have hI12 : Integrable (fun z => 2*(b*T z-Q z) + 2*(H z^j*L z)) μ := hI1.add hI2
  have hI123 : Integrable (fun z => 2*(b*T z-Q z) + 2*(H z^j*L z) + K^(j+1)) μ :=
    hI12.add hI3
  have h := integral_mono hHI (hI123.add hI4) hpoint
  change (∫ z, H z^(j+1) ∂μ) ≤
    ∫ z, 2*(b*T z-Q z) + 2*(H z^j*L z) + K^(j+1) + 2*j*K^j*A*(1+R z^2) ∂μ at h
  change Integrable Q μ at hQI
  change Integrable T μ at hTI
  rw [integral_add hI123 hI4,
    integral_add hI12 hI3, integral_add hI1 hI2,
    integral_const_mul, integral_sub (hTI.const_mul b) hQI,
    integral_const_mul, integral_const_mul, integral_const, integral_const_mul,
    integral_add (integrable_const _) hRI, integral_const] at h
  change (∫ z, Q z ∂μ) = b*(∫ z, T z ∂μ) at hIBP
  rw [hIBP, sub_self, mul_zero, zero_add] at h
  simpa only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] using h

end SigmaModel.EuclidRadius

namespace SigmaModel

theorem EuclidPenaltyMoment.proof : EuclidPenaltyMoment.Stmt := by
  have hn : EuclidNormalize.Stmt := EuclidNormalize.proof
  have hi : EuclidIBP.Stmt := EuclidIBP.proof
  intro ι _ _ d j γ b A W f G z0 x hb hA hW hf hG
  dsimp only
  intro hConv hResidual hSmall
  let μ := euclidLaw b W
  let H := fun z => 1+f z
  let R := fun z => ‖euclidSite (z-z0) x‖
  let L := fun z => (d : ℝ)+1+b*R z*‖euclidSite (euclidGrad G z) x‖
  let K := ((2*j+1 : ℕ) : ℝ)
  let C := K^(j+1)+2*j*K^j*A*(1+∫ z, R z^2 ∂μ)
  have hH0 (z) : 0 ≤ H z := by dsimp [H]; linarith [(hConv z).1]
  have hL0 (z) : 0 ≤ L z := by dsimp [L, R]; positivity
  have hMemH : MemLp H ((j+1 : ℕ) : ℝ≥0∞) μ := by
    simpa using (hn d γ b W hb hW).2.2.2 H (jets_add (jets_const _) hf) (j+1 : ℕ)
  have hMemL : MemLp L ((j+1 : ℕ) : ℝ≥0∞) μ := by
    simpa using regular_force_memLp hn γ b W G hb hW hG z0 x (j+1 : ℕ)
  let X := euclidLp μ ((j+1 : ℕ) : ℝ≥0) H
  let Y := euclidLp μ ((j+1 : ℕ) : ℝ≥0) L
  have hY : 0 ≤ Y := ENNReal.toReal_nonneg
  have hC : 0 ≤ C := by
    have hR : 0 ≤ ∫ z, R z^2 ∂μ := integral_nonneg fun z => sq_nonneg _
    dsimp [C, K]
    positivity
  have h := penalty_integral_bound hn hi j γ b A W f G z0 x hb hA hW hf hG
    hConv hResidual hSmall
  change (∫ z, H z^(j+1) ∂μ) ≤ 2*(∫ z, H z^j*L z ∂μ) +
    K^(j+1)+2*j*K^j*A*(1+∫ z, R z^2 ∂μ) at h
  rw [← euclidLp_nat_power μ H (j+1) (by omega) hH0 hMemH] at h
  have hholder := integral_power_mul_le_lp μ H L j hH0 hL0 hMemH hMemL
  change (∫ z, H z^j*L z ∂μ) ≤ X^j*Y at hholder
  have hbound : X^(j+1) ≤ 2*Y*X^j+C := by
    change X^(j+1) ≤ _ at h
    dsimp [C]
    linarith only [h, hholder]
  refine ⟨hMemH, ?_⟩
  have hfinal := power_bound_to_root j hY hC hbound
  simpa only [X, Y, C, K, H, L, R, μ, Nat.cast_add, Nat.cast_one] using hfinal

end SigmaModel
