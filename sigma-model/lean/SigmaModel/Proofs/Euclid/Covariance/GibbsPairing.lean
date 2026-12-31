module

public import SigmaModel.Statements.Euclid.Flow
public import SigmaModel.Proofs.Bg.Gauss2.Homotopy.Jets
public import SigmaModel.Proofs.Euclid.Gibbs.Normalize
public import SigmaModel.Proofs.Euclid.Gibbs.IBP

/-!
# Gibbs pairing of the scalar generator
The integration by parts in EuclidCovarianceIdentity, P2:L2616–2619.
-/

public section

open MeasureTheory Finset
open scoped ENNReal NNReal

namespace SigmaModel.EuclidCovariance

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

theorem polynomial_grad (f : EuclidCoords ι d → ℝ) (hf : Bg.HasPolynomialJets f)
    (c : EuclidCoord ι d) : Bg.HasPolynomialJets (fun z => euclidGrad f z c) :=
  (Bg.HasPolynomialJetsAlgebra.proof f f hf hf).2.2.2.2 c

theorem polynomial_mul (f g : EuclidCoords ι d → ℝ)
    (hf : Bg.HasPolynomialJets f) (hg : Bg.HasPolynomialJets g) :
    Bg.HasPolynomialJets (fun z => f z * g z) :=
  (Bg.HasPolynomialJetsAlgebra.proof f g hf hg).2.1

theorem generator_pairing (b γ : ℝ) (W f h : EuclidCoords ι d → ℝ)
    (hb : 0 < b) (hW : EuclidPotential W γ)
    (hf : Bg.HasPolynomialJets f) (hh : Bg.HasPolynomialJets h) :
    (∫ z, euclidGenerator b W f z * h z ∂euclidLaw b W) =
      b⁻¹ * ∫ z, ∑ c, euclidGrad f z c * euclidGrad h z c ∂euclidLaw b W := by
  let μ := euclidLaw b W
  have hI (g : EuclidCoords ι d → ℝ) (hg : Bg.HasPolynomialJets g) :
      Integrable g μ :=
    memLp_one_iff_integrable.mp ((EuclidNormalize.proof d γ b W hb hW).2.2.2 g hg 1)
  let A (c : EuclidCoord ι d) z := euclidGrad W z c * euclidGrad f z c * h z
  let B (c : EuclidCoord ι d) z := Bg.coordDeriv c (Bg.coordDeriv c f) z * h z
  let C (c : EuclidCoord ι d) z := euclidGrad f z c * euclidGrad h z c
  have hA (c : EuclidCoord ι d) : Integrable (A c) μ :=
    hI _ (polynomial_mul _ _ (polynomial_mul _ _ (polynomial_grad W hW.2.1 c)
      (polynomial_grad f hf c)) hh)
  have hB (c : EuclidCoord ι d) : Integrable (B c) μ :=
    hI _ (polynomial_mul _ _ (polynomial_grad _ (polynomial_grad f hf c) c) hh)
  have hC (c : EuclidCoord ι d) : Integrable (C c) μ :=
    hI _ (polynomial_mul _ _ (polynomial_grad f hf c) (polynomial_grad h hh c))
  have hpair (c : EuclidCoord ι d) :
      (∫ z, A c z ∂μ) - b⁻¹ * (∫ z, B c z ∂μ) =
        b⁻¹ * ∫ z, C c z ∂μ := by
    let g := fun z => euclidGrad f z c * h z
    have hg := polynomial_mul _ _ (polynomial_grad f hf c) hh
    have he := (EuclidIBP.proof d γ b W g hb hW hg c).2.2
    have hd (z : EuclidCoords ι d) : Bg.coordDeriv c g z = B c z + C c z := by
      change fderiv ℝ ((fun z => euclidGrad f z c) * h) z (Pi.single c 1) = _
      rw [fderiv_mul ((polynomial_grad f hf c).1.differentiable
        (by simp)).differentiableAt (hh.1.differentiable (by simp)).differentiableAt]
      simp only [add_apply, smul_apply, smul_eq_mul, B, C, euclidGrad, Bg.coordDeriv]
      rw [show (fun z => fderiv ℝ f z (Pi.single c 1)) = Bg.coordDeriv c f from rfl]
      ring
    have ha (z : EuclidCoords ι d) : g z * euclidGrad W z c = A c z := by
      dsimp [g, A]
      ring
    simp_rw [hd, ha] at he
    rw [integral_add (hB c) (hC c)] at he
    field_simp [ne_of_gt hb]
    linarith
  calc
    _ = ∫ z, ∑ c, (A c z - b⁻¹ * B c z) ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with z
      simp only [euclidGenerator, sum_mul, sub_mul, A, B, mul_assoc]
    _ = ∑ c, ((∫ z, A c z ∂μ) - b⁻¹ * ∫ z, B c z ∂μ) := by
      rw [integral_finsetSum _ (f := fun c z => A c z - b⁻¹ * B c z)
        (fun c _ => (hA c).sub ((hB c).const_mul _))]
      apply sum_congr rfl
      intro c _
      rw [integral_sub (hA c) ((hB c).const_mul _), integral_const_mul]
    _ = _ := by
      simp_rw [hpair]
      rw [← mul_sum, integral_finsetSum _ (fun c _ => hC c)]

theorem gibbs_norm_moments (b γ : ℝ) (W : EuclidCoords ι d → ℝ)
    (hb : 0 < b) (hW : EuclidPotential W γ) (p : ℝ≥0) :
    MemLp (fun z => ‖z‖) (p : ℝ≥0∞) (euclidLaw b W) := by
  have h : MemLp (fun z : EuclidCoords ι d => z) (p : ℝ≥0∞) (euclidLaw b W) :=
    MemLp.of_eval fun c => (EuclidNormalize.proof d γ b W hb hW).2.2.2 _
      ((Bg.HasPolynomialJetsAlgebra.proof W W hW.2.1 hW.2.1).2.2.2.1 c) p
  exact h.norm

theorem grad_le_jet (f : EuclidCoords ι d → ℝ) (z : EuclidCoords ι d)
    (c : EuclidCoord ι d) :
    |euclidGrad f z c| ≤ ‖iteratedFDeriv ℝ 1 f z‖ := by
  rw [euclidGrad, Bg.coordDeriv, ← Real.norm_eq_abs, norm_iteratedFDeriv_one]
  simpa only [Pi.norm_single, norm_one, mul_one] using
    (fderiv ℝ f z).le_opNorm (Pi.single c 1)

theorem second_le_jet (f : EuclidCoords ι d → ℝ) (hf : Bg.HasPolynomialJets f)
    (z : EuclidCoords ι d) (c e : EuclidCoord ι d) :
    |Bg.coordDeriv c (Bg.coordDeriv e f) z| ≤ ‖iteratedFDeriv ℝ 2 f z‖ := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    ((hf.1.fderiv_right (m := 1) (by simp)).differentiable (by simp)).differentiableAt
  change ‖fderiv ℝ (fun z => fderiv ℝ f z (Pi.single e 1)) z (Pi.single c 1)‖ ≤ _
  rw [fderiv_clm_apply hd (differentiableAt_const (Pi.single e (1 : ℝ)))]
  have hz : fderiv ℝ (fun _ : EuclidCoords ι d => (Pi.single e 1 : EuclidCoords ι d)) z = 0 :=
    (hasFDerivAt_const (x := z) (c := (Pi.single e 1 : EuclidCoords ι d))).fderiv
  rw [hz, ContinuousLinearMap.comp_zero, zero_add]
  change ‖fderiv ℝ (fderiv ℝ f) z (Pi.single c 1) (Pi.single e 1)‖ ≤ _
  let m : Fin 2 → EuclidCoords ι d := ![Pi.single c 1, Pi.single e 1]
  have hh := (iteratedFDeriv ℝ 2 f z).le_opNorm m
  rw [iteratedFDeriv_two_apply, Fin.prod_univ_two] at hh
  simpa [m, Pi.norm_single] using hh

end

end SigmaModel.EuclidCovariance
