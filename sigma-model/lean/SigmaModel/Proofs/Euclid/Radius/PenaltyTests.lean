module

public import SigmaModel.Proofs.Euclid.Radius.WeightedGradient
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Polynomial tests for the penalty bound
P2:L2552–2557, including a polynomial majorant of the radial regular force.
-/

public section

open MeasureTheory Finset
open scoped NNReal ENNReal
open SigmaModel.Bg.Homotopy

namespace SigmaModel.EuclidRadius

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

omit [DecidableEq ι] in
theorem site_norm_sq_jets (v : EuclidCoords ι d → EuclidCoords ι d) (x : ι)
    (hv : ∀ c, Bg.HasPolynomialJets (fun z => v z c)) :
    Bg.HasPolynomialJets (fun z => ‖euclidSite (v z) x‖^2) := by
  have h := jets_sum univ (f := fun k : Fin d => fun z => v z (x,k)^2)
    (fun k _ => jets_pow (hv (x,k)) 2)
  convert h using 1
  ext z
  rw [site_sq, Finset.sum_apply]

omit [DecidableEq ι] in
theorem site_norm_continuous (v : EuclidCoords ι d → EuclidCoords ι d) (x : ι)
    (hv : ∀ c, Bg.HasPolynomialJets (fun z => v z c)) :
    Continuous (fun z => ‖euclidSite (v z) x‖) := by
  have h := Real.continuous_sqrt.comp (site_norm_sq_jets v x hv).1.continuous
  convert h using 1
  ext z
  simp [Real.sqrt_sq (norm_nonneg _)]

theorem regular_force_memLp (hn : EuclidNormalize.Stmt) (γ b : ℝ)
    (W G : EuclidCoords ι d → ℝ) (hb : 0 < b) (hW : EuclidPotential W γ)
    (hG : Bg.HasPolynomialJets G) (z0 : EuclidCoords ι d) (x : ι) (p : ℝ≥0) :
    MemLp (fun z => (d : ℝ)+1+b*‖euclidSite (z-z0) x‖*‖euclidSite (euclidGrad G z) x‖)
      (p : ℝ≥0∞) (euclidLaw b W) := by
  let R := fun z => ‖euclidSite (z-z0) x‖
  let N := fun z => ‖euclidSite (euclidGrad G z) x‖
  have hShift (c : EuclidCoord ι d) : Bg.HasPolynomialJets (fun z : EuclidCoords ι d => (z-z0) c) :=
    jets_sub (jets_proj c) (jets_const _)
  have hGrad (c : EuclidCoord ι d) : Bg.HasPolynomialJets (fun z => euclidGrad G z c) :=
    jets_coordDeriv hG c
  have hRJ : Bg.HasPolynomialJets (fun z => R z ^ 2) :=
    site_norm_sq_jets _ x hShift
  have hNJ : Bg.HasPolynomialJets (fun z => N z ^ 2) :=
    site_norm_sq_jets _ x hGrad
  have hRC : Continuous R := site_norm_continuous _ x hShift
  have hNC : Continuous N := site_norm_continuous _ x hGrad
  have hL : Continuous (fun z => (d : ℝ)+1+b*R z*N z) :=
    continuous_const.add ((continuous_const.mul hRC).mul hNC)
  let P := fun z => (d : ℝ)+1+b*(R z^2+N z^2)
  have hP : Bg.HasPolynomialJets P :=
    jets_add (jets_const _) (jets_mul (jets_const _) (jets_add hRJ hNJ))
  apply ((hn d γ b W hb hW).2.2.2 P hP p).mono' hL.aestronglyMeasurable
  apply ae_of_all
  intro z
  change ‖(d : ℝ)+1+b*R z*N z‖ ≤ P z
  have hR0 : 0 ≤ R z := norm_nonneg _
  have hN0 : 0 ≤ N z := norm_nonneg _
  rw [Real.norm_of_nonneg (by positivity)]
  have h : R z*N z ≤ R z^2+N z^2 := by
    nlinarith [sq_nonneg (R z-N z), sq_nonneg (R z), sq_nonneg (N z)]
  dsimp [P]
  nlinarith [mul_le_mul_of_nonneg_left h hb.le]

theorem penalty_test_derivative (f : EuclidCoords ι d → ℝ) (hf : Bg.HasPolynomialJets f)
    (z z0 : EuclidCoords ι d) (x : ι) (j : ℕ) :
    (∑ k : Fin d, Bg.coordDeriv (x,k) (fun z => (z (x,k)-z0 (x,k))*(1+f z)^j) z) =
      (d : ℝ)*(1+f z)^j +
        (j : ℝ)*(1+f z)^(j-1) * ∑ k : Fin d, (z (x,k)-z0 (x,k))*euclidGrad f z (x,k) := by
  have hDiff := hf.1.differentiable (by simp)
  have hH : Differentiable ℝ (fun z => 1+f z) := hDiff.const_add _
  have he (k : Fin d) :
      Bg.coordDeriv (x,k) (fun z => (z (x,k)-z0 (x,k))*(1+f z)^j) z =
        (1+f z)^j + (j : ℝ)*(1+f z)^(j-1)*
          ((z (x,k)-z0 (x,k))*euclidGrad f z (x,k)) := by
    have hd : Differentiable ℝ (fun z : EuclidCoords ι d => z (x,k)-z0 (x,k)) :=
      (jets_sub (jets_proj _) (jets_const _)).1.differentiable (by simp)
    have hp : Differentiable ℝ (fun z => (1+f z)^j) := hH.pow _
    rw [coord_mul hd hp, coord_pow hH, coord_const_add, coord_shift, ite_eq_left rfl]
    change _ = (1+f z)^j + _ * _ * ((z (x,k)-z0 (x,k))*Bg.coordDeriv (x,k) f z)
    ring
  simp only [he, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_sum]

theorem penalty_site_ibp (hi : EuclidIBP.Stmt) (γ b : ℝ)
    (W f : EuclidCoords ι d → ℝ) (hb : 0 < b) (hW : EuclidPotential W γ)
    (hf : Bg.HasPolynomialJets f) (z0 : EuclidCoords ι d) (x : ι) (j : ℕ) :
    let μ := euclidLaw b W
    let F := fun (k : Fin d) z => (z (x,k)-z0 (x,k))*(1+f z)^j
    let Q := fun z => ∑ k, Bg.coordDeriv (x,k) (F k) z
    let T := fun z => ∑ k, F k z * euclidGrad W z (x,k)
    Integrable Q μ ∧ Integrable T μ ∧ (∫ z, Q z ∂μ) = b * ∫ z, T z ∂μ := by
  dsimp only
  let F := fun (k : Fin d) z => (z (x,k)-z0 (x,k))*(1+f z)^j
  have hF (k : Fin d) : Bg.HasPolynomialJets (F k) :=
    jets_mul (jets_sub (jets_proj _) (jets_const _)) (jets_pow (jets_add (jets_const _) hf) j)
  have h k := hi d γ b W (F k) hb hW (hF k) (x,k)
  have hQ k := (h k).1
  have hT k := (h k).2.1
  refine ⟨integrable_finsetSum _ (fun k _ => hQ k),
    integrable_finsetSum _ (fun k _ => hT k), ?_⟩
  rw [integral_finsetSum _ (fun k _ => hQ k), integral_finsetSum _ (fun k _ => hT k), mul_sum]
  exact sum_congr rfl (fun k _ => (h k).2.2)

end SigmaModel.EuclidRadius
