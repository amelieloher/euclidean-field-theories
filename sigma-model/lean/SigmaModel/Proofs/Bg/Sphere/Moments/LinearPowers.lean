module

public import SigmaModel.Proofs.Bg.Sphere.Moments.Radial
import SigmaModel.Proofs.Bg.Gauss.Measure.IBP
import SigmaModel.Proofs.Bg.Gauss2.Wick.Moments
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Complex linear moments for SphereAxisMoments and SphereFreeTransform (L6493) -/

public section

open Finset MeasureTheory Matrix

namespace SigmaModel.Bg.SphereMomentProof

noncomputable section

private def sourceCLM {n : ℕ} (z : Fin n → ℂ) : (Fin n → ℝ) →L[ℝ] ℂ :=
  ∑ i, z i • (Complex.ofRealCLM.comp (ContinuousLinearMap.proj i))

private theorem sourceCLM_apply {n : ℕ} (z : Fin n → ℂ) (x : Fin n → ℝ) :
    sourceCLM z x = ∑ i, z i * (x i : ℂ) := by
  simp [sourceCLM, _root_.sum_apply]

private theorem sourceCLM_single {n : ℕ} (z : Fin n → ℂ) (i : Fin n) :
    sourceCLM z (Pi.single i 1) = z i := by
  rw [sourceCLM_apply]
  rw [sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

local notation "γ[" n "]" => gaussianCoords 0 (1 : Matrix (Fin n) (Fin n) ℝ)

private theorem integrable_sourceProduct {n m : ℕ} (z : Fin m → Fin n → ℂ) :
    Integrable (fun x => ∏ j, sourceCLM (z j) x) γ[n] := by
  classical
  simp_rw [sourceCLM_apply, Fintype.prod_sum, prod_mul_distrib]
  refine integrable_finsetSum _ fun a _ => ?_
  simp only [← Complex.ofReal_prod]
  exact ((WickPairings.integrable_coordProduct (1 : Matrix (Fin n) (Fin n) ℝ) a univ).ofReal
    (𝕜 := ℂ)).const_mul _

private theorem integrable_sourcePower {n : ℕ} (z : Fin n → ℂ) (m : ℕ) :
    Integrable (fun x => sourceCLM z x ^ m) γ[n] := by
  simpa using integrable_sourceProduct (m := m) (fun _ => z)

private theorem integrable_coord_sourcePower {n : ℕ} (z : Fin n → ℂ) (m : ℕ) (i : Fin n) :
    Integrable (fun x => (x i : ℂ) * sourceCLM z x ^ m) γ[n] := by
  have h := integrable_sourceProduct (Fin.cons (Pi.single i (1 : ℂ)) (fun _ : Fin m => z))
  simpa [Fin.prod_univ_succ, sourceCLM_apply (Pi.single i (1 : ℂ)), Pi.single_apply, ite_mul]
    using h

private theorem gaussianIBP_coordinate {n : ℕ} (F D : (Fin n → ℝ) → ℂ) (i : Fin n)
    (hF : Integrable F γ[n]) (hD : Integrable D γ[n])
    (hW : Integrable (fun x => (x i : ℂ) * F x) γ[n])
    (hderiv : ∀ x, ∃ L : (Fin n → ℝ) →L[ℝ] ℂ, HasFDerivAt F L x ∧ L (Pi.single i 1) = D x) :
    (∫ x, (x i : ℂ) * F x ∂γ[n]) = ∫ x, D x ∂γ[n] := by
  have hv (x : Fin n → ℝ) : Pi.single i (1 : ℝ) ⬝ᵥ
      ((1 : Matrix (Fin n) (Fin n) ℝ)⁻¹ *ᵥ x) = x i := by
    simp [dotProduct, Pi.single_apply, ite_mul]
  have hprojection (e : ℂ →L[ℝ] ℝ) :
      (∫ x, e ((x i : ℂ) * F x) ∂γ[n]) = ∫ x, e (D x) ∂γ[n] := by
    have he (x) : ∃ L : (Fin n → ℝ) →L[ℝ] ℝ,
        HasFDerivAt (fun x => e (F x)) L x ∧ L (Pi.single i 1) = e (D x) := by
      obtain ⟨L, hL, hd⟩ := hderiv x
      exact ⟨e.comp L, e.hasFDerivAt.comp x hL, congrArg e hd⟩
    have hdiff : Differentiable ℝ (fun x => e (F x)) :=
      fun x => ((he x).choose_spec.1).differentiableAt
    have hD' (x) : fderiv ℝ (fun x => e (F x)) x (Pi.single i 1) = e (D x) := by
      obtain ⟨L, hL, hd⟩ := he x
      rw [hL.fderiv, hd]
    have hW' (x) : (x i : ℝ) * e (F x) = e ((x i : ℂ) * F x) := by
      exact (e.map_smul (x i) (F x)).symm
    have hibp := GaussianIBP.proof (1 : Matrix (Fin n) (Fin n) ℝ) (fun x => e (F x))
      (Pi.single i 1) Matrix.PosDef.one hdiff (e.integrable_comp hF)
      (by simpa only [hD'] using e.integrable_comp hD)
      (by simpa only [hv, hW'] using e.integrable_comp hW)
    simpa only [hv, hD', hW'] using hibp.symm
  apply Complex.ext
  · have h := hprojection Complex.reCLM
    rw [Complex.reCLM.integral_comp_comm hW, Complex.reCLM.integral_comp_comm hD] at h
    exact h
  · have h := hprojection Complex.imCLM
    rw [Complex.imCLM.integral_comp_comm hW, Complex.imCLM.integral_comp_comm hD] at h
    exact h

private theorem gaussian_power_step {n : ℕ} (z : Fin n → ℂ) (m : ℕ) :
    (∫ x, sourceCLM z x ^ (m + 2) ∂γ[n]) =
      ((m + 1 : ℂ) * ∑ i, z i ^ 2) * ∫ x, sourceCLM z x ^ m ∂γ[n] := by
  classical
  let L := sourceCLM z
  have hcoord (i : Fin n) :
      (∫ x, (x i : ℂ) * L x ^ (m + 1) ∂γ[n]) =
        ∫ x, (((m + 1 : ℂ) * z i) * L x ^ m) ∂γ[n] := by
    refine gaussianIBP_coordinate _ _ i (integrable_sourcePower z (m + 1))
      ((integrable_sourcePower z m).const_mul _) (integrable_coord_sourcePower z _ i) ?_
    intro x
    refine ⟨(((m + 1 : ℂ) * L x ^ m) • L), ?_, ?_⟩
    · simpa using (L.hasFDerivAt (x := x)).pow (m + 1)
    · simp only [_root_.smul_apply, smul_eq_mul, L, sourceCLM_single]
      ring
  have hsum (x : Fin n → ℝ) : L x ^ (m + 2) =
      ∑ i, z i * ((x i : ℂ) * L x ^ (m + 1)) := by
    rw [pow_succ', show L x = _ from sourceCLM_apply z x, sum_mul]
    exact sum_congr rfl fun i _ => mul_assoc _ _ _
  change (∫ x, L x ^ (m + 2) ∂γ[n]) = _
  simp_rw [hsum]
  rw [integral_finsetSum _ (fun i _ => (integrable_coord_sourcePower z (m + 1) i).const_mul _)]
  simp only [mul_sum, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  change (∫ x, z i * ((x i : ℂ) * L x ^ (m + 1)) ∂γ[n]) = _
  rw [integral_const_mul, hcoord i, integral_const_mul]
  ring

/-- The product of the odd integers up to (2k-1). -/
@[expose] def oddFactor (k : ℕ) : ℝ :=
  ∏ j ∈ range k, (2 * (j : ℝ) + 1)

private theorem gaussian_even_power {n : ℕ} (z : Fin n → ℂ) (k : ℕ) :
    (∫ x, sourceCLM z x ^ (2 * k) ∂γ[n]) = (oddFactor k : ℂ) * (∑ i, z i ^ 2) ^ k := by
  induction k with
  | zero => simp [oddFactor]
  | succ k ih =>
    have ho : oddFactor (k + 1) = oddFactor k * (2 * (k : ℝ) + 1) := prod_range_succ _ _
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, gaussian_power_step, ih, ho, pow_succ]
    push_cast
    ring

/-- The even power of a complex linear source on the sphere, with its bilinear square. -/
theorem sphere_even_power {n : ℕ} (hn : 0 < n) (z : Fin n → ℂ) (k : ℕ) :
    (∫ q : Sph n, (∑ i, z i * ((q : Amb n) i : ℂ)) ^ (2 * k) ∂sphUnif n) =
      (oddFactor k : ℂ) * (∑ i, z i ^ 2) ^ k / (sphereMomentDenom n k : ℂ) := by
  let f (x : Amb n) := sourceCLM z x.ofLp ^ (2 * k)
  have hf (r : ℝ) (q : Sph n) (_ : 0 < r) : f (r • q.1) = r ^ (2 * k) • f q.1 := by
    change (sourceCLM z (r • q.1.ofLp)) ^ (2 * k) = _
    simp only [map_smul, Complex.real_smul, mul_pow, Complex.ofReal_pow, f]
  have h := integral_even_homogeneous hn k f hf
  change (∫ x, sourceCLM z x ^ (2 * k) ∂γ[n]) = _ at h
  rw [gaussian_even_power] at h
  have hpos : 0 < sphereMomentDenom n k := by
    unfold sphereMomentDenom
    exact prod_pos fun j _ => by positivity
  apply (eq_div_iff (Complex.ofReal_ne_zero.mpr hpos.ne')).mpr
  simp only [Complex.real_smul, f, sourceCLM_apply] at h
  rw [mul_comm]
  exact h.symm

end

end SphereMomentProof

end SigmaModel.Bg
