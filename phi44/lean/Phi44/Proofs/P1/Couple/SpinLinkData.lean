module

public import Phi44.Proofs.P1.Couple.TunedScore
public import Phi44.Proofs.P1.Couple.PrecisionSymbol
import Phi44.Proofs.P1.Couple.TorusScale
import Phi44.Proofs.P1.Couple.CriticalCovarianceLimit
import Phi44.Proofs.P1.Couple.PositiveCovariance
import Phi44.Proofs.Foundations.S7.RefMat.ReferenceInvertible
import Phi44.Proofs.Foundations.Fnd.Fourier.Discrete

import Phi44.Proofs.P1.Couple.SpinTranslation
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! Regularity, score and covariance of the spin link in paper
lines 3318–3322. -/

namespace Phi44.Proofs

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal ContDiff

variable {L : ℕ} [NeZero L]

private abbrev evalSite (i : TorusSite L) : TorusField L →L[ℝ] ℝ :=
  ContinuousLinearMap.proj i

private abbrev bond (i : TorusSite L) (k : Fin 4) : TorusField L →L[ℝ] ℝ :=
  evalSite (i + unitSite k) - evalSite i

private noncomputable def linearDrift (mass : ℝ) (i : TorusSite L) :
    TorusField L →L[ℝ] ℝ :=
  (∑ x, ∑ k, bond x k (Pi.single i 1) • bond x k) + mass • evalSite i

private theorem smoothGibbsEnergy (mass g : ℝ) : ContDiff ℝ ∞ (gibbsEnergy L mass g) := by
  unfold gibbsEnergy
  refine ContDiff.sum fun x _ => ?_
  have h₁ : ContDiff ℝ ∞ (fun z : TorusField L => ∑ k, torusGrad L z x k ^ 2) :=
    ContDiff.sum fun k _ => (bond x k).contDiff.pow 2
  exact ((contDiff_const.mul h₁).add (contDiff_const.mul ((evalSite x).contDiff.pow 2))).add
    (contDiff_const.mul ((evalSite x).contDiff.pow 4))

private theorem partialEnergy (mass g : ℝ) (i : TorusSite L) (z : TorusField L) :
    sitePartial i (gibbsEnergy L mass g) z = linearDrift mass i z + g * z i ^ 3 := by
  classical
  have hb (x : TorusSite L) (k : Fin 4) :=
    ((bond x k).hasFDerivAt (x := z)).pow 2
  have hd (x : TorusSite L) :=
    (((HasFDerivAt.fun_sum (u := Finset.univ) fun k _ => hb x k).const_mul (1 / 2 : ℝ)).add
      (((evalSite x).hasFDerivAt (x := z)).pow 2 |>.const_mul (mass / 2))).add
      (((evalSite x).hasFDerivAt (x := z)).pow 4 |>.const_mul (g / 4))
  have hf := (HasFDerivAt.fun_sum (u := Finset.univ) fun x _ => hd x).fderiv
  unfold sitePartial
  rw [show fderiv ℝ (gibbsEnergy L mass g) z = _ from hf]
  simp only [_root_.sum_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul, linearDrift,
    show ∀ (x : TorusSite L) (z : TorusField L), evalSite x z = z x from fun _ _ => rfl,
    Pi.single_apply, Nat.reduceSub, pow_one, nsmul_eq_mul, Nat.cast_ofNat]
  have hquad (x : TorusSite L) :
      1 / 2 * ∑ k : Fin 4, (2 * bond x k z) * bond x k (Pi.single i 1) =
        ∑ k : Fin 4, bond x k (Pi.single i 1) * bond x k z := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [hquad, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true]
  ring

private theorem secondPartialEnergy (mass g : ℝ) (i j : TorusSite L) (z : TorusField L) :
    sitePartial j (sitePartial i (gibbsEnergy L mass g)) z =
      linearDrift mass i (Pi.single j 1) + if i = j then 3 * g * z i ^ 2 else 0 := by
  simp_rw [funext (partialEnergy mass g i)]
  have hd := ((linearDrift mass i).hasFDerivAt (x := z)).add
    (((evalSite i).hasFDerivAt (x := z)).pow 3 |>.const_mul g)
  unfold sitePartial
  rw [show fderiv ℝ (fun z => linearDrift mass i z + g * z i ^ 3) z = _ from hd.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, ContinuousLinearMap.proj_apply,
    Pi.single_apply, Nat.reduceSub, Nat.cast_ofNat, nsmul_eq_mul]
  split <;> ring


private theorem cube_memLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf : MemLp f 6 μ) :
    MemLp (fun z => f z ^ 3) 2 μ := by
  have h := hf.norm_rpow_div (3 : ℝ≥0∞)
  have he : (6 : ℝ≥0∞) / 3 = 2 := by
    rw [← show (2 : ℝ≥0∞) * 3 = 6 by norm_num]
    exact ENNReal.mul_div_cancel_right (by norm_num) (by simp)
  rw [he, ENNReal.toReal_ofNat] at h
  refine h.congr_norm (hf.aestronglyMeasurable.pow 3) (Filter.Eventually.of_forall fun z => ?_)
  change ‖‖f z‖ ^ (3 : ℝ)‖ = ‖f z ^ 3‖
  simp only [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, norm_pow,
    Real.norm_of_nonneg (norm_nonneg _)]

private theorem spin_force_memLp (mass g : ℝ) (i : TorusSite L)
    [IsProbabilityMeasure (torusGibbs L mass g)]
    (hL : ∀ i, MemLp (fun z : TorusField L => z i) 6 (torusGibbs L mass g)) :
    MemLp (sitePartial i (gibbsEnergy L mass g)) 2 (torusGibbs L mass g) := by
  let μ := torusGibbs L mass g
  have he := funext (partialEnergy mass g i)
  rw [he]
  have hTwo (x : TorusSite L) : MemLp (fun z : TorusField L => z x) 2 μ :=
    (hL x).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 6)
  have hId : MemLp (id : TorusField L → TorusField L) 2 μ := memLp_pi_iff.mpr hTwo
  have hLin : MemLp (fun z : TorusField L => linearDrift mass i z) 2 μ :=
    (linearDrift mass i).comp_memLp' hId
  have hCubic : MemLp (fun z : TorusField L => g * z i ^ 3) 2 μ :=
    (cube_memLp (hL i)).const_mul g
  exact hLin.add hCubic

private theorem spin_hessian_lower (mass g : ℝ) (hg : 0 ≤ g) :
    ∃ c : ℝ, HessianGE c (gibbsEnergy L mass g) := by
  let R : Matrix (TorusSite L) (TorusSite L) ℝ := fun x y => -linearDrift mass y (Pi.single x 1)
  obtain ⟨K, hK⟩ := coupling_precision_has_upper_bound R
  refine ⟨-K, fun φ v => ?_⟩
  have h := hK v
  have hr : -(v ⬝ᵥ (R *ᵥ v)) = ∑ x, ∑ y, v x * linearDrift mass y (Pi.single x 1) * v y := by
    simp only [R, dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  have hneg := neg_le_neg h
  rw [hr, ← neg_mul] at hneg
  refine hneg.trans ?_
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  rw [secondPartialEnergy]
  by_cases he : y = x
  · subst y
    simp only [eq_self, ite_true]
    nlinarith only [mul_nonneg (sq_nonneg (v x)) (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hg)
      (sq_nonneg (φ x)))]
  · simp only [he, ite_false, add_zero]
    exact le_rfl

/-- A spin covariance is positive definite and has the Fourier eigenvalues
in (S4). These give the relative force bound and the regularity of the first link. -/
public theorem coupling_tuned_spin_score (hChain : LevelLawChain.Stmt)
    {D : TunedSetup} {g : ℝ} (hg : 0 < g) (T : TunedFlow D g)
    {M : ℕ} {C : ℝ} (hC : 0 ≤ C) (hExp : CouplingTunedExports T M C) :
    let N := D.side M
    let H := gibbsEnergy N (T.lam M) g
    let μ := T.gibbs M
    let S := covariance_secondMoments μ
    let V := fun φ => H φ - 1 / 2 * (φ ⬝ᵥ (S⁻¹ *ᵥ φ))
    S.PosDef ∧ ContDiff ℝ ∞ V ∧ (∀ i, MemLp (sitePartial i V) 2 μ) ∧
      (∃ k : ℝ, HessianGE (-k) V) ∧
      ∀ u : TorusField N, ∑ x, u x ^ 2 = 1 →
        (∫⁻ φ, ENNReal.ofReal ((∑ x, u x * sitePartial x V φ) ^ 2) ∂μ) ^
          (1 / 2 : ℝ) ≤ ENNReal.ofReal (C * g) := by
  intro N H μ S V
  have hD : HasGibbsDensity H := (hChain D.b D.Q M (T.lam M) g hg).1
  let : IsProbabilityMeasure μ := hD.isProbabilityMeasure
  let : IsProbabilityMeasure (torusGibbs N (T.lam M) g) := hD.isProbabilityMeasure
  have hH : ContDiff ℝ ∞ H := smoothGibbsEnergy _ _
  have hTwo : ∀ i, MemLp (fun z : TorusField N => z i) 2 μ :=
    (covariance_subGaussian_L2 hExp.moments).2
  have hSix : ∀ i, MemLp (fun z : TorusField N => z i) 6 μ :=
    (coupling_subGaussian_L6 hExp.moments).2
  have hF := fun i => spin_force_memLp (T.lam M) g i hSix
  have hCov := coupling_gibbs_covariance_posDef hH.continuous.measurable hD hTwo
  have hEq : Matrix.of (fun i j => cov[fun z : TorusField N => z i, fun z => z j; μ]) = S := by
    ext i j
    rw [Matrix.of_apply, covariance_eq_sub (hTwo i) (hTwo j)]
    change _ = ∫ z, z i * z j ∂μ
    rw [show (∫ z, z i ∂μ) = 0 from coupling_torus_spin_mean_zero _ _ _, zero_mul, sub_zero]
    rfl
  have hS : S.PosDef := hEq ▸ hCov
  have hSym : (S⁻¹)ᵀ = S⁻¹ := hS.inv.isHermitian.isSymm.eq
  have hV := (coupling_relative_regular S⁻¹ hSym hH μ hTwo hF).1
  obtain ⟨c, hc⟩ := spin_hessian_lower (L := N) (T.lam M) g hg.le
  obtain ⟨hVF, hB⟩ := coupling_relative_score_from_generator hH hD
    (coupling_gibbsEnergy_translate (T.lam M) g) hTwo hF hS
    (covariance_spin_eigenvalue (T.lam M) g (fun i j => (hTwo i).integrable_mul (hTwo j)))
    (fun p => ⟨(hExp.spinWave p).1, (hExp.spinWave p).2.1⟩)
    (mul_nonneg hC hg.le) (fun p => (hExp.spinWave p).2.2)
  exact ⟨hS, hV, hVF, coupling_relative_curvature S⁻¹ hSym hH hc, hB⟩

end Phi44.Proofs
