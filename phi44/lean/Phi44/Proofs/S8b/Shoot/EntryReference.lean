module

public import Phi44.Defs.S8a.Coords
import Phi44.Proofs.Foundations.S7.RefMat.ReferenceInvertible
import Phi44.Proofs.S7.Levels.LevelZero
import Phi44.Proofs.S7b.Mix.Reference
import Phi44.Proofs.S7.Ref.FineCovariance
import Phi44.Proofs.Foundations.Fnd.Walk.Gaussian
import Phi44.Proofs.Foundations.Fnd.Walk.Torus

/-! Level-zero Gaussian geometry for the shooting argument, paper
line 2291. The width-one block calculation follows the proof in
`Phi44.Proofs.S7.Levels.LevelZero`. -/

open MeasureTheory ProbabilityTheory
open Filter Set
open scoped Topology
open scoped Matrix

namespace Phi44.Proofs

private def refSiteEquiv {P Q : ℕ} (h : P = Q) : TorusSite P ≃ TorusSite Q := by
  subst Q
  exact Equiv.refl _

private theorem refSiteEquiv_apply_cast {P Q : ℕ} [NeZero P] (h : P = Q)
    (y : TorusSite P) (k : Fin 4) :
    refSiteEquiv h y k = ((y k).val : ZMod Q) := by
  subst Q
  exact (ZMod.natCast_zmod_val (y k)).symm

private theorem cdist_eq_zero {P : ℕ} {a b : ZMod P} : cdist a b = 0 ↔ a = b := by
  simp only [cdist, min_eq_zero, ZMod.val_eq_zero, sub_eq_zero, eq_comm (a := b), or_self]

private theorem blockAvg_one (N : ℕ) [NeZero N] :
    blockAvg 1 N = (1 : Matrix (TorusSite (1 * N)) (TorusSite (1 * N)) ℝ).submatrix
      (refSiteEquiv (Nat.one_mul N).symm) id := by
  classical
  ext y x
  have hs : scaleSite 1 y = refSiteEquiv (Nat.one_mul N).symm y := by
    funext k
    simp only [scaleSite, Nat.mul_one, refSiteEquiv_apply_cast]
  have hb : inBlock 1 y x ↔ x = scaleSite 1 y := by
    unfold inBlock torusDistInf
    norm_num only [Nat.cast_one]
    have hzero (n : ℕ) : (n : ℝ) < 1 / 2 ↔ n = 0 := by
      rcases n with _ | n
      · norm_num
      · have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
        simp only [Nat.succ_ne_zero, iff_false]
        linarith
    rw [hzero]
    change Finset.univ.sup _ = ⊥ ↔ _
    rw [Finset.sup_eq_bot_iff]
    simp only [Finset.mem_univ, true_implies, Nat.bot_eq_zero, cdist_eq_zero, funext_iff]
  simp only [blockAvg, Matrix.of_apply, hb, hs, Nat.cast_one, one_pow, inv_one,
    Matrix.submatrix_apply, Matrix.one_apply, id_eq, eq_comm]

private theorem compress_one (s K : ℕ) [NeZero s] [NeZero K] (hs : s = 1) (ν u : ℝ) :
    blockAvg s K * (ν • (-laplacian (s * K) * (smoothing (s * K))⁻¹) +
      u • (1 : Matrix (TorusSite (s * K)) (TorusSite (s * K)) ℝ))⁻¹ * (blockAvg s K)ᵀ =
      (ν • (-laplacian K * (smoothing K)⁻¹) +
        u • (1 : Matrix (TorusSite K) (TorusSite K) ℝ))⁻¹ := by
  subst s
  let e := refSiteEquiv (Nat.one_mul K).symm
  have henergy (P Q : ℕ) [NeZero P] [NeZero Q] (h : P = Q) :
      (ν • (-laplacian Q * (smoothing Q)⁻¹) +
        u • (1 : Matrix (TorusSite Q) (TorusSite Q) ℝ)).submatrix
          (refSiteEquiv h) (refSiteEquiv h) =
        ν • (-laplacian P * (smoothing P)⁻¹) + u • 1 := by
    subst Q
    rfl
  rw [blockAvg_one, Matrix.transpose_submatrix, Matrix.transpose_one]
  let G := (ν • (-laplacian (1 * K) * (smoothing (1 * K))⁻¹) +
    u • (1 : Matrix (TorusSite (1 * K)) (TorusSite (1 * K)) ℝ))⁻¹
  change ((1 : Matrix (TorusSite (1 * K)) (TorusSite (1 * K)) ℝ).submatrix e id) * G *
    ((1 : Matrix (TorusSite (1 * K)) (TorusSite (1 * K)) ℝ).submatrix id e) = _
  have hleft := Matrix.one_submatrix_mul e (Equiv.refl _) G
  have hright := Matrix.mul_submatrix_one (Equiv.refl _) e (G.submatrix e id)
  simp only [Equiv.refl_symm, Equiv.coe_refl, Function.id_comp] at hleft hright
  rw [hleft, hright]
  simp only [Matrix.submatrix_submatrix, Function.comp_id, Function.id_comp]
  dsimp only [G]
  rw [← Matrix.inv_submatrix_equiv, henergy]

private theorem refCov_zero_eq (b K : ℕ) [NeZero b] [NeZero K] (ν u : ℝ) :
    refCov b 0 K ν u =
      (ν • (-laplacian K * (smoothing K)⁻¹) +
        u • (1 : Matrix (TorusSite K) (TorusSite K) ℝ))⁻¹ := by
  unfold refCov refEnergy
  simp only [pow_zero, one_pow, div_one, tau, Finset.range_zero, Finset.sum_empty, zero_smul, add_zero]
  exact compress_one (b ^ 0) K (pow_zero b) ν u

/-- The inverse covariance at level zero is affine in the reference mass. -/
public theorem shooting_refPrecision_zero (b N : ℕ) [NeZero b] [NeZero N]
    {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) :
    (refCov b 0 N ν t)⁻¹ =
      ν • (-laplacian N * (smoothing N)⁻¹) +
        t • (1 : Matrix (TorusSite N) (TorusSite N) ℝ) := by
  let R : Matrix (TorusSite N) (TorusSite N) ℝ :=
    ν • (-laplacian N * (smoothing N)⁻¹) + t • 1
  have hpos := ((referenceMatricesPosDef N).2 b 0 ν t hν ht).2
  rw [refCov_zero_eq] at hpos ⊢
  change R⁻¹⁻¹ = R
  exact Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.isUnit_nonsing_inv_iff.mp hpos.isUnit))

/-- The mass derivative of the level-zero precision is the identity. -/
public theorem shooting_refInvDerivT_zero (b N : ℕ) [NeZero b] [NeZero N]
    {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) :
    refInvDerivT b 0 N ν t = 1 := by
  ext x y
  let R := ν • (-laplacian N * (smoothing N)⁻¹)
  have he : (fun t' => (refCov b 0 N ν t')⁻¹ x y) =ᶠ[nhds t]
      fun t' => R x y + t' * (1 : Matrix (TorusSite N) (TorusSite N) ℝ) x y := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    rw [shooting_refPrecision_zero b N hν hu]
    rfl
  change deriv (fun t' => (refCov b 0 N ν t')⁻¹ x y) t = _
  rw [he.deriv_eq]
  simpa only [id_eq, one_mul] using
    (((hasDerivAt_id t).mul_const ((1 : Matrix (TorusSite N) (TorusSite N) ℝ) x y)).const_add
      (R x y)).deriv

/-- Every level-zero reference coordinate has the same centered Gaussian
marginal, with variance given by the diagonal entry at the origin. -/
public theorem shooting_refLaw_coordinate (b N m : ℕ) [NeZero b] [NeZero N]
    {ν t : ℝ} (hC : (refCov b m N ν t).PosDef) (x : TorusSite N) :
    (refLaw b m N ν t).map (fun φ => φ x) =
      gaussianReal 0 ((refCov b m N ν t) 0 0).toNNReal := by
  let C := refCov b m N ν t
  let e := Equiv.addRight x
  have hi : C⁻¹.submatrix e e = C⁻¹ := by
    ext a b'
    exact mix_refPrecision_isConvolution b m ν t x a b'
  have he : C.submatrix e e = C := by
    have hh := congrArg (fun A : Matrix (TorusSite N) (TorusSite N) ℝ => A⁻¹) hi
    rw [← Matrix.inv_submatrix_equiv,
      Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hC.submatrix e.injective).isUnit),
      Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hC.isUnit)] at hh
    exact hh
  have h0 : C x x = C 0 0 := by
    have hh := congrArg (fun A : Matrix (TorusSite N) (TorusSite N) ℝ => A 0 0) he
    change C (0 + x) (0 + x) = C 0 0 at hh
    simpa only [zero_add] using hh
  rw [refLaw, Measure.map_map (by fun_prop) (by fun_prop)]
  have hh := (measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (TorusSite N)))
    hC.posSemidef (i := x)).map_eq
  change (multivariateGaussian 0 C).map (fun y => y x) = _
  change (multivariateGaussian 0 C).map (fun y => y x) = gaussianReal 0 (C 0 0).toNNReal
  change _ = gaussianReal ((0 : EuclideanSpace ℝ (TorusSite N)) x) (C x x).toNNReal at hh
  simpa only [PiLp.zero_apply, h0] using hh

/-- The diagonal variance at level zero is bounded uniformly under the
infrared hypothesis of the stop. -/
public theorem shooting_refCov_zero_diag_bound :
    ∃ C > (0 : ℝ), ∀ (b N : ℕ) [NeZero b] [NeZero N],
      ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ t ∈ Set.Ioc (0 : ℝ) 1, 1 ≤ t * (N : ℝ) ^ 2 →
        ∀ x : TorusSite N, 0 ≤ refCov b 0 N ν t x x ∧ refCov b 0 N ν t x x ≤ C := by
  obtain ⟨C, hC, hbound⟩ :=
    refFineCovariance_decay randomWalkKernelGaussianBound randomWalkKernelTorus
  refine ⟨C, hC, ?_⟩
  intro b N _ _ ν hν t ht hm x
  let e := refSiteEquiv (show b ^ 0 * N = N by simp)
  have he (P Q : ℕ) [NeZero P] [NeZero Q] (h : P = Q) (y z : TorusSite P) :
      ((ν • (-laplacian P * (smoothing P)⁻¹) + t •
          (1 : Matrix (TorusSite P) (TorusSite P) ℝ))⁻¹) y z =
        ((ν • (-laplacian Q * (smoothing Q)⁻¹) + t •
          (1 : Matrix (TorusSite Q) (TorusSite Q) ℝ))⁻¹) (refSiteEquiv h y) (refSiteEquiv h z) := by
    subst Q
    rfl
  have hentry : (refEnergy b 0 N ν t)⁻¹ (e.symm x) (e.symm x) = refCov b 0 N ν t x x := by
    unfold refEnergy
    simp only [pow_zero, one_pow, div_one]
    rw [he _ _ (show b ^ 0 * N = N by simp), refCov_zero_eq]
    simp only [show refSiteEquiv (show b ^ 0 * N = N by simp) = e from rfl, Equiv.apply_symm_apply]
  have hb := hbound b 0 N ν hν t ht hm (e.symm x) (e.symm x)
  rw [hentry] at hb
  refine ⟨hb.1, hb.2.trans ?_⟩
  exact div_le_self hC.le (one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _)))

private theorem shooting_condMean_zero (b N : ℕ) [NeZero b] [NeZero N]
    {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) :
    let e := refSiteEquiv (show b ^ 0 * N = N by simp)
    condMean b 0 0 N ν t = (1 : Matrix (TorusSite N) (TorusSite N) ℝ).submatrix e id := by
  intro e
  have hC := ((referenceMatricesPosDef N).2 b 0 ν t hν ht).2
  rw [levels_condMean_energy b 0 N ν t]
  have hG : (refEnergy b 0 N ν t)⁻¹ = (refCov b 0 N ν t).submatrix e e := by
    rw [refCov_zero_eq, ← Matrix.inv_submatrix_equiv]
    congr 1
    have hg (P Q : ℕ) [NeZero P] [NeZero Q] (h : P = Q) :
        (ν • (-laplacian Q * (smoothing Q)⁻¹) +
          t • (1 : Matrix (TorusSite Q) (TorusSite Q) ℝ)).submatrix
            (refSiteEquiv h) (refSiteEquiv h) =
          ν • (-laplacian P * (smoothing P)⁻¹) + t • 1 := by
      subst Q
      rfl
    rw [show e = refSiteEquiv (show b ^ 0 * N = N by simp) from rfl, hg, refEnergy]
    simp only [one_pow, pow_zero, div_one]
  rw [hG]
  have hT : (blockAvg (b ^ 0) N)ᵀ = (1 : Matrix (TorusSite N) (TorusSite N) ℝ).submatrix e id := by
    change (blockAvg 1 N)ᵀ = _
    rw [blockAvg_one, Matrix.transpose_submatrix, Matrix.transpose_one]
    classical
    ext x y
    simp only [Matrix.submatrix_apply, Matrix.one_apply, id_eq]
    have heq : x = refSiteEquiv (Nat.one_mul N).symm y ↔ e x = y := by
      have hh (P Q : ℕ) (h : P = Q) : (refSiteEquiv h).symm = refSiteEquiv h.symm := by
        subst Q
        rfl
      rw [← hh]
      change x = e.symm y ↔ e x = y
      exact ⟨fun h => by rw [h, e.apply_symm_apply], fun h => (e.symm_apply_apply x).symm.trans (congrArg e.symm h)⟩
    change (if x = refSiteEquiv (Nat.one_mul N).symm y then 1 else 0 : ℝ) =
      if e x = y then 1 else 0
    exact if_congr heq rfl rfl
  change _ = (1 : Matrix (TorusSite N) (TorusSite N) ℝ).submatrix e (Equiv.refl _)
  rw [hT, show id = (Equiv.refl (TorusSite N) : TorusSite N → TorusSite N) from rfl,
    Matrix.submatrix_mul_equiv _ _ e e (Equiv.refl _), Matrix.mul_one,
    ← show ((refCov b 0 N ν t)⁻¹).submatrix (Equiv.refl _) (Equiv.refl _) =
      (refCov b 0 N ν t)⁻¹ from rfl,
    Matrix.submatrix_mul_equiv _ _ e (Equiv.refl _) (Equiv.refl _),
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hC.isUnit)]

/-- The level-zero quartic profile is supported on the full diagonal and
has coefficient one there. -/
public theorem shooting_quarticProfile_zero (b N : ℕ) [NeZero b] [NeZero N]
    {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) (xs : Fin 4 → TorusSite N) :
    quarticProfile b 0 N ν t xs = ∑ x : TorusSite N, ∏ i, (if x = xs i then 1 else 0 : ℝ) := by
  classical
  unfold quarticProfile
  rw [shooting_condMean_zero b N hν ht]
  let e := refSiteEquiv (show b ^ 0 * N = N by simp)
  apply Fintype.sum_equiv e
  intro x
  simp only [Matrix.submatrix_apply, id_eq, Matrix.one_apply]
  rfl

end Phi44.Proofs
