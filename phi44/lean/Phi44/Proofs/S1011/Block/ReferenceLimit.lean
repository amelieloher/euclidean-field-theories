module

public import Phi44.Statements.S7.GaussianReference
public import Phi44.Proofs.S1011.Block.LatticeLimit
public import Mathlib.Data.ZMod.ValMinAbs
import Phi44.Proofs.S7.Ref.TorusDistance
import Phi44.Proofs.Foundations.S7.RefMat.ReferenceInvertible

/-! # The level-zero reference covariance limit

Multiply the reference energy by the smoothing matrix. The resulting
local equation and the bound `e.refcov` identify the limit in line 3787.
-/

noncomputable section

open Set Filter Matrix
open scoped Matrix Topology

namespace Phi44.Proofs.BlockCells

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

/-- The covariance at level zero is the inverse of the fine reference energy. -/
public theorem block_refCov_zero_eq (b K : ℕ) [NeZero b] [NeZero K] (ν u : ℝ) :
    refCov b 0 K ν u =
      (ν • (-laplacian K * (smoothing K)⁻¹) +
        u • (1 : Matrix (TorusSite K) (TorusSite K) ℝ))⁻¹ := by
  unfold refCov refEnergy
  simp only [pow_zero, one_pow, div_one, tau, Finset.range_zero, Finset.sum_empty, zero_smul, add_zero]
  exact compress_one (b ^ 0) K (pow_zero b) ν u

/-- Reduction of a lattice site modulo the torus side. -/
@[expose] public def blockReduce (N : ℕ) (x : Site) : TorusSite N := fun i => x i

/-- Centered representatives in the torus. -/
@[expose] public def blockLift {N : ℕ} (x : TorusSite N) : Site := fun i => ZMod.valMinAbs (x i : ZMod N)

/-- Reducing the representative gives the original site. -/
public theorem blockReduce_lift {N : ℕ} (x : TorusSite N) : blockReduce N (blockLift x) = x :=
  funext fun i => ZMod.coe_valMinAbs (x i)

private theorem reduce_zero (N : ℕ) : blockReduce N 0 = 0 := by
  ext i
  exact Int.cast_zero

private theorem reduce_unit (N : ℕ) (k : Fin 4) : blockReduce N (unitVec k) = unitSite k := by
  classical
  ext i
  simp only [blockReduce, unitVec, unitSite, Pi.single_apply, Int.cast_ite, Int.cast_one, Int.cast_zero]

private theorem reduce_add (N : ℕ) (x y : Site) : blockReduce N (x + y) = blockReduce N x + blockReduce N y :=
  funext fun i => show ((x i + y i : ℤ) : ZMod N) = (x i : ZMod N) + (y i : ZMod N) from Int.cast_add _ _

private theorem reduce_sub (N : ℕ) (x y : Site) : blockReduce N (x - y) = blockReduce N x - blockReduce N y :=
  funext fun i => show ((x i - y i : ℤ) : ZMod N) = (x i : ZMod N) - (y i : ZMod N) from Int.cast_sub _ _

/-- Every fixed lattice point eventually agrees with its centered representative. -/
public theorem blockLift_reduce_eventually {N : ℕ → ℕ} [∀ n, NeZero (N n)]
    (hN : Tendsto N atTop atTop) (x : Site) :
    ∀ᶠ n in atTop, blockLift (blockReduce (N n) x) = x := by
  let R := ∑ i : Fin 4, (x i).natAbs
  filter_upwards [hN.eventually (eventually_ge_atTop (2 * R + 1))] with n hn
  ext i
  change ((x i : ZMod (N n))).valMinAbs = x i
  apply (ZMod.valMinAbs_spec _ _).mpr
  refine ⟨rfl, ?_⟩
  have hi : (x i).natAbs ≤ R :=
    Finset.single_le_sum (f := fun i => (x i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  have he : |x i| ≤ (R : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast hi
  have hn' : 2 * (R : ℤ) + 1 ≤ (N n : ℤ) := by exact_mod_cast hn
  exact ⟨by linarith only [(abs_le.mp he).1, hn'], by linarith only [(abs_le.mp he).2, hn']⟩

/-- The torus distance is the Euclidean norm of the centered displacement. -/
public theorem blockDist_lift {N : ℕ} [NeZero N] (x y : TorusSite N) :
    torusDist x y = siteNorm (blockLift (x - y)) := by
  unfold torusDist siteNorm
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [cdist_eq_valMinAbs]
  change ((Int.natAbs ((x i - y i : ZMod N).valMinAbs) : ℕ) : ℝ) ^ 2 =
    (((x i - y i : ZMod N).valMinAbs : ℤ) : ℝ) ^ 2
  rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs, sq_abs]

private theorem latticeLaplacian_reduce {N : ℕ} [NeZero N] (z : TorusSite N)
    (u : TorusField N) (x : Site) :
    latticeLaplacian (fun y => u (blockReduce N y + z)) x =
      (laplacian N *ᵥ u) (blockReduce N x + z) := by
  simp only [latticeLaplacian, laplacian_mulVec_apply, reduce_add, reduce_sub, reduce_unit]
  apply Finset.sum_congr rfl
  intro i _
  congr 2 <;> congr 1 <;> abel

private theorem refCov_local_equation {b N : ℕ} [NeZero b] [NeZero N]
    (ν t : ℝ) (h : (refCov b 0 N ν t).PosDef) :
    (((ν - t / 64) • (-laplacian N) + t • (1 : Matrix (TorusSite N) _ ℝ)) * refCov b 0 N ν t) =
      smoothing N := by
  let A := laplacian N
  let B := smoothing N
  let E := ν • (-A * B⁻¹) + t • (1 : Matrix (TorusSite N) _ ℝ)
  rw [block_refCov_zero_eq] at h ⊢
  change _ * E⁻¹ = B
  have hB := ((referenceMatricesPosDef N).1).isUnit
  have hE : IsUnit E := Matrix.isUnit_nonsing_inv_iff.mp h.isUnit
  have hcomm : Commute B (-A) := by
    change Commute (1 + (64 : ℝ)⁻¹ • A) (-A)
    apply (Commute.one_left _).add_left
    show ((64 : ℝ)⁻¹ • A) * -A = -A * ((64 : ℝ)⁻¹ • A)
    rw [Matrix.mul_smul, Matrix.smul_mul, neg_mul, mul_neg]
  have hBE : B * E = (ν - t / 64) • (-A) + t • (1 : Matrix (TorusSite N) _ ℝ) := by
    simp only [E, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one]
    rw [← Matrix.mul_assoc, hcomm.eq, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hB), Matrix.mul_one]
    change ν • -A + t • (1 + (64 : ℝ)⁻¹ • A) = _
    rw [smul_add, smul_smul, sub_smul, smul_neg, smul_neg, sub_neg_eq_add, div_eq_mul_inv]
    abel

  rw [← hBE, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hE),
    Matrix.mul_one]

private theorem refCov_column_equation {b N : ℕ} [NeZero b] [NeZero N]
    (ν t : ℝ) (h : (refCov b 0 N ν t).PosDef) (z : TorusSite N) (x : Site) :
    let F (x : Site) := refCov b 0 N ν t (blockReduce N x + z) z
    let d (x : Site) := if blockReduce N x = 0 then (1 : ℝ) else 0
    (ν - t / 64) * (-latticeLaplacian F x) + t * F x =
      d x + (64 : ℝ)⁻¹ * latticeLaplacian d x := by
  intro F d
  let P : TorusField N := Pi.single z 1
  have hh := congrArg (fun A : Matrix (TorusSite N) _ ℝ => (A *ᵥ P) (blockReduce N x + z))
    (refCov_local_equation ν t h)
  simp only [← mulVec_mulVec, add_mulVec, smul_mulVec, one_mulVec, neg_mulVec, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Pi.neg_apply] at hh
  have hf (y : TorusSite N) : (refCov b 0 N ν t *ᵥ P) y = refCov b 0 N ν t y z := by
    rw [Matrix.mulVec_single_one]
    rfl
  have hp (y : Site) : P (blockReduce N y + z) = d y := by
    simp only [P, d, Pi.single_apply, add_eq_right]
  have hb : (smoothing N *ᵥ P) (blockReduce N x + z) =
      d x + (64 : ℝ)⁻¹ * latticeLaplacian d x := by
    rw [smoothing, add_mulVec, smul_mulVec, one_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      ← latticeLaplacian_reduce, hp]
    congr 1
    exact congrArg (fun f => (64 : ℝ)⁻¹ * latticeLaplacian f x) (funext hp)
  rw [hb, ← latticeLaplacian_reduce] at hh
  simpa only [hf] using hh

private theorem torus_dist_nonneg {N : ℕ} (x z : TorusSite N) : 0 ≤ torusDist x z :=
  Real.sqrt_nonneg _

/-- At fixed lattice sites the fine covariance converges as in line 3787. -/
public theorem blockReferenceFine_tendsto (hRef : GaussianReference.Stmt) {b : ℕ} [NeZero b]
    (hb : 3 ≤ b) (ho : Odd b) {N : ℕ → ℕ} [∀ n, NeZero (N n)] (hN : Tendsto N atTop atTop)
    {ν t : ℕ → ℝ} {a : ℝ} (ha : 0 < a) (hν : Tendsto ν atTop (𝓝 a))
    (ht : Tendsto t atTop (𝓝 0))
    (hdom : ∀ᶠ n in atTop, Even (N n) ∧ ν n ∈ Icc (1 / 2 : ℝ) 2 ∧
      t n ∈ Ioc (0 : ℝ) 1 ∧ 1 ≤ t n * (N n : ℝ) ^ 2)
    (x z : Site) :
    Tendsto (fun n => refCov b 0 (N n) (ν n) (t n) (blockReduce (N n) x) (blockReduce (N n) z))
      atTop (𝓝 (a⁻¹ * smoothedGreen (x - z))) := by
  obtain ⟨c, _, C, hC, hRef⟩ := hRef
  let F (n : ℕ) (y : Site) :=
    refCov b 0 (N n) (ν n) (t n) (blockReduce (N n) y + blockReduce (N n) z) (blockReduce (N n) z)
  have href : ∀ᶠ n in atTop, (refCov b 0 (N n) (ν n) (t n)).PosDef ∧
      ∀ p q, |refCov b 0 (N n) (ν n) (t n) p q| ≤ C / (1 + torusDist p q) ^ 2 := by
    filter_upwards [hdom] with n ⟨he, hn, hm, hsq⟩
    have H := (hRef b hb ho).1 (N n) he 0 (ν n) hn (t n) hm
    exact ⟨H.1, H.2.2.2.2.2.2.2.1 hsq⟩
  have hglobal : ∀ᶠ n in atTop, ∀ y, |F n y| ≤ C := href.mono fun n H y =>
    (H.2 _ _).trans (div_le_self hC.le (by
      nlinarith only [torus_dist_nonneg (blockReduce (N n) y + blockReduce (N n) z)
        (blockReduce (N n) z), sq_nonneg (torusDist (blockReduce (N n) y + blockReduce (N n) z)
          (blockReduce (N n) z))]))
  have hdecay (y : Site) : ∀ᶠ n in atTop, |F n y| ≤ C / (1 + siteNorm y) ^ 2 := by
    filter_upwards [href, blockLift_reduce_eventually hN y] with n H hl
    have H' := H.2 (blockReduce (N n) y + blockReduce (N n) z) (blockReduce (N n) z)
    rwa [blockDist_lift, add_sub_cancel_right, hl] at H'
  have htF (y : Site) : Tendsto (fun n => t n * F n y) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [norm_mul, Real.norm_eq_abs]
    have hk := ht.abs.mul_const C
    rw [abs_zero, zero_mul] at hk
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hk
      (Eventually.of_forall fun _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)) ?_
    exact hglobal.mono fun n hn => mul_le_mul_of_nonneg_left (hn y) (abs_nonneg _)
  have hδ (n : ℕ) (y : Site) (hy : blockLift (blockReduce (N n) y) = y) :
      (if blockReduce (N n) y = 0 then (1 : ℝ) else 0) = blockPointMass y := by
    have he : blockReduce (N n) y = 0 ↔ y = 0 := by
      constructor
      · intro hh
        rw [hh] at hy
        exact hy.symm.trans (funext fun i => ZMod.valMinAbs_zero _)
      · rintro rfl
        exact reduce_zero _
    simp only [blockPointMass, he]
  have hEq (y : Site) : ∀ᶠ n in atTop,
      (ν n - t n / 64) * (-latticeLaplacian (F n) y) =
        blockPointMass y + (64 : ℝ)⁻¹ * latticeLaplacian blockPointMass y - t n * F n y := by
    have hfplus : ∀ᶠ n in atTop, ∀ i : Fin 4,
        blockLift (blockReduce (N n) (y + unitVec i)) = y + unitVec i :=
      eventually_all.mpr fun i => blockLift_reduce_eventually hN (y + unitVec i)
    have hfminus : ∀ᶠ n in atTop, ∀ i : Fin 4,
        blockLift (blockReduce (N n) (y - unitVec i)) = y - unitVec i :=
      eventually_all.mpr fun i => blockLift_reduce_eventually hN (y - unitVec i)
    filter_upwards [href, blockLift_reduce_eventually hN y, hfplus, hfminus] with n H hy hp hm
    have h := refCov_column_equation (ν n) (t n) H.1 (blockReduce (N n) z) y
    change (ν n - t n / 64) * (-latticeLaplacian (F n) y) + t n * F n y = _ at h
    rw [eq_sub_of_add_eq h]
    dsimp only
    rw [hδ n y hy]
    simp only [latticeLaplacian]
    congr 3
    apply Finset.sum_congr rfl
    intro i _
    rw [hδ n y hy, hδ n _ (hp i), hδ n _ (hm i)]
  have hν' := hν.sub (ht.div_const 64)
  simp only [zero_div, sub_zero] at hν'
  have hlim := blockColumn_tendsto_of_equation ha hν' hC hglobal hdecay (fun y => by
    have hh := (tendsto_const_nhds (x := blockPointMass y + (64 : ℝ)⁻¹ *
      latticeLaplacian blockPointMass y)).sub (htF y)
    rw [sub_zero] at hh
    apply hh.congr'
    exact (hEq y).mono fun _ hy => hy.symm)
  refine ((continuous_apply (x - z)).continuousAt.tendsto.comp hlim).congr fun n => ?_
  simp only [Function.comp_apply, F, reduce_sub, sub_add_cancel]

end Phi44.Proofs.BlockCells
