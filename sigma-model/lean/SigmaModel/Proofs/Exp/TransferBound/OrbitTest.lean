module

public import SigmaModel.Proofs.Exp.TransferBound.Directions
public import SigmaModel.Proofs.Exp.TransferBound.LocalLog
public import SigmaModel.Proofs.Exp.TransferBound.Frames
public import SigmaModel.Proofs.Lift.FlatScore.JetBounds

/-!
# Full local test jets from the mixed rotation hypotheses (L1507–L1514)

The finite set of read output sites gives a finite-dimensional space of skew fields.
For qualitative domination only, its linear-coordinate bounds may depend on this set.
-/

public section

namespace SigmaModel.DensityTransferBound

open ContinuousLinearMap ObsJets Filter Set
open scoped Matrix Matrix.Norms.Operator Topology
local notation "PointJet" => LiftFlatScore.JetAt

variable {ι : Type} [Fintype ι] {n : ℕ}

noncomputable section

/-- Uniform mixed-coordinate bounds on all rotation tests control the jets in the
finite-dimensional skew-field space. -/
theorem finite_field_jet (r : ℕ) (u : ℝ) (hu : 0 < u) :
    ∃ D : ℝ, 0 < D ∧ ∀ {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
      (f : (ι → Skew n) → W) (C : ℝ), 0 ≤ C →
      (∀ k (A : Fin k → ι → Skew n), ContDiffAt ℝ r (fieldPullback f A) 0) →
      (∀ j ≤ r, ∀ A : Fin j → ι → Skew n,
        (∀ i x v, ‖Matrix.toEuclideanLin (A i x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ u * ‖v‖) →
        ‖iteratedFDeriv ℝ j (fieldPullback f A) 0 (fun i => Pi.single i (1 : ℝ))‖ ≤ C) →
      PointJet r f 0 (D * C) := by
  classical
  let d := Module.finrank ℝ (ι → Skew n)
  let b : Module.Basis (Fin d) ℝ (ι → Skew n) := Module.finBasis ℝ (ι → Skew n)
  let K : ℝ := 1 + ∑ i, ∑ x, ‖matrixEnd n (b i x)‖
  have hK : 0 < K := by dsimp [K]; positivity
  let s := u / K
  have hs : 0 < s := div_pos hu hK
  let A : Fin d → ι → Skew n := fun i x => s • b i x
  have hA (i : Fin d) (x : ι) (v : Amb n) :
      ‖Matrix.toEuclideanLin (A i x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ u * ‖v‖ := by
    have hi : ‖matrixEnd n (b i x)‖ ≤ K := by
      have hx : ‖matrixEnd n (b i x)‖ ≤ ∑ y, ‖matrixEnd n (b i y)‖ :=
        Finset.single_le_sum (f := fun y => ‖matrixEnd n (b i y)‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_univ x)
      exact hx.trans ((Finset.single_le_sum (f := fun j => ∑ y, ‖matrixEnd n (b j y)‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i)).trans
          (le_add_of_nonneg_left zero_le_one))
    rw [← matrixEnd_apply]
    simp only [A, Submodule.coe_smul, map_smul, smul_apply, norm_smul,
      Real.norm_of_nonneg hs.le]
    calc
      _ ≤ s * (‖matrixEnd n (b i x)‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left ((matrixEnd n (b i x)).le_opNorm v) hs.le
      _ ≤ s * (K * ‖v‖) := by gcongr
      _ = _ := by dsimp [s]; field_simp
  let L : (Fin d → ℝ) ≃ₗ[ℝ] (ι → Skew n) :=
    b.equivFun.symm.trans (LinearEquiv.smulOfNeZero ℝ (ι → Skew n) s hs.ne')
  have hL (z : Fin d → ℝ) : L z = fun x => ∑ i, z i • A i x := by
    change s • b.equivFun.symm z = _
    rw [Module.Basis.equivFun_symm_apply]
    funext x
    rw [Finset.smul_sum]
    simp only [Finset.sum_apply, Pi.smul_apply, A, smul_comm s]
  let E := L.toContinuousLinearEquiv
  let B := (1 + d : ℝ) ^ r
  let D := B * (max 1 (ContinuousLinearMap.opNorm E.symm.toContinuousLinearMap)) ^ r
  refine ⟨D, by dsimp [D, B]; positivity, ?_⟩
  intro W _ _ f C hC hf hb
  have hj : PointJet r (fieldPullback f A) 0 (C * B) := by
    refine ⟨hf d A, fun j hj => ?_⟩
    refine (fieldPullback_norm f A hu.le hC hA ((hf d A).of_le (by exact_mod_cast hj))
      (hb j hj)).trans ?_
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) d]) hj) hC
  have hEq : fieldPullback f A = f ∘ E := by
    funext z
    change f _ = f (L z)
    rw [hL]
  have hp : PointJet r (fieldPullback f A) (0 + E.symm.toContinuousLinearMap 0) (C * B) := by
    simpa using hj
  have hp' := LiftFlatScore.JetAt.affine E.symm.toContinuousLinearMap 0 hp
  have he : (fun y : ι → Skew n => fieldPullback f A (0 + E.symm.toContinuousLinearMap y)) = f := by
    funext y
    rw [hEq]
    simp
  have hp'' : PointJet r f 0
      (C * B * max 1 (ContinuousLinearMap.opNorm E.symm.toContinuousLinearMap) ^ r) :=
    he ▸ hp'
  exact hp''.mono (by dsimp [D]; ring_nf; rfl)


/-- A local group-coordinate change transports a uniform jet bound to a whole parameter
neighborhood. No regularity of the test in its sampled argument is needed. -/
theorem recentered_test_jet {P H W Ω : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [ProperSpace P] [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (r : ℕ)
    (F : P → Ω → W) (test : P → Ω → H → W) (L : P × P → H) (C : ℝ)
    (_hC : 0 ≤ C) (hL : ContDiffAt ℝ r L (0, 0))
    (h0 : ∀ᶠ x in nhds (0 : P), L (x,x) = 0)
    (htest : ∀ᶠ x in nhds (0 : P), ∀ q, PointJet r (test x q) 0 C)
    (hEq : ∀ᶠ p in nhds ((0 : P), (0 : P)), ∀ q, F p.2 q = test p.1 q (L p)) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ x in nhds (0 : P), ∀ q, PointJet r (F · q) x K := by
  obtain ⟨δ, hδ, hδL⟩ := Metric.eventually_nhds_iff.mp (hL.eventually (by simp))
  let S := Metric.closedBall ((0 : P), (0 : P)) (δ / 2)
  have hS : IsCompact S := isCompact_closedBall _ _
  have hL' (p : P × P) (hp : p ∈ S) : ContDiffAt ℝ r L p :=
    hδL ((Metric.mem_closedBall.mp hp).trans_lt (by linarith))
  obtain ⟨B, hB, hb⟩ := LiftFlatScore.JetAt.compact hS hL'
  obtain ⟨ε, hε, he⟩ := Metric.eventually_nhds_iff.mp hEq
  let U := Metric.ball (0 : P) (min (δ / 2) ε)
  have hU : IsOpen U := Metric.isOpen_ball
  have hU₀ : 0 ∈ U := Metric.mem_ball_self (lt_min (by linarith) hε)
  let K := max 1 ((r.factorial : ℝ) * C * B ^ r)
  refine ⟨K, le_max_left _ _, ?_⟩
  filter_upwards [h0, htest, hU.mem_nhds hU₀] with x hx htest hxU q
  let L' : P →L[ℝ] P × P := (0 : P →L[ℝ] P).prod (ContinuousLinearMap.id ℝ P)
  have hL' : ‖L'‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one
    intro v
    change max ‖(0 : P)‖ ‖v‖ ≤ 1 * ‖v‖
    simp
  have hxS : (x,x) ∈ S := by
    have h := (Metric.mem_ball.mp hxU).le.trans (min_le_left _ _)
    change dist (x,x) ((0 : P), (0 : P)) ≤ δ / 2
    rw [dist_eq_norm]
    change max ‖x - 0‖ ‖x - 0‖ ≤ δ / 2
    simpa only [dist_zero_right, sub_zero, max_self] using h
  have hpoint := hb (x,x) hxS
  have hfun : PointJet r (fun y => L (x,y)) x B := by
    have heq : (x, (0 : P)) + L' x = (x,x) := by simp [L']
    have hs : PointJet r L ((x, (0 : P)) + L' x) B := heq ▸ hpoint
    have h := LiftFlatScore.JetAt.affine L' (x, (0 : P)) hs
    rw [max_eq_left hL', one_pow, mul_one] at h
    simpa [L'] using h
  have ht : PointJet r (test x q) (L (x,x)) C := hx.symm ▸ htest q
  have H := (hfun.comp ht).mono (by rw [max_eq_right hB])
  have hEq' : (F · q) =ᶠ[nhds x] fun y => test x q (L (x,y)) := by
    filter_upwards [hU.mem_nhds hxU] with y hy
    apply he (y := (x,y)) ?_ q
    have hx' := (Metric.mem_ball.mp hxU).trans_le (min_le_right _ _)
    have hy' := (Metric.mem_ball.mp hy).trans_le (min_le_right _ _)
    change dist (x,y) ((0 : P),(0 : P)) < ε
    rw [dist_eq_norm]
    change max ‖x - 0‖ ‖y - 0‖ < ε
    simpa only [dist_zero_right, sub_zero, max_lt_iff] using And.intro hx' hy'
  exact (H.congr (show (F · q) =ᶠ[nhds x] test x q ∘ (fun y => L (x,y)) from hEq')).mono
    (le_max_right _ _)

end


/-- Relative rotations in a finite set of output labels have one smooth local logarithm. -/
theorem exists_relativeLog {j : ℕ} (A : Fin j → ι → Skew n) :
    ∃ L : ((Fin j → ℝ) × (Fin j → ℝ)) → (ι → Skew n),
      ContDiffAt ℝ (⊤ : WithTop ℕ∞) L (0,0) ∧
      (∀ x, L (x,x) = 0) ∧
      ∀ᶠ p in nhds ((0 : Fin j → ℝ), (0 : Fin j → ℝ)),
        ∀ i, NormedSpace.exp (matrixEnd n (L p i)) *
          NormedSpace.exp (frameGenerator A i p.1) =
            NormedSpace.exp (frameGenerator A i p.2) := by
  classical
  let P := Fin j → ℝ
  obtain ⟨log, h0, hlog, hlogexp⟩ := exists_logSkew n
  let M (p : P × P) (i : ι) := NormedSpace.exp (frameGenerator A i p.2) *
    NormedSpace.exp (-(frameGenerator A i p.1))
  have hM (i : ι) : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun p => M p i) := by
    have hExp : ContDiff ℝ (⊤ : WithTop ℕ∞) (NormedSpace.exp : SpinEnd n → SpinEnd n) :=
      contDiff_iff_contDiffAt.mpr fun a => (NormedSpace.exp_analytic (𝕂 := ℝ) a).contDiffAt
    exact (hExp.comp ((frameGenerator A i).contDiff.comp contDiff_snd)).mul
      (hExp.comp (((frameGenerator A i).contDiff.comp contDiff_fst).neg))
  have hM₀ (i : ι) : M (0,0) i = 1 := by
    simp [M, map_zero, NormedSpace.exp_zero]
  have hinv (a : SpinEnd n) : NormedSpace.exp (-a) * NormedSpace.exp a = 1 := by
    let : NormedAlgebra ℚ (SpinEnd n) := NormedAlgebra.restrictScalars ℚ ℝ _
    rw [← NormedSpace.exp_add_of_commute (Commute.refl a).neg_left,
      neg_add_cancel, NormedSpace.exp_zero]
  have hMdiag (x : P) (i : ι) : M (x,x) i = 1 := by
    dsimp [M]
    simpa only [neg_neg] using hinv (-(frameGenerator A i x))
  have horth (p : P × P) (i : ι) : star (M p i) * M p i = 1 := by
    let R := (frameRotation A p.1 i).symm.trans (frameRotation A p.2 i)
    have he : M p i = (R : Amb n →L[ℝ] Amb n) := by
      ext1 v
      change NormedSpace.exp (frameGenerator A i p.2)
        (NormedSpace.exp (-(frameGenerator A i p.1)) v) =
        frameRotation A p.2 i ((frameRotation A p.1 i).symm v)
      rw [frameRotation_apply, ← frameGenerator_apply, ← inverseFrame_eq_exp]
      rfl
    rw [he, ContinuousLinearMap.star_eq_adjoint, LinearIsometryEquiv.adjoint_eq_symm]
    ext1 v
    exact R.symm_apply_apply v
  let L (p : P × P) (i : ι) := log (M p i)
  refine ⟨L, ?_, fun x => ?_, ?_⟩
  · rw [contDiffAt_pi]
    intro i
    exact (hM₀ i ▸ hlog).comp (0,0) (hM i).contDiffAt
  · funext i
    change log (M (x,x) i) = 0
    rw [hMdiag, h0]
  · have h (i : ι) : ∀ᶠ p in nhds ((0 : P), (0 : P)),
        NormedSpace.exp (matrixEnd n (L p i)) = M p i := by
      have hcont : Tendsto (fun p => M p i) (nhds ((0 : P), (0 : P)))
          (nhds (1 : SpinEnd n)) := hM₀ i ▸ (hM i).continuous.continuousAt
      exact (hcont.eventually hlogexp).mono fun p hp => hp (horth p i)
    filter_upwards [Filter.eventually_all.mpr h] with p hp i
    rw [hp i]
    dsimp only [M]
    rw [mul_assoc, hinv, mul_one]

end SigmaModel.DensityTransferBound

