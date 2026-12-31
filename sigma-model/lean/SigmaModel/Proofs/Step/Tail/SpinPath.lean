module

public import SigmaModel.Statements.Step.Contract
public import SigmaModel.Proofs.Spin.Smoothing.Charts
public import SigmaModel.Proofs.Exp.LogTuples.Jets
public import SigmaModel.Proofs.Tools.JetLe.Basic
public import SigmaModel.Proofs.Lift.FlatScore.JetBounds

/-! Crude composition estimates for the jets of a local spin term on its tested graph
(L1818, L1820–L1823). -/

public section

namespace SigmaModel.StepTail

open LiftFlatScore
open scoped Matrix

/-- Local spin jet estimates along an arbitrary smooth spin path, using the common
ambient norm of the derivatives of the spins on the graph. -/
private theorem real_spin_path (r : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {𝕜 G D : Type} [RCLike 𝕜] [AddCommGroup G]
      [NormedAddCommGroup D] [NormedSpace ℝ D] {n : ℕ}
      (T : Periods G) (u : ℝ) (x : G) (Q : Finset G) (E : Finset (EdgeOf G))
      (f : Config G n → 𝕜) (N R : ℝ) (q : D → Config G n) (a : D)
      (L : 𝕜 →L[ℝ] ℝ), 0 < u → u ≤ 1 → 1 ≤ R → ‖L‖ ≤ 1 →
      T.IsTermAt r u x Q E f N → (∀ e ∈ E, ‖T.diff (q a) e‖ < 4 * u) →
      (∀ y ∈ T.sites E, LiftFlatScore.JetAt r (fun z => (q z y : Amb n)) a R) →
      LiftFlatScore.JetAt r (fun z => L (f (q z))) a (C * N * u⁻¹ ^ r * R ^ r) := by
  obtain ⟨C, hC, hpatch⟩ := SpinSmoothing.scaled_patch_jet r
  refine ⟨r.factorial * C, by positivity, ?_⟩
  intro 𝕜 G D _ _ _ _ n T u x Q E f N R q a L hu hu₁ hR hL hf ht hq
  classical
  have hN : 0 ≤ N := (norm_nonneg _).trans (Tools.jetLe_value hf.bound.2 hu (q a) ht)
  let I := ↥(T.sites E)
  let qI (z : D) : Config I n := fun y => q z y
  let ext (p : Config I n) : Config G n := fun y =>
    if h : y ∈ T.sites E then p ⟨y, h⟩ else q a y
  let F (p : Config I n) : ℝ := L (f (ext p))
  let extendA {m : ℕ} (A : Fin m → I → Skew n) : Fin m → G → Skew n :=
    fun i y => if h : y ∈ T.sites E then A i ⟨y, h⟩ else 0
  have he (m : ℕ) (A : Fin m → I → Skew n) (z : Fin m → ℝ) :
      ext (rotateSpins A z (qI a)) = rotateSpins (extendA A) z (q a) := by
    funext y
    by_cases hy : y ∈ T.sites E
    · simp [ext, extendA, qI, rotateSpins, hy]
    · simp [ext, extendA, qI, rotateSpins, hy, skewRot]
  have hs (m : ℕ) (A : Fin m → I → Skew n) :
      ContDiffAt ℝ r (fun z => F (rotateSpins A z (qI a))) 0 := by
    simp only [F, he]
    exact L.contDiff.contDiffAt.comp _ (hf.bound.1 _ ht m (extendA A))
  have hd (m : ℕ) (hm : m ≤ r) (A : Fin m → I → Skew n)
      (hA : ∀ j y v, ‖Matrix.toEuclideanLin (A j y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
        u * ‖v‖) :
      |iteratedFDeriv ℝ m (fun z => F (rotateSpins A z (qI a))) 0
        (fun j => Pi.single j 1)| ≤ N := by
    have hB (i y v) : ‖Matrix.toEuclideanLin (extendA A i y :
        Matrix (Fin n) (Fin n) ℝ) v‖ ≤ u * (1 + (T.graphDist y x : ℝ)) ^ 8 * ‖v‖ := by
      by_cases hy : y ∈ T.sites E
      · simp only [extendA, hy, dite_true]
        calc
          _ ≤ u * ‖v‖ := hA i ⟨y, hy⟩ v
          _ ≤ _ := by
            have hpow : 1 ≤ (1 + (T.graphDist y x : ℝ)) ^ 8 :=
              one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _))
            nlinarith only [mul_le_mul_of_nonneg_right hpow
              (show 0 ≤ u * ‖v‖ by positivity)]
      · simp [extendA, hy]
        positivity
    let g := fun z => f (rotateSpins (extendA A) z (q a))
    change |iteratedFDeriv ℝ m (fun z => L (f (ext (rotateSpins A z (qI a))))) 0 _| ≤ N
    simp only [he]
    change |iteratedFDeriv ℝ m (L ∘ g) 0 _| ≤ N
    rw [L.iteratedFDeriv_comp_left (hf.bound.1 _ ht m (extendA A)) (by exact_mod_cast hm)]
    change |L (iteratedFDeriv ℝ m g 0 (fun j => Pi.single j 1))| ≤ N
    rw [← Real.norm_eq_abs]
    refine (L.le_opNorm _).trans ?_
    exact (mul_le_mul_of_nonneg_left
      (ExpLogTuples.mixed_le hf.bound.2 hu _ ht m hm _ hB) (norm_nonneg _)).trans
      (mul_le_of_le_one_left hN hL)
  obtain ⟨g, hg, hgc, hgj⟩ := hpatch u N (qI a) F hu hu₁ hs hd
  let w (z : D) : I → Amb n := fun y => q z y
  have hw : LiftFlatScore.JetAt r w a R := by
    have hs' : ContDiffAt ℝ r w a :=
      contDiffAt_pi.mpr (fun y => (hq y y.property).smooth)
    refine ⟨hs', fun j hj => ?_⟩
    exact ObsJets.norm_iterated_pi_le (by linarith : 0 ≤ R)
      (hs'.of_le (by exact_mod_cast hj)) (fun y => (hq y y.property).norm_le j hj)
  have hg' : LiftFlatScore.JetAt r g (w a) (C * N * u⁻¹ ^ r) := by
    refine ⟨hgc, fun j hj => (hgj j hj).trans ?_⟩
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ ((one_le_inv₀ hu).mpr hu₁) hj) (by positivity)
  have heq : g ∘ w = fun z => L (f (q z)) := by
    funext z
    change g (Bg.ambientConfig (qI z)) = _
    rw [hg]
    apply congrArg L
    exact hf.isLocal (fun y hy => by
      change y ∈ T.sites E at hy
      simp [ext, qI, hy])
  rw [← heq]
  exact (hw.comp hg').mono (by rw [max_eq_right hR]; ring_nf; rfl)

/-- A test-bounded local term has uniformly bounded jets along sample paths.
The loss uses a fixed inverse power of the old threshold. -/
theorem spin_path_jet : ∃ C : ℝ, 0 < C ∧
    ∀ {𝕜 G D : Type} [RCLike 𝕜] [AddCommGroup G]
      [NormedAddCommGroup D] [NormedSpace ℝ D] {n r : ℕ}
      (T : Periods G) (u : ℝ) (x : G) (Q : Finset G) (E : Finset (EdgeOf G))
      (f : Config G n → 𝕜) (N R : ℝ) (q : D → Config G n) (a : D),
      0 < u → u ≤ 1 → 1 ≤ R → r ≤ 8 →
      T.IsTermAt r u x Q E f N → (∀ e ∈ E, ‖T.diff (q a) e‖ < 4 * u) →
      (∀ y ∈ T.sites E, LiftFlatScore.JetAt r (fun z => (q z y : Amb n)) a R) →
      LiftFlatScore.JetAt r (fun z => f (q z)) a (C * N * u⁻¹ ^ 8 * R ^ 8) := by
  classical
  choose C hC h using real_spin_path
  let C₀ := 1 + ∑ j ∈ Finset.range 9, C j
  have hC₀ : 0 < C₀ := by
    dsimp [C₀]
    linarith [Finset.sum_nonneg (s := Finset.range 9) fun j _ => (hC j).le]
  refine ⟨2 * C₀, by positivity, ?_⟩
  intro 𝕜 G D _ _ _ _ n r T u x Q E f N R q a hu hu₁ hR hr hf ht hq
  have hN := (norm_nonneg _).trans (Tools.jetLe_value hf.bound.2 hu (q a) ht)
  have hRe : ‖(RCLike.reCLM : 𝕜 →L[ℝ] ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
      simpa only [RCLike.reCLM_apply, Real.norm_eq_abs, one_mul] using RCLike.abs_re_le_norm z
  have hIm : ‖(RCLike.imCLM : 𝕜 →L[ℝ] ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
      simpa only [RCLike.imCLM_apply, Real.norm_eq_abs, one_mul] using RCLike.abs_im_le_norm z
  have hre := h r T u x Q E f N R q a RCLike.reCLM hu hu₁ hR hRe hf ht hq
  have him := h r T u x Q E f N R q a RCLike.imCLM hu hu₁ hR hIm hf ht hq
  let Lre : ℝ →L[ℝ] 𝕜 := RCLike.ofRealCLM
  let Lim : ℝ →L[ℝ] 𝕜 := (ContinuousLinearMap.id ℝ ℝ).smulRight RCLike.I
  have hLre : ‖Lre‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by simp [Lre]
  have hLim : ‖Lim‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    have hI : ‖(RCLike.I : 𝕜)‖ ≤ 1 := by rw [RCLike.norm_I]; split <;> norm_num
    simpa [Lim, norm_smul] using mul_le_mul_of_nonneg_left hI (norm_nonneg z)
  have hsum := (hre.map Lre).add (him.map Lim)
  have he : (fun z => f (q z)) = fun z =>
      (Lre ∘ (fun y => RCLike.reCLM (f (q y)))) z +
        (Lim ∘ (fun y => RCLike.imCLM (f (q y)))) z := by
    funext z
    simp only [Function.comp_apply, Lre, Lim, RCLike.ofRealCLM_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
      RCLike.reCLM_apply, RCLike.imCLM_apply, RCLike.real_smul_eq_coe_mul]
    exact (RCLike.re_add_im (f (q z))).symm
  rw [he]
  have hCr : C r ≤ C₀ := by
    refine (Finset.single_le_sum (fun j _ => (hC j).le)
      (Finset.mem_range.mpr (by omega : r < 9))).trans ?_
    dsimp [C₀]
    linarith
  have hB₀ := hre.nonneg
  have huinv : 1 ≤ u⁻¹ := (one_le_inv₀ hu).mpr hu₁
  refine hsum.mono ?_
  change ‖Lre‖ * (C r * N * u⁻¹ ^ r * R ^ r) +
    ‖Lim‖ * (C r * N * u⁻¹ ^ r * R ^ r) ≤ _
  calc
    _ ≤ 1 * (C₀ * N * u⁻¹ ^ 8 * R ^ 8) +
        1 * (C₀ * N * u⁻¹ ^ 8 * R ^ 8) := by gcongr
    _ = _ := by ring

end SigmaModel.StepTail
