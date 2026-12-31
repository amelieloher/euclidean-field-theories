module

public import SigmaModel.Proofs.Pin.TensorResidual.FrameData
public import SigmaModel.Proofs.Lift.JointDivergence.Data

/-! Uniform inverse data in the parent frame, L4458–L4461. Orthogonal
transport costs only a fixed dimension factor on the sup-norm jets. -/

public section

open scoped Matrix
open ContinuousLinearMap Matrix
namespace SigmaModel.PinTensorResidual

open Bg LiftFlatScore LiftUncutSmoothProof LiftJointDivergenceProof LiftInverseSource
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

private theorem gradient_of_frame (R : Matrix I I ℝ) (hR : R * Rᵀ = 1)
    (W : (I → ℝ) → ℝ) (hW : Differentiable ℝ W) (z : I → ℝ) (i : I) :
    coordDeriv i W z = ∑ j, R i j * coordDeriv j (fun y => W (R *ᵥ y)) (Rᵀ *ᵥ z) := by
  let L := Rᵀ.mulVecLin.toContinuousLinearMap
  let f := fun y => W (R *ᵥ y)
  have hf : Differentiable ℝ f := hW.comp R.mulVecLin.toContinuousLinearMap.differentiable
  have he : f ∘ L = W := by
    funext y
    change W (R *ᵥ (Rᵀ *ᵥ y)) = W y
    rw [mulVec_mulVec, hR, one_mulVec]
  have hd := (hf (L z)).hasFDerivAt.comp z L.hasFDerivAt
  rw [he] at hd
  have hv : L (Pi.single i 1) = ∑ j, R i j • (Pi.single j 1 : I → ℝ) := by
    ext j
    simp [L, mulVecLin, Pi.single_apply, mul_ite]
  change fderiv ℝ W z (Pi.single i 1) = _
  rw [hd.fderiv, ContinuousLinearMap.comp_apply, hv, map_sum]
  simp only [map_smul, smul_eq_mul, coordDeriv]
  rfl

/-- The score's jets in the parent frame are bounded by the common-frame jets
with only the frame norm and the finite coefficient count as additional factors. -/
theorem parent_score_jets (R : Matrix I I ℝ) (hR : R * Rᵀ = 1)
    (N K : ℝ) (hN : 1 ≤ N) (hK : 0 ≤ K)
    (hr : ∀ z, ‖R *ᵥ z‖ ≤ N * ‖z‖) (hrt : ∀ z, ‖Rᵀ *ᵥ z‖ ≤ N * ‖z‖)
    (W : (I → ℝ) → ℝ) (hW : Differentiable ℝ W)
    (h : ∀ j, LiftJetLe 4 Set.univ K (coordDeriv j fun y => W (R *ᵥ y))) :
    ∀ i, LiftJetLe 4 Set.univ ((Fintype.card I : ℝ)*N^5*K) (coordDeriv i W) := by
  intro i
  apply Tools.jetAt_to_liftJetLe
  intro z _
  let L := Rᵀ.mulVecLin.toContinuousLinearMap
  have hL : ‖L‖ ≤ N := ContinuousLinearMap.opNorm_le_bound _ (by linarith) hrt
  have hentry (j : I) : |R i j| ≤ N := by
    have hh : ‖(Pi.single j 1 : I → ℝ)‖ ≤ 1 :=
      (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k => by
        by_cases hk : k = j <;> simp [hk]
    calc
      _ = ‖(R *ᵥ (Pi.single j 1 : I → ℝ)) i‖ := by simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      _ ≤ ‖R *ᵥ (Pi.single j 1 : I → ℝ)‖ := norm_le_pi_norm _ _
      _ ≤ N * ‖(Pi.single j 1 : I → ℝ)‖ := hr _
      _ ≤ _ := mul_le_of_le_one_right (by linarith) hh
  let f j := coordDeriv j (fun y => W (R *ᵥ y))
  have hj (j : I) : LiftFlatScore.JetAt 4 (fun z => R i j * f j (L z)) z
      (N^5*K) := by
    have h₀ : LiftFlatScore.JetAt 4 (f j) (L z) K :=
      ⟨(h j).1.contDiffAt (by simp), fun r hr => (h j).2 r hr _ (by simp)⟩
    have hh := LiftFlatScore.JetAt.affine L 0 (by simpa using h₀ :
      LiftFlatScore.JetAt 4 (f j) (0+L z) K)
    have hh' := hh.smul (R i j)
    refine (hh'.congr (Filter.Eventually.of_forall fun y => by simp [smul_eq_mul])).mono ?_
    rw [Real.norm_eq_abs]
    calc
      _ ≤ N * (K * N^4) := by
        exact mul_le_mul (hentry j) (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (max_le hN hL) _) hK)
          (by positivity) (by linarith)
      _ = _ := by ring
  have hh := LiftFlatScore.JetAt.sum Finset.univ (fun j _ => hj j)
  have he : coordDeriv i W = fun y => ∑ j, R i j * f j (L y) :=
    funext fun y => gradient_of_frame R hR W hW y i
  rw [he]
  refine hh.mono ?_
  simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring_nf
  exact le_rfl

/-- The common-frame prepared data of L3883–L3888 supply the inverse
premises directly in the parent coordinates of the vector inverse. -/
theorem parent_data (n L : ℕ) [NeZero L] (hn : 3 ≤ n) (hL : 2 ≤ L)
    (φ : ℝ → ℝ) (A : ℕ → ℝ) (F : FormClass) (σpoly : ℕ → ℕ → ℝ)
    (Bpoly : ℝ) (d : ℕ → ℕ) (c C : ℝ)
    (hc : 0 < c) (hcC : c ≤ C) (hBpoly : 0 < Bpoly)
    (hσ : ∀ p ∈ polyOrders, 0 < σpoly p.1 p.2) :
    ∃ B : ℝ, ∃ d₀ : ℕ, 1 ≤ B ∧ ∀ Cjet : ℕ → ℝ, ∃ b₀ : ℝ,
    Real.exp 1 < b₀ ∧ ∀ (D : LiftStepData n L), b₀ ≤ D.strength →
    D.IsLocal φ A F σpoly Bpoly d Cjet →
    (∀ V, MatrixInSpectralInterval c C (D.chart.precision V)) →
    ChartReady D ∧ ∀ e (w : D.OutputCoord → ℝ), ‖w‖ ≤ Real.log D.strength ^ 45 →
    let V := D.chart.outputAt e w
    LiftInverseData c C B D.strength 80 d₀ (D.chart.precision V)
      (D.chart.drift V) (D.chart.perturbation V) ∧
    ‖D.chart.drift V‖ ≤ B * Real.log D.strength ^ d₀ := by
  classical
  obtain ⟨B, d₀, E, hB, hprep⟩ := prepare n hn φ A F L hL σpoly Bpoly d c C hσ hBpoly hc hcC
  let N : ℝ := n+1
  let B' := N^5*B^2 + N*B + B + 1
  have hN : 1 ≤ N := by dsimp [N]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hB' : 1 ≤ B' := by
    dsimp [B']
    linarith [show 0 ≤ N^5*B^2 by positivity, show 0 ≤ N*B by positivity]
  refine ⟨B',d₀+80,hB',fun Cjet => ?_⟩
  obtain ⟨b₀,hb₀,hdata⟩ := hprep Cjet
  refine ⟨b₀,hb₀,fun D hb hl hspec => ?_⟩
  obtain ⟨hr, _, hprepared⟩ := hdata D hb hl hspec
  refine ⟨hr,?_⟩
  intro e w hw V
  let α : LiftLabel (Coarse D) n :=
    (0, ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by change (0:ℕ) < 1; decide⟩)
  obtain ⟨a⟩ := hprepared e α
  have h := a.data w hw
  let R := D.chart.commonFrame e V
  let s := Real.log D.strength
  let W := D.chart.perturbation V
  let P := liftGaussianCov s C (D.chart.precision V)
  have hV := cube_output D hr e w hw
  obtain ⟨hR,hR',hforward,hback⟩ := frame_norms D e V hV.positive
  have hH : a.H w = Rᵀ * D.chart.precision V * R := a.H_eq w hw
  have hd : a.linear w = Rᵀ *ᵥ D.chart.drift V := a.linear_eq w hw
  have hP : liftGaussianCov s C (a.H w) = Rᵀ * P * R := by
    rw [hH]
    exact covariance_conjugate s C _ _ hR hR'
  have hm : liftGaussianMean (liftGaussianCov s C (a.H w)) (a.linear w) =
      Rᵀ *ᵥ liftGaussianMean P (D.chart.drift V) := by
    rw [hP, hd, liftGaussianMean]
    simp only [liftGaussianMean, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [show R * Rᵀ = 1 from hR', Matrix.mul_one]
  have hparentMean : liftGaussianMean P (D.chart.drift V) =
      R *ᵥ liftGaussianMean (liftGaussianCov s C (a.H w)) (a.linear w) := by
    rw [hm, Matrix.mulVec_mulVec, hR', Matrix.one_mulVec]
  have hmean := h.2.2.1
  have hμ : ‖liftGaussianMean P (D.chart.drift V)‖ ≤ B' * s^45 := by
    rw [hparentMean]
    calc
      _ ≤ N * ‖liftGaussianMean (liftGaussianCov s C (a.H w)) (a.linear w)‖ := hforward _
      _ ≤ N * (B * s^45) := mul_le_mul_of_nonneg_left hmean (by linarith)
      _ ≤ _ := by
        rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (by positivity [hr.hs])
        dsimp [B']
        linarith [show 0 ≤ N^5*B^2 by positivity]
  have hW : HasPolynomialJets W := a.parent_W_poly w hw
  have hW_eq : (fun y => a.W (w,y)) = fun y => W (R *ᵥ y) := by
    funext y
    rw [a.W_eq w hw]
    rfl
  have hscore := h.2.2.2.2
  simp_rw [hW_eq] at hscore
  have hj := parent_score_jets R hR' N (B*D.strength⁻¹*s^d₀) hN
    (by positivity [hr.hs,hr.positive]) hforward hback W (hW.1.differentiable (by simp)) hscore
  have hncard : (Fintype.card D.InputCoord : ℝ) ≤ B' * s^80 := by
    refine h.2.1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity [hr.hs]))
    dsimp [B']; linarith [show 0 ≤ N*B by positivity, show 0 ≤ N^5*B^2 by positivity]
  constructor
  swap
  · have hd' : D.chart.drift V = R *ᵥ a.linear w := by
      rw [hd, Matrix.mulVec_mulVec, show R * Rᵀ = 1 from hR', Matrix.one_mulVec]
    rw [hd']
    have hval := (a.linear_jet w hw).norm_le 0 (by decide)
    rw [norm_iteratedFDeriv_zero] at hval
    calc
      _ ≤ N * ‖a.linear w‖ := hforward _
      _ ≤ N * (B*s^d₀) := mul_le_mul_of_nonneg_left hval (by linarith)
      _ ≤ B' * s^d₀ := by
        rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (by positivity [hr.hs])
        dsimp [B']; linarith [show 0 ≤ N^5*B^2 by positivity]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hr.hs (by omega)) (by linarith)
  refine ⟨hspec V, hncard, hμ, hW, fun i => ?_⟩
  refine ⟨(hj i).1, fun r hr' z hz => ((hj i).2 r hr' z hz).trans ?_⟩
  have hbpos := hr.positive.le
  have hspos : 0 ≤ s := by linarith [hr.hs]
  calc
    _ ≤ (B*s^80)*N^5*(B*D.strength⁻¹*s^d₀) := by
      gcongr
      exact h.2.1
    _ = (N^5*B^2)*D.strength⁻¹*s^(d₀+80) := by rw [pow_add]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      dsimp [B']
      linarith [show 0 ≤ N*B by positivity]

end
end SigmaModel.PinTensorResidual
