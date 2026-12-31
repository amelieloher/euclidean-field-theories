module

public import SigmaModel.Proofs.Pin.RotationSource.Proof
public import SigmaModel.Proofs.Pin.Source.ChartAssembly

/-! Retain the first-order rotation coefficient budget for PinSourceAffine,
L4413–L4434 and L4495–L4502. The weighted models are those of RotationSource. -/

public section

open scoped Matrix

namespace SigmaModel.PinSourceChart

open PinRotationSource LiftSource

noncomputable section

variable {n L : ℕ} [NeZero L] {D : LiftStepData n L} {e : Sph n} {a B E M : ℝ}

/-- The weighted source model in either case has a common unweighted budget. -/
theorem source_unweighted (H : SourceData D e a B E M)
    {φ : ℝ → ℝ} {A : ℕ → ℝ} (hg : D.grid = ordinaryGrid φ L)
    (hr : D.grid.IsRegular A) (S : PinSource (Coarse D) n) (x : FineLabel D) :
    (sourceModel H S x).budget (fun _ => 1) ≤ sourceBound n L a B M := by
  have hB := H.bound
  have hL := H.localB_one
  have hP := planeBound_one n
  have hF := fieldBound_nonneg H
  have hpair : 0 ≤ pairBound n L a B M := by unfold pairBound; positivity
  have hsingle : 0 ≤ (Fintype.card (Bg.RotPlane n) : ℝ)*2*B*H.localB := by positivity
  cases S with
  | inl α =>
    change (singleModel H α x).budget (fun _ => 1) ≤ _
    refine ((singleModel H α x).budget_mono (fun _ => zero_le_one)
      (weight_one D H.rate.le _)).trans ((single_budget H α x).trans ?_)
    have he : Real.exp (-a * stepDist D (Sum.inl x.1) (Sum.inr α.1)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr H.rate.le) (sourceDist_nonneg _ _ _ _ _))
    exact (mul_le_of_le_one_right hsingle he).trans (by unfold sourceBound; linarith)
  | inr αβ =>
    obtain ⟨α, β⟩ := αβ
    change (pairModel H α β x).budget (fun _ => 1) ≤ _
    have ha : 0 ≤ a/16 := by linarith [H.rate]
    refine ((pairModel H α β x).budget_mono (fun _ => zero_le_one)
      (weight_one D ha _)).trans ((pair_budget H hg hr α β x).trans ?_)
    have he : Real.exp (-(a/16) *
        (stepDist D (Sum.inl x.1) (Sum.inr β.1) +
          stepDist D (Sum.inr α.1) (Sum.inr β.1))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha)
        (add_nonneg (sourceDist_nonneg _ _ _ _ _) (sourceDist_nonneg _ _ _ _ _)))
    exact (mul_le_of_le_one_right hpair he).trans (by unfold sourceBound; linarith)

/-- The explicit rotation coefficients from the affine polynomial model. -/
@[expose] def modelData (W : FineLabel D → AffineModel (Arg D)) : RotationData D where
  leading x := (W x).constTerm
  offset x := (W x).linear.coeff 0
  input x j := (W x).linear.coeff (Finsupp.single (Sum.inl j) 1)
  output x j := (W x).linear.coeff (Finsupp.single (Sum.inr j) 1)

theorem model_firstOrder (W : FineLabel D → AffineModel (Arg D)) (p : D.CommonCoords) :
    (modelData W).firstOrder p = fun x => (W x).linear.eval (args D p) := by
  classical
  funext x
  change (W x).linear.coeff 0 +
    ((fun x j => (W x).linear.coeff (Finsupp.single (Sum.inl j) 1)) *ᵥ p.2) x +
    ((fun x j => (W x).linear.coeff (Finsupp.single (Sum.inr j) 1)) *ᵥ p.1) x = _
  rw [affine_eval _ (W x).degree, Fintype.sum_sum_type]
  simp only [args, Sum.elim_inl, Sum.elim_inr, Matrix.mulVec, dotProduct]
  ring

/-- The same model witnesses as PinRotationSourceAffine, retaining the
first-order logarithmic budget needed by the chart conversion. -/
theorem rotation_affine_with_budget :
    ∀ (n L : ℕ) [NeZero L], 3 ≤ n → 2 ≤ L →
    ∀ (φ : ℝ → ℝ) (A : ℕ → ℝ) (F : FormClass) (σpoly : ℕ → ℕ → ℝ)
      (Bpoly : ℝ) (d : ℕ → ℕ) (c C : ℝ),
    (∀ p ∈ polyOrders, 0 < σpoly p.1 p.2) → 0 < Bpoly → 0 < c → c ≤ C →
    ∃ K rate : ℝ, 0 < K ∧ 0 < rate ∧
    ∀ (J : ℕ) (Cjet : ℕ → ℝ), ∃ K' b₀ : ℝ, ∃ r : ℕ,
      0 < K' ∧ Real.exp 1 < b₀ ∧
    ∀ (D : LiftStepData n L), b₀ ≤ D.strength → D.order = J → D.upper = C →
    D.IsLocal φ A F σpoly Bpoly d Cjet →
    (∀ V, Bg.MatrixInSpectralInterval c C (D.chart.precision V)) →
    ∀ (e : Sph n) (S : PinSource (Coarse D) n), ∃ W : RotationData D,
      (∀ x, |W.leading x| ≤ K * Real.exp (-rate * D.pinDiameter S x.1 x.1)) ∧
      (∀ x j, |W.input x j| ≤ K * Real.exp (-rate * D.pinDiameter S x.1 j.1)) ∧
      (∀ α, S = .inl α → W.leading =
        D.chartPrediction (fun _ => e) (fun _ => e) *ᵥ pinVertical (fun _ => e) (pinBasis α)) ∧
      ∀ p ∈ D.commonBox 55,
        ‖W.firstOrder p‖ ≤ K' * Real.log D.strength ^ r ∧
        ‖pinSource D.uncut (D.commonRead e p).1 (D.commonRead e p).2 S -
          (W.leading + spinNoise D.strength • W.firstOrder p)‖ ≤
          K' * spinNoise D.strength ^ 2 * Real.log D.strength ^ r := by
  intro n L _ hn hL φ A F σpoly Bpoly d c C hσ hBpoly hc hcC
  obtain ⟨a,B,ha,hB,hmodel⟩ := kernel_models n L hn hL φ A F σpoly Bpoly d c C hσ hBpoly hc hcC
  obtain ⟨M,hM⟩ := multiplier_bound n
  obtain ⟨bG,hbG,hG⟩ := box_threshold n
  have hM₁ := hM.one
  have hP := planeBound_one n
  have hF : 0 ≤ fieldBound n L a B M := by unfold fieldBound SourceData.localBound; positivity
  have hE : 0 ≤ pairErrorBound n L a B M := by unfold pairErrorBound; positivity
  let K₀ := sourceBound n L a B M
  have hK₀ : 0 < K₀ := by
    unfold K₀ sourceBound pairBound SourceData.localBound
    positivity
  refine ⟨K₀,a/32,hK₀,by positivity,?_⟩
  intro J Cjet
  obtain ⟨K,b₀,r,hK,hb₀,hmod⟩ := hmodel J Cjet
  let C₀ := max 1 (numericalConstant n L B M K)
  have hC₀ : 0 < C₀ := zero_lt_one.trans_le (le_max_left _ _)
  let C₁ := (24+pairErrorBound n L a B M)*C₀^15
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  let K' := K₀ + C₁
  let r' := 15 * max r 80
  have hK' : 0 < K' := by dsimp [K']; linarith
  refine ⟨K', max b₀ bG, r', hK', hb₀.trans_le (le_max_left _ _), ?_⟩
  intro D hb hJ hupper hl hspec e S
  have G := hG L D ((le_max_right _ _).trans hb)
  obtain ⟨KM⟩ := hmod D ((le_max_left _ _).trans hb) hJ hupper hl hspec e
  let H : SourceData D e a B (K*Real.log D.strength^r) M :=
    ⟨KM,G,ha,hB,by positivity [G.ready.hs],hM⟩
  let W := sourceModel H S
  let D₀ := modelData W
  have hcoeff := source_coefficients H hl.1 hl.2.1 S
  refine ⟨D₀,hcoeff.1,hcoeff.2,?_,?_⟩
  · intro α hα
    subst S
    funext x
    exact single_constant H α x
  · intro p hp
    have hs := G.ready.hs
    constructor
    · rw [show D₀ = modelData W from rfl, model_firstOrder]
      apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
      intro x
      change |(W x).linear.eval (args D p)| ≤ _
      have hb := source_unweighted H hl.1 hl.2.1 S x
      refine (affine_linear_eval_bound D (W x) H.R K₀ H.R_one hb p (H.norm_box hp)).trans ?_
      have hpow : Real.log D.strength ^ 55 ≤ Real.log D.strength ^ r' :=
        pow_le_pow_right₀ hs (by dsimp [r']; have := le_max_right r 80; omega)
      calc
        _ = K₀ * Real.log D.strength ^ 55 := by ring
        _ ≤ K' * Real.log D.strength ^ 55 :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC₁) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left hpow hK'.le
    · change ‖pinSource D.uncut (D.commonRead e p).1 (D.commonRead e p).2 S -
        ((fun x => (W x).constTerm) + spinNoise D.strength •
          ((fun x => (W x).linear.coeff 0) +
            (fun x j => (W x).linear.coeff (Finsupp.single (Sum.inl j) 1)) *ᵥ p.2 +
            (fun x j => (W x).linear.coeff (Finsupp.single (Sum.inr j) 1)) *ᵥ p.1))‖ ≤ _
      rw [← affine_components W H.g p]
      refine (pi_norm_le_iff_of_nonneg (by positivity [G.ready.hs])).mpr fun x => ?_
      change |pinSource D.uncut (D.commonRead e p).1 (D.commonRead e p).2 S x -
        (W x).eval H.g (args D p)| ≤ _
      refine (source_error H hn hc hcC hl hupper hspec S x p hp).trans ?_
      have hT : H.T ≤ C₀ * Real.log D.strength ^ max r 80 :=
        (numerical_bound H K hK.le r rfl).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity : 0 ≤
          Real.log D.strength ^ max r 80))
      have hT' := pow_le_pow_left₀ (by linarith [H.T_bounds.1]) hT 15
      calc
        _ ≤ (24+pairErrorBound n L a B M)*(C₀*Real.log D.strength^(max r 80))^15*H.g^2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT' (by linarith)) (sq_nonneg _)
        _ = C₁ * H.g^2 * Real.log D.strength ^ r' := by
          dsimp only [C₁,r']
          rw [mul_pow, ← pow_mul, Nat.mul_comm (max r 80) 15]
          ring
        _ ≤ _ := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (le_add_of_nonneg_left hK₀.le) (sq_nonneg _)) (by positivity)

end

end SigmaModel.PinSourceChart
