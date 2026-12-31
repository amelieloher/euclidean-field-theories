module

public import SigmaModel.Proofs.Pin.RotationSource.LocalModel
public import SigmaModel.Proofs.Pin.RotationSource.Affine
public import SigmaModel.Proofs.Lift.Velocity.Closed.LiftVelocityExpansion
public import SigmaModel.Proofs.Lift.Edge.Polynomial

/-! Weighted kernel jets from LiftVelocityExpansion for
`PinRotationSourceAffine` (L4418–L4427). -/

@[expose] public section

namespace SigmaModel.PinRotationSource

open MvPolynomial LiftSource

noncomputable section

variable {n L : ℕ} [NeZero L] (D : LiftStepData n L)

abbrev FineLabel := LiftLabel (Fine D) n
abbrev CoarseLabel := LiftLabel (Coarse D) n

def predEntry (x : FineLabel D) (α : CoarseLabel D) : ℝ :=
  liftPlaneKernel (cutPrediction D) x α

theorem predEntry_eq (x : FineLabel D) (α : CoarseLabel D)
    (q : Config (Fine D) n) (V : Config (Coarse D) n) :
    predEntry D x α = D.chartPrediction q V x α := by
  rfl

/-- A common choice of weighted polynomial jets for every column of the uncut kernel. -/
structure KernelModel (e : Sph n) (a B E : ℝ) where
  first : FineLabel D → CoarseLabel D → Poly D
  second : FineLabel D → CoarseLabel D → Poly D
  degree₁ : ∀ x α, (first x α).totalDegree ≤ 1
  degree₂ : ∀ x α, (second x α).totalDegree ≤ 2
  predBound : ∀ x α, |predEntry D x α| ≤
    B * Real.exp (-a * stepDist D (Sum.inl x.1) (Sum.inr α.1))
  firstBound : ∀ x α, liftPolyNorm (weight D a (Sum.inr α.1)) (first x α) ≤
    B * Real.exp (-a * stepDist D (Sum.inl x.1) (Sum.inr α.1))
  secondBound : ∀ x α, liftPolyNorm (weight D a (Sum.inr α.1)) (second x α) ≤
    B * Real.exp (-a * stepDist D (Sum.inl x.1) (Sum.inr α.1))
  error : ∀ x α, LiftJetLe 2 (D.commonBox 55) (E * spinNoise D.strength ^ 3)
    (fun p => D.uncutCorrection (D.commonRead e p).1 (D.commonRead e p).2 x α -
      spinNoise D.strength * D.evalCommon (first x α) p -
      spinNoise D.strength ^ 2 * D.evalCommon (second x α) p)

private theorem extract_weight_bound (a B : ℝ) (ha : 0 ≤ a)
    (α : CoarseLabel D) (P Q : FineLabel D → Poly D)
    (h : ∑ x, Real.exp (a * stepDist D (Sum.inl x.1) (Sum.inr α.1)) *
      (liftPolyNorm (weight D a (Sum.inr α.1)) (P x) +
        liftPolyNorm (weight D a (Sum.inr α.1)) (Q x)) ≤ B)
    (x : FineLabel D) :
    liftPolyNorm (weight D a (Sum.inr α.1)) (P x) ≤
      B * Real.exp (-a * stepDist D (Sum.inl x.1) (Sum.inr α.1)) ∧
    liftPolyNorm (weight D a (Sum.inr α.1)) (Q x) ≤
      B * Real.exp (-a * stepDist D (Sum.inl x.1) (Sum.inr α.1)) := by
  let w := weight D a (Sum.inr α.1)
  let d := fun x : FineLabel D => stepDist D (Sum.inl x.1) (Sum.inr α.1)
  have hw i : 0 ≤ w i := zero_le_one.trans (weight_one D ha _ i)
  have hP i := LiftFlat.polyNorm_nonneg w hw (P i)
  have hQ i := LiftFlat.polyNorm_nonneg w hw (Q i)
  have hsum := (Finset.single_le_sum (f := fun i : FineLabel D =>
      Real.exp (a*d i) * (liftPolyNorm w (P i) + liftPolyNorm w (Q i)))
    (fun i _ => by positivity [hP i, hQ i]) (Finset.mem_univ x)).trans h
  have hh := mul_le_mul_of_nonneg_right hsum (Real.exp_nonneg (-a*d x))
  rw [mul_comm (Real.exp (a*d x)), mul_assoc, ← Real.exp_add,
    show a*d x + -a*d x = 0 by ring, Real.exp_zero, mul_one] at hh
  exact ⟨(le_add_of_nonneg_right (hQ x)).trans hh,
    (le_add_of_nonneg_left (hP x)).trans hh⟩

/-- The uniform structural constants of the kernel precede the inverse order. -/
theorem kernel_models (n L : ℕ) [NeZero L] (hn : 3 ≤ n) (hL : 2 ≤ L)
    (φ : ℝ → ℝ) (A : ℕ → ℝ) (F : FormClass) (σpoly : ℕ → ℕ → ℝ)
    (Bpoly : ℝ) (d : ℕ → ℕ) (c C : ℝ)
    (hσ : ∀ p ∈ polyOrders, 0 < σpoly p.1 p.2) (hBpoly : 0 < Bpoly)
    (hc : 0 < c) (hcC : c ≤ C) :
    ∃ a B : ℝ, 0 < a ∧ 1 ≤ B ∧
      ∀ J Cjet, ∃ K b₀ : ℝ, ∃ r : ℕ, 0 < K ∧ Real.exp 1 < b₀ ∧
        ∀ (D : LiftStepData n L), b₀ ≤ D.strength → D.order = J → D.upper = C →
          D.IsLocal φ A F σpoly Bpoly d Cjet →
          (∀ V, Bg.MatrixInSpectralInterval c C (D.chart.precision V)) →
          ∀ e, Nonempty (KernelModel D e a B (K * Real.log D.strength ^ r)) := by
  obtain ⟨a₁, B₁, ha₁, hB₁, hpred⟩ := prediction_bound A F L
  obtain ⟨a₂, B₂, ha₂, hB₂, r, hvel⟩ :=
    LiftVelocityExpansion.proof n hn φ A F L hL σpoly Bpoly d c C hσ hBpoly hc hcC
  let a := min a₁ a₂
  let B := 1 + B₁ + B₂
  have ha : 0 < a := lt_min ha₁ ha₂
  refine ⟨a,B,ha,by dsimp [B]; linarith, ?_⟩
  intro J Cjet
  obtain ⟨K,b₀,hK,hb₀,hv⟩ := hvel J Cjet
  refine ⟨K,b₀,r,hK,hb₀, ?_⟩
  intro D hb hJ hC hl hs e
  classical
  choose P Q hdeg hsum herror using hv D hb hl hJ hC hs e
  have hdec (x : FineLabel D) (α : CoarseLabel D) {a' : ℝ} (hh : a ≤ a') :
      Real.exp (-a' * stepDist D (Sum.inl x.1) (Sum.inr α.1)) ≤
        Real.exp (-a * stepDist D (Sum.inl x.1) (Sum.inr α.1)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hh)
      (sourceDist_nonneg _ _ _ _ _))
  have hw (α : CoarseLabel D) := weight_eq D hl.1 hl.2.1 a₂ α.1
  have hsum' (α : CoarseLabel D) :
      ∑ x : FineLabel D, Real.exp (a₂ * stepDist D (Sum.inl x.1) (Sum.inr α.1)) *
        (liftPolyNorm (weight D a₂ (Sum.inr α.1)) (P α x) +
          liftPolyNorm (weight D a₂ (Sum.inr α.1)) (Q α x)) ≤ B₂ := by
    rw [hw α]
    have h := hsum α
    simpa only [show ∀ x : FineLabel D, stepDist D (Sum.inl x.1) (Sum.inr α.1) =
      (liftAux L D.strength).liftParentDist D.grid 0 x.1 α.1 from
        fun x => sourceDist_mixed _ _ _ (compatible D hl.1) _ _] using h
  have hbnd (x : FineLabel D) (α : CoarseLabel D) :=
    extract_weight_bound D a₂ B₂ ha₂.le α (P α) (Q α) (hsum' α) x
  refine ⟨⟨fun x α => P α x, fun x α => Q α x, fun x α => (hdeg α x).1,
    fun x α => (hdeg α x).2, ?_, ?_, ?_, ?_⟩⟩
  · intro x α
    rw [predEntry_eq D x α (fun _ => e) (fun _ => e)]
    exact (hpred D φ hl.1 hl.2.1 hl.2.2.1 hl.2.2.2.1 x α _ _).trans
      (mul_le_mul (by dsimp [B]; linarith) (hdec x α (min_le_left _ _))
        (by positivity) (by dsimp [B]; positivity))
  · intro x α
    exact (LiftFlat.polyNorm_mono (fun i => zero_le_one.trans (weight_one D ha.le _ i))
      (weight_mono D (min_le_right _ _) _) _).trans ((hbnd x α).1.trans
        (mul_le_mul (by dsimp [B]; linarith) (hdec x α (min_le_right _ _))
          (by positivity) (by dsimp [B]; positivity)))
  · intro x α
    exact (LiftFlat.polyNorm_mono (fun i => zero_le_one.trans (weight_one D ha.le _ i))
      (weight_mono D (min_le_right _ _) _) _).trans ((hbnd x α).2.trans
        (mul_le_mul (by dsimp [B]; linarith) (hdec x α (min_le_right _ _))
          (by positivity) (by dsimp [B]; positivity)))
  · intro x α
    convert herror α x using 1
    ring

namespace KernelModel

variable {D : LiftStepData n L} {e : Sph n} {a B E : ℝ}
    (H : KernelModel D e a B E)

def affine (x : FineLabel D) (α : CoarseLabel D) : AffineModel (Arg D) :=
  ⟨predEntry D x α, H.first x α, H.degree₁ x α⟩

theorem affine_budget (x : FineLabel D) (α : CoarseLabel D) :
    (H.affine x α).budget (weight D a (Sum.inr α.1)) ≤
      2 * B * Real.exp (-a * stepDist D (Sum.inl x.1) (Sum.inr α.1)) := by
  change |predEntry D x α| + liftPolyNorm (weight D a (Sum.inr α.1)) (H.first x α) ≤ _
  linarith only [H.predBound x α, H.firstBound x α]

theorem poly_bound (ha : 0 ≤ a) (x : FineLabel D) (α : CoarseLabel D) :
    liftPolyNorm (fun _ => 1) (H.first x α) ≤ B ∧
    liftPolyNorm (fun _ => 1) (H.second x α) ≤ B := by
  have hB : 0 ≤ B := nonneg_of_mul_nonneg_left
    ((abs_nonneg _).trans (H.predBound x α)) (Real.exp_pos _)
  have he : Real.exp (-a * stepDist D (Sum.inl x.1) (Sum.inr α.1)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha)
      (sourceDist_nonneg _ _ _ _ _))
  have hh := mul_le_of_le_one_right hB he
  exact ⟨(LiftFlat.polyNorm_mono (fun _ => zero_le_one) (weight_one D ha _) _).trans
    ((H.firstBound x α).trans hh),
    (LiftFlat.polyNorm_mono (fun _ => zero_le_one) (weight_one D ha _) _).trans
      ((H.secondBound x α).trans hh)⟩

theorem value_error (ha : 0 ≤ a) (hE : 0 ≤ E) (_hg : 0 ≤ spinNoise D.strength)
    (hg1 : spinNoise D.strength ≤ 1) (R : ℝ) (hR : 1 ≤ R)
    (x : FineLabel D) (α : CoarseLabel D) (p : D.CommonCoords)
    (hp : p ∈ D.commonBox 55) (hpn : ‖p‖ ≤ R) :
    |D.uncut (D.commonRead e p).1 (D.commonRead e p).2 x α -
      (H.affine x α).eval (spinNoise D.strength) (args D p)| ≤
      (E + B * R ^ 2) * spinNoise D.strength ^ 2 := by
  let g := spinNoise D.strength
  have hh := (H.error x α).2 0 (by decide) p hp
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hh
  have hcoord (i : Arg D) : |args D p i| ≤ R * 1 := by
    rw [mul_one]
    cases i with
    | inl i => exact (norm_le_pi_norm p.2 i).trans ((le_max_right _ _).trans hpn)
    | inr i => exact (norm_le_pi_norm p.1 i).trans ((le_max_left _ _).trans hpn)
  have h := LiftEdge.eval_bound (H.second x α) (args D p) (fun _ => 1) hR
    (fun _ => zero_le_one) hcoord 2 (H.degree₂ x α)
  have h₂ := h.trans (mul_le_mul_of_nonneg_left (H.poly_bound ha x α).2 (by positivity))
  change |predEntry D x α + D.uncutCorrection (D.commonRead e p).1 (D.commonRead e p).2 x α -
    (predEntry D x α + g * D.evalCommon (H.first x α) p)| ≤ _
  rw [show predEntry D x α + D.uncutCorrection (D.commonRead e p).1 (D.commonRead e p).2 x α -
      (predEntry D x α + g * D.evalCommon (H.first x α) p) =
    (D.uncutCorrection (D.commonRead e p).1 (D.commonRead e p).2 x α -
      g * D.evalCommon (H.first x α) p - g^2 * D.evalCommon (H.second x α) p) +
      g^2 * D.evalCommon (H.second x α) p by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (sq_nonneg g)]
  have h₁ : E * g^3 ≤ E*g^2 := by
    rw [pow_succ, ← mul_assoc]
    exact mul_le_of_le_one_right (mul_nonneg hE (sq_nonneg g)) hg1
  change |D.evalCommon (H.second x α) p| ≤ R^2 * B at h₂
  change _ ≤ (E + B*R^2)*g^2
  nlinarith only [hh, h₁, mul_le_mul_of_nonneg_left h₂ (sq_nonneg g)]

end KernelModel

end

end SigmaModel.PinRotationSource
