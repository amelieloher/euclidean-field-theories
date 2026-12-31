module

public import SigmaModel.Proofs.Lift.JointDivergence.ChartSmooth
public import SigmaModel.Proofs.Lift.Uncut.SourceJets

/-!
# Jets of the uncentered joint source
LiftJointDivergence, L4005–L4006 and L4056.
The ambient differentiation argument adapts Lift/Uncut/SourceJets.lean
and Lift/UncutEquivariance/ScoreDerivative.lean of the same SigmaModel library.
-/

public section

open scoped Matrix
namespace SigmaModel.LiftJointDivergenceProof

open Bg LiftFlatScore LiftUncutSmoothProof Filter
open LiftUncut (basis_deriv jointDiv_const pred)

noncomputable section

variable {n L : ℕ} [NeZero L]

/-- The original scalar source before subtraction at the zero input. -/
@[expose] def commonUncentered (D : LiftStepData n L) (e : Sph n)
    (α : LiftLabel (Coarse D) n) (p : D.CommonCoords) : ℝ :=
  D.uncutSource (D.chart.outputAt e p.1) α
    (D.chart.commonFrame e (D.chart.outputAt e p.1) *ᵥ p.2)

/-- The ambient velocity of the compensated prediction, with fixed coefficients. -/
def sourceVelocity (D : LiftStepData n L) (α : LiftLabel (Coarse D) n) :
    JointRead D →L[ℝ] JointRead D :=
  let B := (liftPlaneKernel (n := n) (pred D)) *ᵥ Pi.single α 1
  (ContinuousLinearMap.pi fun x => (liftGenerator B x).comp
    ((ContinuousLinearMap.proj x).comp (ContinuousLinearMap.fst ℝ _ _))).prod
  (ContinuousLinearMap.pi fun x => (liftGenerator (Pi.single α 1) x).comp
    ((ContinuousLinearMap.proj x).comp (ContinuousLinearMap.snd ℝ _ _)))

open Classical in
private theorem basis_left_at {X Y : Type} [Fintype X] [Fintype Y]
    (a : LiftLabel X n) (S : Config X n → Config Y n → ℝ)
    (f : (X → Amb n) × (Y → Amb n) → ℝ)
    (q : Config X n) (V : Config Y n)
    (hf : DifferentiableAt ℝ f (ambientConfig q, ambientConfig V))
    (htrace : ∀ q V, f (ambientConfig q, ambientConfig V) = S q V) :
    liftBasisDeriv a (fun v => S v V) q =
      fderiv ℝ f (ambientConfig q, ambientConfig V)
        ((fun x => if x = a.1 then planeGenerator a.2 (q x) else 0), 0) := by
  classical
  let g := fun v : X → Amb n => f (v, ambientConfig V)
  let I := ContinuousLinearMap.inl ℝ (X → Amb n) (Y → Amb n)
  have hI : HasFDerivAt (fun v : X → Amb n => (v, ambientConfig V)) I (ambientConfig q) :=
    (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
  have hd : HasFDerivAt g (fderiv ℝ f (ambientConfig q, ambientConfig V) ∘SL I)
      (ambientConfig q) := hf.hasFDerivAt.comp (ambientConfig q) hI
  rw [basis_deriv a _ g q hd.differentiableAt (fun v => htrace v V), hd.fderiv]
  rfl

open Classical in
private theorem basis_right_at {X Y : Type} [Fintype X] [Fintype Y]
    (a : LiftLabel Y n) (S : Config X n → Config Y n → ℝ)
    (f : (X → Amb n) × (Y → Amb n) → ℝ)
    (q : Config X n) (V : Config Y n)
    (hf : DifferentiableAt ℝ f (ambientConfig q, ambientConfig V))
    (htrace : ∀ q V, f (ambientConfig q, ambientConfig V) = S q V) :
    liftBasisDeriv a (S q) V =
      fderiv ℝ f (ambientConfig q, ambientConfig V)
        (0, (fun x => if x = a.1 then planeGenerator a.2 (V x) else 0)) := by
  classical
  let g := fun v : Y → Amb n => f (ambientConfig q, v)
  let I := ContinuousLinearMap.inr ℝ (X → Amb n) (Y → Amb n)
  have hI : HasFDerivAt (fun v : Y → Amb n => (ambientConfig q, v)) I (ambientConfig V) :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  have hd : HasFDerivAt g (fderiv ℝ f (ambientConfig q, ambientConfig V) ∘SL I)
      (ambientConfig V) := hf.hasFDerivAt.comp (ambientConfig V) hI
  rw [basis_deriv a _ g V hd.differentiableAt (fun v => htrace q v), hd.fderiv]
  rfl

open Classical in
private theorem sum_velocity {X : Type} [Fintype X] (B : LiftLabel X n → ℝ)
    (q : Config X n) :
    (∑ a : LiftLabel X n, B a • (fun x => if x = a.1 then planeGenerator a.2 (q x) else 0)) =
      fun x => liftGenerator B x (q x) := by
  classical
  funext x
  simp only [Finset.sum_apply, Pi.smul_apply, Fintype.sum_prod_type, liftGenerator,
    _root_.sum_apply, _root_.smul_apply, smul_ite, smul_zero]
  simp

/-- The joint source only needs the differential of the ambient action at the spin
readout. -/
theorem source_eq_derivative (D : LiftStepData n L) (e : Sph n)
    (α : LiftLabel (Coarse D) n) (p : D.CommonCoords)
    (F : JointRead D → ℝ) (hF : DifferentiableAt ℝ F (commonAmbient D e p))
    (htrace : ∀ q V, F (ambientConfig q, ambientConfig V) =
      D.chart.action q + D.chart.cost q V) :
    commonUncentered D e α p =
      fderiv ℝ F (commonAmbient D e p) (sourceVelocity D α (commonAmbient D e p)) := by
  classical
  let q := (D.commonRead e p).1
  let V := (D.commonRead e p).2
  let B : LiftLabel (Coarse D) n → ℝ := Pi.single α 1
  let U := liftPlaneKernel (n := n) (pred D)
  let S := fun q V => D.chart.action q + D.chart.cost q V
  let df := fderiv ℝ F (ambientConfig q, ambientConfig V)
  change liftJointDiv S (fun _ _ => U) B q V = df _
  rw [jointDiv_const]
  simp_rw [basis_left_at _ S F q V hF htrace, basis_right_at _ S F q V hF htrace,
    ← smul_eq_mul, ← map_smul, ← map_sum, ← map_add]
  congr 1
  apply Prod.ext
  · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, smul_zero,
      Finset.sum_const_zero, add_zero]
    convert sum_velocity (U *ᵥ B) q using 1
    · apply Finset.sum_congr rfl
      intro a _
      congr 1
      funext x
      split_ifs <;> rfl
    · rfl
  · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, smul_zero,
      Finset.sum_const_zero, zero_add]
    convert sum_velocity B V using 1
    · apply Finset.sum_congr rfl
      intro a _
      congr 1
      funext x
      split_ifs <;> rfl
    · rfl

private theorem generator_norm {X : Type} (B : LiftLabel X n → ℝ) (x : X)
    {P : ℝ} (hB : ∀ a, ‖B a‖ ≤ P) :
    ‖liftGenerator B x‖ ≤ (Fintype.card (RotPlane n) : ℝ) * P := by
  unfold liftGenerator
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ τ : RotPlane n, P := by
      apply Finset.sum_le_sum
      intro τ _
      rw [norm_smul]
      exact (mul_le_mul_of_nonneg_left (LiftGrowth.plane_unit τ).2 (norm_nonneg _)).trans
        (by simpa using hB (x, τ))
    _ = _ := by simp [nsmul_eq_mul]

private theorem sourceVelocity_norm (D : LiftStepData n L) (α : LiftLabel (Coarse D) n)
    {P : ℝ} (hP : 1 ≤ P) (hpred : ∀ x Y, ‖pred D x Y‖ ≤ P) :
    ‖sourceVelocity D α‖ ≤ (Fintype.card (RotPlane n) : ℝ) * P := by
  classical
  let B := (liftPlaneKernel (n := n) (pred D)) *ᵥ (Pi.single α 1)
  have hb (a : LiftLabel (Fine D) n) : ‖B a‖ ≤ P := by
    simp only [B, Matrix.mulVec_single_one, Matrix.col_apply, liftPlaneKernel, Matrix.of_apply]
    split_ifs
    · exact hpred _ _
    · simpa using zero_le_one.trans hP
  have hc (a : LiftLabel (Coarse D) n) : ‖(Pi.single α 1 : LiftLabel (Coarse D) n → ℝ) a‖ ≤ P := by
    simp only [Pi.single_apply]
    split_ifs <;> simp [hP, zero_le_one.trans hP]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p => ?_
  change max ‖fun x => liftGenerator B x (p.1 x)‖
    ‖fun x => liftGenerator (Pi.single α 1) x (p.2 x)‖ ≤ _
  apply max_le
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro x
    exact ((liftGenerator B x).le_opNorm _).trans
      (mul_le_mul (generator_norm B x hb)
        ((norm_le_pi_norm p.1 x).trans (norm_fst_le _)) (norm_nonneg _) (by positivity))
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro x
    exact ((liftGenerator (Pi.single α 1) x).le_opNorm _).trans
      (mul_le_mul (generator_norm _ x hc)
        ((norm_le_pi_norm p.2 x).trans (norm_snd_le _)) (norm_nonneg _) (by positivity))

/-- All finite jets, including the output-only value at zero, have a structural
power of the strength. -/
theorem commonUncentered_jets (n L r : ℕ) [NeZero L] (hn : 3 ≤ n)
    (φ : ℝ → ℝ) (A : ℕ → ℝ) (F : FormClass) (σpoly : ℕ → ℕ → ℝ)
    (Bpoly : ℝ) (d : ℕ → ℕ) :
    ∃ E : ℕ, ∀ Cjet : ℕ → ℝ, ∃ K : ℝ, 0 < K ∧
      ∀ (D : LiftStepData n L), ChartReady D → D.IsLocal φ A F σpoly Bpoly d Cjet →
      ∀ e (α : LiftLabel (Coarse D) n) (p : D.CommonCoords), ‖p.1‖ ≤ radius D →
        LiftFlatScore.JetAt r (commonUncentered D e α) p (K * D.strength ^ E) := by
  obtain ⟨C, hC, hread⟩ := joint_read_jet n r
  obtain ⟨P, hP, hpred⟩ := prediction_row_bound A F L
  obtain ⟨E, haction⟩ := jointAction_jets n L (r+1) hn φ A F σpoly Bpoly d
  refine ⟨E, fun Cjet => ?_⟩
  obtain ⟨B, hB, hF⟩ := haction Cjet
  let K := 2^r * r.factorial * B * C^(r+1) *
    (1 + (Fintype.card (RotPlane n) : ℝ) * max 1 P)
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  intro D hb hl e α p hp
  have hlog := hb.log_ge
  have hs : 1 ≤ Real.log D.strength := by linarith
  have hb' : 1 ≤ D.strength :=
    (Real.one_le_exp (by norm_num)).trans ((Real.le_log_iff_exp_le hb.positive).mp hb.log_ge)
  have htr := jointAction_trace D hn hl.2.1 hl.2.2.1 (by linarith)
  have hgrid : D.grid.side = L := by rw [hl.1]; rfl
  have hp' (x : Fine D) (Y : Coarse D) : ‖pred D x Y‖ ≤ max 1 P :=
    ((Finset.single_le_sum (fun Z _ => norm_nonneg (pred D x Z)) (Finset.mem_univ Y)).trans
      (hpred n D hl.2.1 hgrid hl.2.2.1 hl.2.2.2.1 x)).trans (le_max_right _ _)
  have hR := sourceVelocity_norm D α (le_max_left _ _) hp'
  let R := sourceVelocity D α
  let Q := commonAmbient D e
  have hQ := hread L D hb e p hp
  have hF' := hF D hb' hs hl
  have hJ : ∀ p, LiftFlatScore.JetAt (r+1) (jointAction D) (Q p) (B * D.strength ^ E) :=
    fun p => hF' (D.commonRead e p).1 (D.commonRead e p).2
  have hd : LiftFlatScore.JetAt r (fderiv ℝ (jointAction D)) (Q p) (B * D.strength ^ E) :=
    ⟨ContDiffAt.fderiv_right_succ (by exact_mod_cast (hJ p).smooth), fun j hj => by
      rw [norm_iteratedFDeriv_fderiv]
      exact (hJ p).norm_le (j+1) (by omega)⟩
  have hcomp := hQ.comp hd
  rw [max_eq_right hC] at hcomp
  let Ev : (JointRead D →L[ℝ] ℝ) →L[ℝ] JointRead D →L[ℝ] ℝ :=
    ContinuousLinearMap.flip (ContinuousLinearMap.apply ℝ ℝ)
  have hEv : ‖Ev‖ ≤ 1 := by
    simp only [Ev, ContinuousLinearMap.opNorm_flip, ContinuousLinearMap.apply]
    exact ContinuousLinearMap.norm_id_le
  have hv := (hQ.map R).mono (mul_le_mul_of_nonneg_right hR (by linarith))
  refine ((hcomp.bilinear hv Ev).congr (Eventually.of_forall fun q => ?_)).mono ?_
  · exact source_eq_derivative D e α q (jointAction D)
      ((hJ q).smooth.differentiableAt (by simp)) htr
  · dsimp [K]
    rw [pow_succ]
    calc
      _ ≤ 2^r * 1 * (r.factorial * (B * D.strength ^ E) * C^r) *
        ((Fintype.card (RotPlane n) : ℝ) * max 1 P * C) := by gcongr
      _ ≤ _ := by
        nlinarith only [show 0 ≤ 2^r * r.factorial * B * (C^r * C) *
          D.strength ^ E by positivity]

/-- The uncentered source is smooth wherever the two chart readouts are smooth. -/
theorem commonUncentered_smooth_at (D : LiftStepData n L) (e : Sph n)
    (α : LiftLabel (Coarse D) n) (p : D.CommonCoords)
    (hs : 0 < Real.log D.strength) (hsmall : |scale D| * 2 < 1)
    (hgeom : |spinNoise D.strength| * n * radius D < 1)
    (hp : ‖p.1‖ < radius D) (F : JointRead D → ℝ)
    (hF : ContDiff ℝ (⊤ : ENat) F)
    (htrace : ∀ q V, F (ambientConfig q, ambientConfig V) =
      D.chart.action q + D.chart.cost q V) :
    ContDiffAt ℝ (⊤ : ENat) (commonUncentered D e α) p := by
  have hq : ContDiffAt ℝ (⊤ : ENat) (fun q : D.CommonCoords =>
      ambientConfig (D.commonRead e q).1) p :=
    contDiffAt_pi.mpr fun x => commonRead_smooth_at D e hs hsmall hgeom hp x
  have hV : ContDiffAt ℝ (⊤ : ENat) (fun q : D.CommonCoords =>
      ambientConfig (D.chart.outputAt e q.1)) p :=
    contDiffAt_pi.mpr fun j => (LiftInverseSource.output_smooth_at D.chart e
      (LiftInverseSource.outputDomain_of_norm D.chart e hp.le hgeom) j).comp p contDiffAt_fst
  have hQ : ContDiffAt ℝ (⊤ : ENat) (commonAmbient D e) p := hq.prodMk hV
  have hd : ContDiff ℝ (⊤ : ENat) (fderiv ℝ F) := hF.fderiv_right (by simp)
  have hv := (sourceVelocity D α).contDiff.contDiffAt.comp p hQ
  refine ((hd.contDiffAt.comp p hQ).clm_apply hv).congr_of_eventuallyEq
    (Eventually.of_forall fun q => ?_)
  exact source_eq_derivative D e α q F (hF.differentiable (by simp) _ ) htrace

end

end SigmaModel.LiftJointDivergenceProof
