module

public import SigmaModel.Proofs.Lift.Uncut.ActionJets
public import SigmaModel.Proofs.Lift.Uncut.Prediction
public import SigmaModel.Proofs.Lift.Uncut.WideChart
public import SigmaModel.Proofs.Lift.UncutEquivariance.ScoreDerivative

/-! The centered joint divergence has all finite jets with a uniform polynomial
strength exponent, L3888, L4005–L4006 and L4016 (LiftUncutSmooth). -/

public section

namespace SigmaModel.LiftUncutSmoothProof

open Bg LiftFlatScore Filter
open LiftUncut (basis_deriv jointDiv_const pred)
open scoped Matrix

noncomputable section

variable {n L : ℕ} [NeZero L]

abbrev JointRead (D : LiftStepData n L) := (Fine D → Amb n) × (Coarse D → Amb n)

@[expose] def commonAmbient (D : LiftStepData n L) (e : Sph n) (p : D.CommonCoords) : JointRead D :=
  (ambientConfig (D.commonRead e p).1, ambientConfig (D.commonRead e p).2)

/-- The joint clipped spin readout has uniformly bounded jets, also on the
enlarged output parameter box. -/
theorem joint_read_jet (n r : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧
      ∀ (L : ℕ) [NeZero L] (D : LiftStepData n L), ChartReady D →
      ∀ (e : Sph n) (p : D.CommonCoords), ‖p.1‖ ≤ radius D →
        LiftFlatScore.JetAt r (commonAmbient D e) p A := by
  obtain ⟨A, hA, hread⟩ := wide_read_jets n r
  obtain ⟨B, hB, hparent⟩ := parent_data n r
  refine ⟨max A B, hA.trans (le_max_left _ _), ?_⟩
  intro L _ D hb e p hp
  have hq := SpinAuxPotential.jet_pi (zero_le_one.trans hA)
    (fun x => (hread L D hb e p hp x).2)
  have hV := SpinAuxPotential.jet_pi (zero_le_one.trans hB)
    (fun j => ((hparent L D hb e p hp).2 j).2.1)
  exact hq.pair hV

private theorem basis_left_at {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    (a : LiftLabel X n) (S : Config X n → Config Y n → ℝ)
    (f : (X → Amb n) × (Y → Amb n) → ℝ)
    (q : Config X n) (V : Config Y n)
    (hf : DifferentiableAt ℝ f (ambientConfig q, ambientConfig V))
    (htrace : ∀ q V, f (ambientConfig q, ambientConfig V) = S q V) :
    liftBasisDeriv a (fun v => S v V) q =
      fderiv ℝ f (ambientConfig q, ambientConfig V)
        (siteGenerator a.1 (planeGenerator a.2) (ambientConfig q), 0) := by
  classical
  let g := fun v : X → Amb n => f (v, ambientConfig V)
  let I := ContinuousLinearMap.inl ℝ (X → Amb n) (Y → Amb n)
  have hI : HasFDerivAt (fun v : X → Amb n => (v, ambientConfig V)) I (ambientConfig q) := by
    exact (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
  have hd : HasFDerivAt g (fderiv ℝ f (ambientConfig q, ambientConfig V) ∘SL I)
      (ambientConfig q) := hf.hasFDerivAt.comp (ambientConfig q) hI
  rw [basis_deriv a _ g q hd.differentiableAt (fun v => htrace v V), hd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, I, ContinuousLinearMap.inl_apply]
  apply congrArg (fun z : X → Amb n => fderiv ℝ f (ambientConfig q, ambientConfig V) (z, 0))
  funext x
  by_cases hx : x = a.1 <;> simp [siteGenerator, hx, ambientConfig]

private theorem basis_right_at {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
    (a : LiftLabel Y n) (S : Config X n → Config Y n → ℝ)
    (f : (X → Amb n) × (Y → Amb n) → ℝ)
    (q : Config X n) (V : Config Y n)
    (hf : DifferentiableAt ℝ f (ambientConfig q, ambientConfig V))
    (htrace : ∀ q V, f (ambientConfig q, ambientConfig V) = S q V) :
    liftBasisDeriv a (S q) V =
      fderiv ℝ f (ambientConfig q, ambientConfig V)
        (0, siteGenerator a.1 (planeGenerator a.2) (ambientConfig V)) := by
  classical
  let g := fun v : Y → Amb n => f (ambientConfig q, v)
  let I := ContinuousLinearMap.inr ℝ (X → Amb n) (Y → Amb n)
  have hI : HasFDerivAt (fun v : Y → Amb n => (ambientConfig q, v)) I (ambientConfig V) := by
    exact (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  have hd : HasFDerivAt g (fderiv ℝ f (ambientConfig q, ambientConfig V) ∘SL I)
      (ambientConfig V) := hf.hasFDerivAt.comp (ambientConfig V) hI
  rw [basis_deriv a _ g V hd.differentiableAt (fun v => htrace q v), hd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, I, ContinuousLinearMap.inr_apply]
  apply congrArg (fun z : Y → Amb n => fderiv ℝ f (ambientConfig q, ambientConfig V) (0, z))
  funext x
  by_cases hx : x = a.1 <;> simp [siteGenerator, hx, ambientConfig]

private theorem site_generator_norm {X : Type} [Fintype X] [DecidableEq X]
    (a : LiftLabel X n) : ‖siteGenerator a.1 (planeGenerator a.2)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => ?_
  change ‖(Pi.single a.1 (planeGenerator a.2 (p a.1)) : X → Amb n)‖ ≤ 1 * ‖p‖
  rw [Pi.norm_single, one_mul]
  exact ((planeGenerator a.2).le_opNorm _).trans
    (by
      simpa only [one_mul] using (mul_le_mul (LiftGrowth.plane_unit a.2).2
        (norm_le_pi_norm p a.1) (norm_nonneg _) zero_le_one))

private theorem derivative_read_jet {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {r : ℕ} {p : E}
    {Q : E → H} {f : H → ℝ} {A B : ℝ} (hA : 1 ≤ A)
    (hQ : LiftFlatScore.JetAt r Q p A) (hf : LiftFlatScore.JetAt (r+1) f (Q p) B)
    (R : H →L[ℝ] H) (hR : ‖R‖ ≤ 1) :
    LiftFlatScore.JetAt r (fun y => fderiv ℝ f (Q y) (R (Q y))) p
      (2^r * r.factorial * B * A^(r+1)) := by
  have hfd : LiftFlatScore.JetAt r (fderiv ℝ f) (Q p) B :=
    ⟨ContDiffAt.fderiv_right_succ (by exact_mod_cast hf.smooth), fun j hj => by
      rw [norm_iteratedFDeriv_fderiv]
      exact hf.norm_le (j+1) (by omega)⟩
  have hh := hQ.comp hfd
  rw [max_eq_right hA] at hh
  have hv := (hQ.map R).mono (mul_le_of_le_one_left hQ.nonneg hR)
  let ev : (H →L[ℝ] ℝ) →L[ℝ] H →L[ℝ] ℝ :=
    ContinuousLinearMap.flip (ContinuousLinearMap.apply ℝ ℝ)
  have hev : ‖ev‖ ≤ 1 := by
    simp only [ev, ContinuousLinearMap.opNorm_flip, ContinuousLinearMap.apply]
    exact ContinuousLinearMap.norm_id_le
  refine (hh.bilinear hv ev).mono ?_
  calc
    _ ≤ 2^r * 1 * (r.factorial * B * A^r) * A := by
      gcongr
      exact hh.nonneg
    _ = _ := by rw [pow_succ]; ring

private theorem left_source_jet (D : LiftStepData n L) (e : Sph n)
    (p : D.CommonCoords) (a : LiftLabel (Fine D) n) {r : ℕ} {A B : ℝ} (hA : 1 ≤ A)
    (hQ : LiftFlatScore.JetAt r (commonAmbient D e) p A)
    (hF : ∀ q V, LiftFlatScore.JetAt (r+1) (jointAction D) (ambientConfig q, ambientConfig V) B)
    (htrace : ∀ q V, jointAction D (ambientConfig q, ambientConfig V) =
      D.chart.action q + D.chart.cost q V) :
    LiftFlatScore.JetAt r (fun u => liftBasisDeriv a
      (fun q => D.chart.action q + D.chart.cost q (D.commonRead e u).2)
      (D.commonRead e u).1) p (2^r * r.factorial * B * A^(r+1)) := by
  classical
  let R := (ContinuousLinearMap.inl ℝ (Fine D → Amb n) (Coarse D → Amb n)).comp
    ((siteGenerator a.1 (planeGenerator a.2)).comp
      (ContinuousLinearMap.fst ℝ (Fine D → Amb n) (Coarse D → Amb n)))
  have hR : ‖R‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    change max ‖siteGenerator a.1 (planeGenerator a.2) v.1‖ ‖(0 : Coarse D → Amb n)‖ ≤ _
    rw [norm_zero, max_eq_left (norm_nonneg _), one_mul, Prod.norm_def]
    exact ((siteGenerator a.1 (planeGenerator a.2)).le_opNorm _).trans
      (by
        simpa only [one_mul] using (mul_le_mul (site_generator_norm a)
          (le_max_left ‖v.1‖ ‖v.2‖) (norm_nonneg _) zero_le_one))
  have hFp : LiftFlatScore.JetAt (r+1) (jointAction D) (commonAmbient D e p) B :=
    hF (D.commonRead e p).1 (D.commonRead e p).2
  have hh := derivative_read_jet (f := jointAction D) hA hQ hFp R hR
  refine hh.congr (Eventually.of_forall fun u => ?_)
  have hFu := hF (D.commonRead e u).1 (D.commonRead e u).2
  exact basis_left_at a _ (jointAction D) _ _
    (hFu.smooth.differentiableAt (by simp)) htrace

private theorem right_source_jet (D : LiftStepData n L) (e : Sph n)
    (p : D.CommonCoords) (a : LiftLabel (Coarse D) n) {r : ℕ} {A B : ℝ} (hA : 1 ≤ A)
    (hQ : LiftFlatScore.JetAt r (commonAmbient D e) p A)
    (hF : ∀ q V, LiftFlatScore.JetAt (r+1) (jointAction D) (ambientConfig q, ambientConfig V) B)
    (htrace : ∀ q V, jointAction D (ambientConfig q, ambientConfig V) =
      D.chart.action q + D.chart.cost q V) :
    LiftFlatScore.JetAt r (fun u => liftBasisDeriv a
      (fun V => D.chart.action (D.commonRead e u).1 + D.chart.cost (D.commonRead e u).1 V)
      (D.commonRead e u).2) p (2^r * r.factorial * B * A^(r+1)) := by
  classical
  let R := (ContinuousLinearMap.inr ℝ (Fine D → Amb n) (Coarse D → Amb n)).comp
    ((siteGenerator a.1 (planeGenerator a.2)).comp
      (ContinuousLinearMap.snd ℝ (Fine D → Amb n) (Coarse D → Amb n)))
  have hR : ‖R‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    change max ‖(0 : Fine D → Amb n)‖ ‖siteGenerator a.1 (planeGenerator a.2) v.2‖ ≤ _
    rw [norm_zero, max_eq_right (norm_nonneg _), one_mul, Prod.norm_def]
    exact ((siteGenerator a.1 (planeGenerator a.2)).le_opNorm _).trans
      (by
        simpa only [one_mul] using (mul_le_mul (site_generator_norm a)
          (le_max_right ‖v.1‖ ‖v.2‖) (norm_nonneg _) zero_le_one))
  have hFp : LiftFlatScore.JetAt (r+1) (jointAction D) (commonAmbient D e p) B :=
    hF (D.commonRead e p).1 (D.commonRead e p).2
  have hh := derivative_read_jet (f := jointAction D) hA hQ hFp R hR
  refine hh.congr (Eventually.of_forall fun u => ?_)
  have hFu := hF (D.commonRead e u).1 (D.commonRead e u).2
  exact basis_right_at a _ (jointAction D) _ _
    (hFu.smooth.differentiableAt (by simp)) htrace

/-- Source after centering at zero in common coordinates. -/
@[expose] def commonSource (D : LiftStepData n L) (e : Sph n) (α : LiftLabel (Coarse D) n)
    (p : D.CommonCoords) : ℝ :=
  let V := D.chart.outputAt e p.1
  D.uncutSource V α (D.chart.commonFrame e V *ᵥ p.2) - D.uncutSource V α 0

private theorem uncentered_source_jet (D : LiftStepData n L) (e : Sph n)
    (p : D.CommonCoords) (α : LiftLabel (Coarse D) n) {r : ℕ} {A B P : ℝ} (hA : 1 ≤ A)
    (hP : 0 ≤ P) (hQ : LiftFlatScore.JetAt r (commonAmbient D e) p A)
    (hF : ∀ q V, LiftFlatScore.JetAt (r+1) (jointAction D) (ambientConfig q, ambientConfig V) B)
    (htrace : ∀ q V, jointAction D (ambientConfig q, ambientConfig V) =
      D.chart.action q + D.chart.cost q V) (hpred : ∀ x Y, ‖pred D x Y‖ ≤ P) :
    LiftFlatScore.JetAt r (fun u => D.uncutSource (D.chart.outputAt e u.1) α
      (D.chart.commonFrame e (D.chart.outputAt e u.1) *ᵥ u.2)) p
      (((Fintype.card (LiftLabel (Fine D) n) : ℝ) * P + 1) *
        (2^r * r.factorial * B * A^(r+1))) := by
  classical
  let F := fun q V => D.chart.action q + D.chart.cost q V
  let U := liftPlaneKernel (n := n) (pred D)
  have hEq (u : D.CommonCoords) :
      D.uncutSource (D.chart.outputAt e u.1) α
        (D.chart.commonFrame e (D.chart.outputAt e u.1) *ᵥ u.2) =
      (∑ a, U a α * liftBasisDeriv a (fun q => F q (D.commonRead e u).2)
        (D.commonRead e u).1) +
        liftBasisDeriv α (F (D.commonRead e u).1) (D.commonRead e u).2 := by
    change liftJointDiv F (fun _ _ => U) (Pi.single α 1)
      (D.commonRead e u).1 (D.commonRead e u).2 = _
    rw [jointDiv_const, Matrix.mulVec_single_one]
    simp [U, Matrix.col_apply, Pi.single_apply]
  let J := 2^r * r.factorial * B * A^(r+1)
  have hJ : 0 ≤ J := (right_source_jet D e p α hA hQ hF htrace).nonneg
  have hU (a : LiftLabel (Fine D) n) : ‖U a α‖ ≤ P := by
    by_cases h : a.2 = α.2
    · simpa [U, liftPlaneKernel, h] using hpred a.1 α.1
    · simpa [U, liftPlaneKernel, h] using hP
  have hj (a : LiftLabel (Fine D) n) :=
    ((left_source_jet D e p a hA hQ hF htrace).smul (U a α)).mono
      (mul_le_mul_of_nonneg_right (hU a) hJ)
  have hsum := (LiftFlatScore.JetAt.sum Finset.univ fun a _ => hj a).add
    (right_source_jet D e p α hA hQ hF htrace)
  refine (hsum.congr (Eventually.of_forall hEq)).mono ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring_nf
  exact le_rfl

/-- All fixed orders of the centered source have polynomial strength bounds,
uniform over the unrestricted input coordinates. -/
theorem commonSource_jets (n L r : ℕ) [NeZero L] (hn : 3 ≤ n)
    (φ : ℝ → ℝ) (A : ℕ → ℝ) (F : FormClass) (σpoly : ℕ → ℕ → ℝ)
    (Bpoly : ℝ) (d : ℕ → ℕ) :
    ∃ E : ℕ, ∀ Cjet : ℕ → ℝ, ∃ K : ℝ, 0 < K ∧
      ∀ (D : LiftStepData n L), ChartReady D → D.IsLocal φ A F σpoly Bpoly d Cjet →
      ∀ e (α : LiftLabel (Coarse D) n) (p : D.CommonCoords), ‖p.1‖ ≤ radius D →
        LiftFlatScore.JetAt r (commonSource D e α) p (K * D.strength ^ E) := by
  obtain ⟨C, hC, hread⟩ := joint_read_jet n r
  obtain ⟨P, hP, hp⟩ := prediction_row_bound A F L
  obtain ⟨eF, hF⟩ := jointAction_jets n L (r+1) hn φ A F σpoly Bpoly d
  refine ⟨80 + eF, fun Cjet => ?_⟩
  obtain ⟨B, hB, haction⟩ := hF Cjet
  let K := 2 * (4*(L : ℝ)^2*(Fintype.card (RotPlane n) : ℝ)*P + 1) *
    (2^r * r.factorial * B * C^(r+1))
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  intro D hb hl e α p hp'
  have hlog := hb.log_ge
  have hs := hb.hs
  have hb' := hb.hb
  have htr := jointAction_trace D hn hl.2.1 hl.2.2.1 (by linarith)
  have hgrid : D.grid.side = L := by rw [hl.1]; rfl
  have hpred x Y : ‖pred D x Y‖ ≤ P :=
    (Finset.single_le_sum (fun Z _ => norm_nonneg (pred D x Z)) (Finset.mem_univ Y)).trans
      (hp n D hl.2.1 hgrid hl.2.2.1 hl.2.2.2.1 x)
  have hjet := haction D hb' hs hl
  have hU (q : D.CommonCoords) (hq : ‖q.1‖ ≤ radius D) :=
    uncentered_source_jet D e q α hC hP.le
      (hread L D hb e q hq) hjet htr hpred
  let R : D.CommonCoords →L[ℝ] D.CommonCoords :=
    (ContinuousLinearMap.inl ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)
  have hR : ‖R‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    change max ‖v.1‖ ‖(0 : LiftChart.Coord (Fine D) n → ℝ)‖ ≤ 1 * ‖v‖
    rw [one_mul, norm_zero, max_eq_left (norm_nonneg _)]
    exact le_max_left _ _
  have h0 := LiftFlatScore.JetAt.affine R 0 (x := p)
    (by simpa [R] using hU (p.1,0) hp')
  rw [max_eq_left hR, one_pow, mul_one] at h0
  have hh := (hU p hp').sub h0
  refine (hh.congr (Eventually.of_forall fun u => ?_)).mono ?_
  · simp [commonSource, R, Matrix.mulVec_zero]
  · have hcard := sites_card_bound L hs
    have hlog' : Real.log D.strength ≤ D.strength := by
      linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hb')]
    have hcard' := hcard.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (zero_le_one.trans hs) hlog' 80) (by positivity))
    rw [Fintype.card_prod, Nat.cast_mul]
    dsimp [K]
    have hN : 1 ≤ D.strength ^ 80 := one_le_pow₀ hb'
    calc
      _ ≤ 2 * ((4*(L : ℝ)^2*D.strength^80*(Fintype.card (RotPlane n) : ℝ)*P + 1) *
          (2^r * r.factorial * (B*D.strength^eF) * C^(r+1))) := by
        nlinarith [mul_le_mul_of_nonneg_right
          (add_le_add_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hcard' (by positivity)) hP.le) 1)
          (show 0 ≤ 2^r * r.factorial * (B*D.strength^eF) * C^(r+1) by positivity)]
      _ ≤ 2 * ((4*(L : ℝ)^2*D.strength^80*(Fintype.card (RotPlane n) : ℝ)*P +
          D.strength^80) * (2^r * r.factorial * (B*D.strength^eF) * C^(r+1))) := by gcongr
      _ = _ := by rw [pow_add]; ring

end

end SigmaModel.LiftUncutSmoothProof




