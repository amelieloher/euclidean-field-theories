module

public import SigmaModel.Proofs.Pin.GoodPatch.Divergence
public import SigmaModel.Proofs.Pin.GoodPatch.Score
public import SigmaModel.Proofs.Pin.GoodPatch.Chart
public import SigmaModel.Proofs.Pin.GoodPatch.Action
public import SigmaModel.Proofs.Pin.UncutLocal.Proof
public import SigmaModel.Proofs.Lift.Range.Proof
public import SigmaModel.Proofs.Lift.OneRange.Proof
public import SigmaModel.Proofs.Lift.Uncut.Frame
public import SigmaModel.Proofs.Lift.Chart.Scales

/-! PinGoodPatchResidual, L4551–L4557.
The tensor and source are transferred on one common completion; the observation score cancels. -/

public section

open scoped Matrix
namespace SigmaModel

open PinGoodPatch PinGoodPatch.GoodPatch LiftGluingProof Filter

private theorem eventual_good_scales (L : ℕ) :
    ∀ᶠ b : ℝ in atTop, Real.exp 1 < b ∧ 64 ≤ Real.log b ∧
      (L : ℝ) ≤ Real.log b ∧ Real.log b ^ 45 ≤ Real.sqrt b := by
  filter_upwards [eventually_gt_atTop (Real.exp 1),
    Real.tendsto_log_atTop.eventually_ge_atTop (64 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (L : ℝ),
    LiftChartBounds.eventually_clip_small] with b hb hs hL hsmall
  refine ⟨hb, hs, hL, ?_⟩
  have hpos : 0 < Real.sqrt b := Real.sqrt_pos.2 ((Real.exp_pos _).trans hb)
  have hp : Real.log b ^ 45 ≤ Real.log b ^ 60 :=
    pow_le_pow_right₀ (by linarith) (by decide)
  have h' : 2 * Real.log b ^ 60 < Real.sqrt b / 2 := by
    unfold spinNoise at hsmall
    have h'' : 2 * Real.log b ^ 60 / Real.sqrt b < 1 / 2 := by
      convert hsmall using 1
      ring
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      (div_lt_iff₀ hpos).mp h''
  linarith

section Reference

variable {n L : ℕ} [NeZero L] {D : LiftStepData n L} {X : TorusChain} {i : ℕ}

private theorem reference_residual {A : ℕ → ℝ} {F : FormClass}
    (P : GoodPatch D X i) (hreg : D.grid.IsRegular A) (hform : IsForm F D.form)
    (hcov : D.grid.IsCovariance D.form D.covariance)
    (hRange : UncutRangeAtStep P.H) (hOne : OneRangeAtStep D X i)
    (order : ℕ) (hLocal : TensorLocal (D := D) order)
    (ε : ℝ) (hε : 0 ≤ ε)
    (hAux : ∀ (e : Sph n) (S : PinSource (AuxCoarse D) n) (p : D.CommonCoords),
      p ∈ D.commonBox 50 →
      let v := D.commonRead e p
      let U := fun q => D.chart.action q + D.chart.cost q v.2
      let E := fun q => D.pinUncutTensor order q v.2 S
      ∀ x, ‖liftGenerator (pinSource D.uncut v.1 v.2 S - pinDiv U E v.1)
        x (v.1 x)‖ ≤ ε)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (hg : X.LiftGood D.grid D.strength D.nextStrength i (goodBlocks P.H P.x) q V)
    (S : PinSource (X.Grp (i + 1)) n) :
    ‖liftGenerator (pinSource (D.kernel X i) q V S -
      pinDiv (fun r => jointAction D X i r V)
        (fun r => D.pinLocalTensor order X i r V S) q) P.x (q P.x)‖ ≤ ε := by
  classical
  by_cases hS : ∃ S' : PinSource Lattice n, P.SourceSmall S' ∧ P.realSource S' = S
  · obtain ⟨S', hsmall, rfl⟩ := hS
    have hc := P.common_coherent q V (P.weak_good q V hg)
    obtain ⟨p, hp, hread⟩ := common_read_of_coherent D (V P.Y) (P.Q q V) (P.W V)
      P.strength.le hc.1 hc.2.1 (fun x => (P.central_parent_bound q V hg x).trans
        (by simpa using P.H.pow_mono 1 50 (by decide)))
    have he := hAux (V P.Y) (P.auxSource S') p hp (P.H.A.proj P.v₀)
    dsimp only at he
    rw [hread] at he
    have hspin : P.Q q V (P.H.A.proj P.v₀) = q P.x := by
      have h := P.H.readInput P.Y q V P.v₀
        (P.offset_small.trans (P.H.pow_mul_le 4 (by linarith [P.H.log]) 18))
      change P.Q q V (P.H.A.proj P.v₀) = q (P.realSite P.v₀) at h
      exact h.trans (congrArg q (show P.realSite P.v₀ = P.x from root_site P.H P.x))
    have hgen : liftGenerator (pinSource (D.kernel X i) q V (P.realSource S') -
        pinDiv (fun r => jointAction D X i r V)
          (fun r => D.pinLocalTensor order X i r V (P.realSource S')) q) P.x =
        liftGenerator (pinSource D.uncut (P.Q q V) (P.W V) (P.auxSource S') -
          pinDiv (fun u => D.chart.action u + D.chart.cost u (P.W V))
            (fun r => D.pinUncutTensor order r (P.W V) (P.auxSource S')) (P.Q q V))
          (P.H.A.proj P.v₀) := by
      unfold liftGenerator
      apply Finset.sum_congr rfl
      intro τ _
      have h₁ := P.source_glue hreg hform hcov hRange hOne q V hg S' hsmall τ
      have h₂ := P.divergence_glue hreg hform order hLocal q V hg S' hsmall τ
      exact congrArg (fun z : ℝ => z • Bg.planeGenerator τ)
        (congrArg₂ (fun a b : ℝ => a-b) h₁ h₂)
    rw [hgen, ← hspin]
    exact he
  · have he : liftGenerator (pinSource (D.kernel X i) q V S -
        pinDiv (fun r => jointAction D X i r V)
          (fun r => D.pinLocalTensor order X i r V S) q) P.x = 0 := by
      unfold liftGenerator
      apply Finset.sum_eq_zero
      intro τ _
      have h₁ := P.source_far hOne q V S hS τ
      have h₂ := P.divergence_far order hLocal q V hg S hS τ (fun r => jointAction D X i r V)
      have h : (pinSource (D.kernel X i) q V S -
          pinDiv (fun r => jointAction D X i r V)
            (fun r => D.pinLocalTensor order X i r V S) q) (P.x, τ) = 0 := by
        rw [Pi.sub_apply, h₁, h₂, sub_self]
      rw [h]
      exact zero_smul ℝ (Bg.planeGenerator τ)
    rw [he, _root_.zero_apply, norm_zero]
    exact hε

end Reference

/-- Good-patch residual estimate with the uncut tensor residual as the open input. -/
theorem PinGoodPatchResidual.proof_of (hResidual : PinTensorResidual.Stmt) :
    PinGoodPatchResidual.Stmt := by
  classical
  intro n L _ hn hL φ A F σpoly Bpoly d c C hσ hB hc hcC a ha
  obtain ⟨J₀, J'₀, hRes⟩ :=
    hResidual n L hn hL φ A F σpoly Bpoly d c C hσ hB hc hcC a ha
  refine ⟨J₀, J'₀, ?_⟩
  intro J hJ J' hJ' Cjet
  obtain ⟨K, b₁, hK, hb₁, hRes⟩ := hRes J hJ J' hJ' Cjet
  obtain ⟨b₂, hb₂, hTensor⟩ :=
    PinUncutLocal.proof n L hn hL φ A F σpoly Bpoly d c C hB hc hcC J J' Cjet
  obtain ⟨b₃, hb₃, hRange⟩ :=
    LiftUncutRange.proof n hn L hL φ A F σpoly Bpoly d Cjet J
  obtain ⟨b₄, hb₄, hOne⟩ :=
    LiftOneRange.proof n hn L hL φ A F σpoly Bpoly d Cjet J
  obtain ⟨b₅, hScale⟩ := eventually_atTop.mp (eventual_good_scales L)
  let b₀ := max b₁ (max b₂ (max b₃ (max b₄ b₅)))
  let N := (Fintype.card (Bg.RotPlane n) : ℝ)^2
  let Kerror := max K N
  refine ⟨Kerror, b₀, hK.trans_le (le_max_left _ _),
    hb₁.trans_le (le_max_left _ _), ?_⟩
  intro D hb hOrder hUpper hLocal hSpec X i hPeriod hNext hNext'
  have h₁ : b₁ ≤ D.strength := (le_max_left _ _).trans hb
  have h₂ : b₂ ≤ D.strength := (le_max_left _ _).trans ((le_max_right _ _).trans hb)
  have h₃ : b₃ ≤ D.strength := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hb))
  have h₄ : b₄ ≤ D.strength := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hb)))
  have h₅ : b₅ ≤ D.strength := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hb)))
  obtain ⟨hbig, hs, hside, hscale⟩ := hScale D.strength h₅
  have hPos := LiftUncutSmoothProof.raw_cov_posDef D c C hc hcC hUpper hSpec
  have hR := hRange D h₃ hOrder hLocal hPos
  have hO := hOne D h₄ hOrder hLocal hPos X i hPeriod
  have hT := hTensor D h₂ hOrder hUpper hLocal hSpec
  have hAux := hRes D h₁ hOrder hUpper hLocal hSpec
  let H : PatchContext D X i :=
    ⟨hLocal.2.1.lawful, by rw [hLocal.1]; rfl, hPeriod.1,
      aux_coarse D φ hLocal.1, hPeriod.2, by linarith, hside⟩
  dsimp only
  intro q V x hg U hU S
  let P : GoodPatch D X i := ⟨H, hs, x, hn, hbig, hNext, hscale⟩
  have hbpos : 0 < D.strength := P.strength_pos
  have hnoise : 0 ≤ spinNoise D.strength * D.strength ^ (-a - 3) := by
    unfold spinNoise
    positivity
  have hRef := reference_residual P hLocal.2.1 hLocal.2.2.1 hLocal.2.2.2.1 hR hO J'
    (fun S x y => (hT S).2 x y)
    (K * spinNoise D.strength * D.strength ^ (-a - 3))
    (by rw [mul_assoc]; exact mul_nonneg hK.le hnoise) hAux q V hg S
  have hA := folded_action_smooth D X i hLocal.2.2.1 hLocal.2.2.2.2.1
    hLocal.2.2.2.2.2.2.1 (by linarith) (by
      exact (Real.one_le_exp (by norm_num : 0 ≤ (1 : ℝ))).trans hbig.le)
  have hB' := cost_smooth D X i A (by omega) hLocal.2.1 P.strength_pos hPeriod.1 V
  let T := fun r => D.pinLocalTensor J' X i r V S
  let U₀ := spinActionFold (X.per i) D.localAction
  let B := fun r => -Real.log (X.locTransition (fun _ => D.grid) (fun _ => D.strength) i r V)
  let Z := pinSource (D.kernel X i) q V S
  have h := residual_change U U₀ B hU hA hB' T Z q x
  change ‖liftGenerator (Z - pinDiv (fun r => U r + B r) T q) x (q x)‖ ≤ _
  refine h.trans ((add_le_add_left hRef _).trans ?_)
  have hsum : 0 ≤ ∑ y, ‖pinBlock (T q) y x‖ *
      ‖liftAtSite (fun u => liftBasisDeriv u (fun r => U r - U₀ r) q) y‖ :=
    Finset.sum_nonneg fun _ _ => by positivity
  calc
    _ ≤ Kerror * (spinNoise D.strength * D.strength ^ (-a - 3)) +
        Kerror * ∑ y, ‖pinBlock (T q) y x‖ *
          ‖liftAtSite (fun u => liftBasisDeriv u (fun r => U r - U₀ r) q) y‖ := by
      rw [mul_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left K N) hnoise)
        (mul_le_mul_of_nonneg_right (le_max_right K N) hsum)
    _ = _ := by
      change _ = Kerror * (spinNoise D.strength * D.strength ^ (-a - 3) +
        ∑ y, ‖pinBlock (T q) y x‖ *
          ‖liftAtSite (fun u => liftBasisDeriv u (fun r => U r - U₀ r) q) y‖)
      rw [mul_add]

end SigmaModel
