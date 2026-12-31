module

public import YMFlow.M2.Proofs.BypartsP.PhiMeas
import YMFlow.Lib.Graphs.Graphs06
public import YMFlow.Lib.Misc.Misc04
public import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.Misc.Misc20
public import YMFlow.Lib.Resolvent.Resolvent01

/-!
# BypartsP, helper: the `L^p(𝒰)` norm of the left side

For `V ∈ 𝒰`: `|lhs(V)| ≤ Σ_{e'∈T}|Γ(e,e')|(a⟨1_bad⟩ + b + d⟨|∇(H-S)_{e'}|⟩)(V) + Σ_{e'∉T}|Γ(e,e')| c_F`;
then Minkowski in `L^p(P(·|𝒰))` and the bounds of the means.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.BypartsP

open MeasureTheory Metric YMFlow
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ} {D : ℝ}

/-- The mean of the bad event under `P̃_V`. -/
def Xbad (S : EventSetting F m hm1 c₁ χ₀ D) (V : F.Coarse m) : ℝ≥0∞ :=
  F.condAvgNN m hm1 (fun q => S.bad.indicator (fun _ => (1 : ℝ≥0∞)) (q.1, V)) V

/-- The mean of the gradient of the gap under `P̃_V`. -/
def Xgr (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (e : Link (Torus (F.side m))) (V : F.Coarse m) :
    ℝ≥0∞ :=
  F.condAvgNN m hm1 (fun q => ‖lieGrad (fun U => F.energyAt m hm1.prev U - F.S m hm1.prev U) q.1 e‖ₑ) V

theorem measurable_Xbad (hA : CondLaw.PartA N ε K) (hc : LogRadius N c₁)
    (S : EventSetting F m hm1 c₁ χ₀ D) : Measurable (Xbad S) :=
  ((hA F m hm1).2.2.2.1 (fun q => S.bad.indicator (fun _ => (1 : ℝ≥0∞)) (q.1.1, q.2))
    ((measurable_const.indicator (Lib.Misc.measurableSet_bad hc S)).comp
      (measurable_fst.fst.prodMk measurable_snd))).1

theorem measurable_Xgr (hA : CondLaw.PartA N ε K)
    (hG : Continuous fun U => F.energyAt m hm1.prev U - F.S m hm1.prev U)
    (e : Link (Torus (F.side m))) : Measurable (Xgr F m hm1 e) :=
  ((hA F m hm1).2.2.2.1 (fun q => ‖lieGrad (fun U => F.energyAt m hm1.prev U - F.S m hm1.prev U)
    q.1.1 e‖ₑ) (((Lib.Graphs.measurable_lieGrad hG e).enorm).comp measurable_fst.fst)).1

/-- The near majorant integrated: `∫⁻ (a 1_bad + b + d|∇|) = a X_bad + b + d X_gr`. -/
theorem lintegral_major (hA : CondLaw.PartA N ε K) (hc : LogRadius N c₁)
    (hG : Continuous fun U => F.energyAt m hm1.prev U - F.S m hm1.prev U)
    (S : EventSetting F m hm1 c₁ χ₀ D) (V : F.Coarse m) (e' : Link (Torus (F.side m)))
    (a b d : ℝ≥0∞) :
    ∫⁻ p, (a * S.bad.indicator (fun _ => (1 : ℝ≥0∞)) (p.1, V) + b +
        d * ‖lieGrad (fun U => F.energyAt m hm1.prev U - F.S m hm1.prev U) p.1 e'‖ₑ)
        ∂(F.condLaw m hm1 V) = a * Xbad S V + b + d * Xgr F m hm1 e' V := by
  haveI := ((hA F m hm1).2.1 V).1
  have h1 : Measurable fun p : F.Fine m × Ω (F.side (m + 1)) =>
      S.bad.indicator (fun _ => (1 : ℝ≥0∞)) (p.1, V) :=
    (measurable_const.indicator (Lib.Misc.measurableSet_bad hc S)).comp (measurable_fst.prodMk measurable_const)
  have h2 : Measurable fun p : F.Fine m × Ω (F.side (m + 1)) =>
      ‖lieGrad (fun U => F.energyAt m hm1.prev U - F.S m hm1.prev U) p.1 e'‖ₑ :=
    ((Lib.Graphs.measurable_lieGrad hG e').enorm).comp measurable_fst
  rw [lintegral_add_right _ (h2.const_mul d), lintegral_add_right _ measurable_const,
    lintegral_const_mul _ h1, lintegral_const_mul _ h2, lintegral_const, measure_univ, mul_one]
  rfl

/-- **The bound of `‖lhs‖_{p,𝒰}`.** -/
theorem normPU_le (hA : CondLaw.PartA N ε K) (hD : CondLaw.PartD N ε K) (hN : 0 < N)
    (hc : LogRadius N c₁) (hχ : CutoffSpec χ₀) (hL : 0 < Real.log (F.βs m))
    (hG : Continuous fun U => F.energyAt m hm1.prev U - F.S m hm1.prev U)
    (S : EventSetting F m hm1 c₁ χ₀ D) {p : ℝ} (hp : 1 ≤ p) (Kk : Kern)
    (hPD : (stepMatT K.params (F.side (m + 1)) (F.side m) Kk).PosDef)
    (f : Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → ℝ) {Fb : ℝ}
    (hf : Byparts.FunHyp S f Fb)
    (Y : Field (Torus (F.side (m + 1))) (Lie N) → Field (Torus (F.side m)) (Lie N) → ℝ)
    (hYd : ∀ B, ContDiff ℝ 1 (Y B)) (e : FreeT K.b (F.side m))
    (T : Finset (FreeT K.b (F.side m))) {a b d cF xA xB : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hcF : 0 ≤ cF) (hxA : 0 ≤ xA) (hxB : 0 ≤ xB)
    (hnear : ∀ V ∈ S.𝒰, ∀ e' ∈ T,
      ‖∫ p, PsiL S (Lib.Misc.fz K.b f (S.Bfld V)) (Ptil (F := F) Kk (Y (S.Bfld V)) (S.Bfld V) e'.1) e'.1
          (Lib.Misc.Uprime S V p.1) ∂(F.condLaw m hm1 V)‖ₑ ≤
        ∫⁻ p, (ENNReal.ofReal a * S.bad.indicator (fun _ => (1 : ℝ≥0∞)) (p.1, V) + ENNReal.ofReal b +
          ENNReal.ofReal d * ‖lieGrad (fun U => F.energyAt m hm1.prev U - F.S m hm1.prev U) p.1 e'.1‖ₑ)
          ∂(F.condLaw m hm1 V))
    (hfar : ∀ V ∈ S.𝒰, ∀ e' ∉ T,
      ‖∫ p, PsiL S (Lib.Misc.fz K.b f (S.Bfld V)) (Ptil (F := F) Kk (Y (S.Bfld V)) (S.Bfld V) e'.1) e'.1
          (Lib.Misc.Uprime S V p.1) ∂(F.condLaw m hm1 V)‖ₑ ≤ ENNReal.ofReal cF)
    (hJA : Lib.Resolvent.Qp ((F.law (m + 1) hm1).restrict S.𝒰) (F.law (m + 1) hm1 S.𝒰) p (Xbad S) ≤ ENNReal.ofReal xA)
    (hJB : ∀ e' : FreeT K.b (F.side m),
      Lib.Resolvent.Qp ((F.law (m + 1) hm1).restrict S.𝒰) (F.law (m + 1) hm1 S.𝒰) p (Xgr F m hm1 e'.1) ≤
        ENNReal.ofReal xB) :
    normPU (F.law (m + 1) hm1) S.𝒰 p (fun V => ‖S.avg (fun A B => f A B • (A e.1 -
        applyJT (jmapT K.params (F.side (m + 1)) (F.side m) Kk) B e.1)) V -
      ∑ e' : FreeT K.b (F.side m), gammaT K.params (F.side (m + 1)) (F.side m) Kk e.1 e'.1 •
        S.avg (fun A B => coordGrad (fun A' => f A' B) A e'.1 - f A B • coordGrad (Y B) A e'.1) V‖) ≤
      ENNReal.ofReal (∑ e' ∈ T, |gammaT K.params (F.side (m + 1)) (F.side m) Kk e.1 e'.1| *
          (a * xA + b + d * xB) +
        ∑ e' ∈ Tᶜ, |gammaT K.params (F.side (m + 1)) (F.side m) Kk e.1 e'.1| * cF) := by
  classical
  set Γ := gammaT K.params (F.side (m + 1)) (F.side m) Kk
  set μ := (F.law (m + 1) hm1).restrict S.𝒰
  set P𝒰 := F.law (m + 1) hm1 S.𝒰
  have hp0 : 0 < p := by linarith
  have hpos : 0 < (P𝒰).toReal := lt_of_lt_of_le (Real.exp_pos _) S.prob
  have hμ : μ Set.univ = P𝒰 := Measure.restrict_apply_univ _
  have hμ0 : μ Set.univ ≠ 0 := by rw [hμ]; exact (ENNReal.toReal_pos_iff.1 hpos).1.ne'
  have hμt : μ Set.univ ≠ ⊤ := by rw [hμ]; exact (ENNReal.toReal_pos_iff.1 hpos).2.ne
  set w : FreeT K.b (F.side m) → ℝ≥0∞ := fun e' => ENNReal.ofReal |Γ e.1 e'.1|
  set K0 : ℝ≥0∞ := ∑ e' ∈ Tᶜ, w e' * ENNReal.ofReal cF
  -- the pointwise bound
  have hpt : ∀ V ∈ S.𝒰, ‖‖S.avg (fun A B => f A B • (A e.1 -
        applyJT (jmapT K.params (F.side (m + 1)) (F.side m) Kk) B e.1)) V -
      ∑ e' : FreeT K.b (F.side m), Γ e.1 e'.1 •
        S.avg (fun A B => coordGrad (fun A' => f A' B) A e'.1 - f A B • coordGrad (Y B) A e'.1) V‖‖ₑ ≤
      ∑ e' ∈ T, w e' * (ENNReal.ofReal a * Xbad S V + ENNReal.ofReal b +
        ENNReal.ofReal d * Xgr F m hm1 e'.1 V) + K0 := fun V hV => by
    have hl := (lhs_eq S hA hD hN hc hχ hL Kk hPD f Y V (hf.2.1 (S.Bfld V)) (hYd (S.Bfld V)) e).2
    rw [enorm_norm, hl]
    refine (enorm_sum_le _ _).trans ?_
    simp_rw [enorm_smul]
    rw [← Finset.sum_add_sum_compl T]
    refine add_le_add (Finset.sum_le_sum fun e' he' => ?_) (Finset.sum_le_sum fun e' he' => ?_)
    · rw [← lintegral_major hA hc hG S V e'.1]
      refine mul_le_mul' (le_of_eq ?_) (hnear V hV e' he')
      rw [Real.enorm_eq_ofReal_abs]
    · refine mul_le_mul' (le_of_eq ?_) (hfar V hV e' (Finset.mem_compl.1 he'))
      rw [Real.enorm_eq_ofReal_abs]
  -- measurability
  have hmA := (measurable_Xbad hA hc S).aemeasurable (μ := μ)
  have hmB : ∀ e' : FreeT K.b (F.side m), AEMeasurable (Xgr F m hm1 e'.1) μ := fun e' =>
    (measurable_Xgr hA hG e'.1).aemeasurable
  have hmT : ∀ e' ∈ T, AEMeasurable (fun V => w e' * (ENNReal.ofReal a * Xbad S V + ENNReal.ofReal b +
      ENNReal.ofReal d * Xgr F m hm1 e'.1 V)) μ := fun e' _ =>
    ((hmA.const_mul _).add aemeasurable_const |>.add ((hmB e').const_mul _)).const_mul _
  -- the L^p bound
  have h1 : normPU (F.law (m + 1) hm1) S.𝒰 p _ ≤ Lib.Resolvent.Qp μ P𝒰 p (fun V => ∑ e' ∈ T, w e' *
      (ENNReal.ofReal a * Xbad S V + ENNReal.ofReal b + ENNReal.ofReal d * Xgr F m hm1 e'.1 V) + K0) :=
    Lib.Resolvent.Qp_mono μ P𝒰 hp0 ((ae_restrict_mem S.𝒰_meas).mono fun V hV => hpt V hV)
  refine h1.trans ?_
  refine (Lib.Resolvent.Qp_add μ P𝒰 hp (Finset.aemeasurable_fun_sum _ hmT) aemeasurable_const).trans ?_
  rw [← hμ, Lib.Resolvent.Qp_const μ hp0 hμ0 hμt, hμ]
  refine (add_le_add (Lib.Resolvent.Qp_sum μ P𝒰 hp T hmT) le_rfl).trans ?_
  have h2 : ∀ e' ∈ T, Lib.Resolvent.Qp μ P𝒰 p (fun V => w e' * (ENNReal.ofReal a * Xbad S V + ENNReal.ofReal b +
      ENNReal.ofReal d * Xgr F m hm1 e'.1 V)) ≤ w e' * ENNReal.ofReal (a * xA + b + d * xB) := by
    intro e' _
    rw [Lib.Resolvent.Qp_const_mul μ P𝒰 hp0 _ ENNReal.ofReal_ne_top]
    refine mul_le_mul' le_rfl ?_
    refine (Lib.Resolvent.Qp_add μ P𝒰 hp ((hmA.const_mul _).add aemeasurable_const) ((hmB e').const_mul _)).trans ?_
    refine (add_le_add (Lib.Resolvent.Qp_add μ P𝒰 hp (hmA.const_mul _) aemeasurable_const) le_rfl).trans ?_
    rw [Lib.Resolvent.Qp_const_mul μ P𝒰 hp0 _ ENNReal.ofReal_ne_top, Lib.Resolvent.Qp_const_mul μ P𝒰 hp0 _ ENNReal.ofReal_ne_top,
      ← hμ, Lib.Resolvent.Qp_const μ hp0 hμ0 hμt, hμ]
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) hb,
      ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hd]
    gcongr
    exact hJB e'
  refine (add_le_add (Finset.sum_le_sum h2) le_rfl).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ => by positivity)
    (Finset.sum_nonneg fun _ _ => by positivity), ENNReal.ofReal_sum_of_nonneg
    (fun _ _ => by positivity), ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  congr 1
  · refine Finset.sum_congr rfl fun e' _ => ?_
    rw [ENNReal.ofReal_mul (abs_nonneg _)]
  · refine Finset.sum_congr rfl fun e' _ => ?_
    rw [ENNReal.ofReal_mul (abs_nonneg _)]

end YMFlow.M2.Proofs.BypartsP
