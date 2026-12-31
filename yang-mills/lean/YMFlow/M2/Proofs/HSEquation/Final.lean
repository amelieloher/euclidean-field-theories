module

public import YMFlow.M2.Proofs.HSEquation.Integ
public import Mathlib.MeasureTheory.Integral.MeanInequalities
import YMFlow.Lib.Misc.Misc09
import YMFlow.Lib.Resolvent.Resolvent01

/-!
# HSEquation, helper: the bound at one setting

At a setting with `Hyp`: for `V ∈ 𝒰`, `|Φ(V)| ≤ Σ_{e near} Σ_a |lhs_{e,a}(V)| + M_far` with `lhs_{e,a}` the vector of
(e.byparts) for `h_{e,a}` and `M_far ≥ Σ_{e far} dim · G₀F_e K`; then by Minkowski
`‖Φ‖_{p,𝒰} ≤ Σ_{e near} Σ_a ‖lhs_{e,a}‖_{p,𝒰} + M_far`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.HSEquation

open MeasureTheory YMFlow
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ} {D : ℝ}
variable {S : EventSetting F m hm1 c₁ χ₀ D} {Γ : Link (Torus (F.side m)) → Link (Torus (F.side m)) → ℝ}
  {J : Link (Torus (F.side m)) → Link (Torus (F.side (m + 1))) → ℝ} {f G P : FF N (F.side m) (F.side (m + 1)) ℝ}
  {Ef : Field (Torus (F.side (m + 1))) (Lie N) → ℝ} {G₀ CΓ CJ MP : ℝ}

/-- The vector of (e.byparts) for `h_{e,a}`. -/
def lhsV (S : EventSetting F m hm1 c₁ χ₀ D) (Γ : Link (Torus (F.side m)) → Link (Torus (F.side m)) → ℝ)
    (J : Link (Torus (F.side m)) → Link (Torus (F.side (m + 1))) → ℝ) (f G P : FF N (F.side m) (F.side (m + 1)) ℝ)
    (e : FreeT K.b (F.side m)) (a : LieIdx N) (V : Field (Torus (F.side (m + 1))) (SU N)) : Lie N :=
  S.avg (g1p Γ J f G e.1 a) V - ∑ e' : FreeT K.b (F.side m), Γ e.1 e'.1 • S.avg (g2p Γ J f G P e.1 a e') V

/-- `Φ(V)`. -/
def PhiV (S : EventSetting F m hm1 c₁ χ₀ D) (Γ : Link (Torus (F.side m)) → Link (Torus (F.side m)) → ℝ)
    (J : Link (Torus (F.side m)) → Link (Torus (F.side (m + 1))) → ℝ) (f G P : FF N (F.side m) (F.side (m + 1)) ℝ)
    (Ef : Field (Torus (F.side (m + 1))) (Lie N) → ℝ) (V : Field (Torus (F.side (m + 1))) (SU N)) : ℝ :=
  S.avg (fun A B => G A B * (f A B - Ef B)) V - S.avg (MG Γ J G f) V +
    S.avg (fun A B => G A B * MG Γ J (fun A' _ => P A' B) f A B) V

namespace Hyp

variable (h : Hyp S Γ J f G P Ef G₀ CΓ CJ MP) (hN : 0 < N) (hc : LogRadius N c₁) (hχ : CutoffSpec χ₀)
  (hL1 : 1 ≤ Real.log (F.βs m))
include h hN hc hχ hL1

omit hN hc hχ in
theorem far_nonneg (q : FreeT K.b (F.side m) → Prop) [DecidablePred q] {Mfar : ℝ}
    (hfar : ∑ e ∈ Finset.univ.filter (fun e => ¬ q e), Fintype.card (LieIdx N) *
      (G₀ * h.Fe e.1 * (2 * Real.log (F.βs m) ^ (2 * D + 7) * (1 + CJ) + CΓ * (2 + MP))) ≤ Mfar) :
    0 ≤ Mfar := by
  refine (Finset.sum_nonneg fun e _ => ?_).trans hfar
  have := h.Fe_nonneg e.1
  have := h.G₀_nonneg
  have := h.MP0
  have hρ : 0 ≤ 2 * Real.log (F.βs m) ^ (2 * D + 7) := by
    have : (0 : ℝ) ≤ Real.log (F.βs m) := by linarith
    positivity
  have hCJ : 0 ≤ CJ := (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans (h.Js (Classical.arbitrary _))
  have hCΓ : 0 ≤ CΓ := (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans (h.Γs e)
  positivity

/-- **The pointwise bound of `Φ(V)`.** -/
theorem abs_Phi_le (q : FreeT K.b (F.side m) → Prop) [DecidablePred q] {Mfar : ℝ}
    (hfar : ∑ e ∈ Finset.univ.filter (fun e => ¬ q e), Fintype.card (LieIdx N) *
      (G₀ * h.Fe e.1 * (2 * Real.log (F.βs m) ^ (2 * D + 7) * (1 + CJ) + CΓ * (2 + MP))) ≤ Mfar)
    (V : Field (Torus (F.side (m + 1))) (SU N))
    (hn1 : ∀ e : FreeT K.b (F.side m), q e → ∀ a, M2.AvgIntegrable S (g1p Γ J f G e.1 a) V)
    (hn2 : ∀ e : FreeT K.b (F.side m), q e → ∀ a e', M2.AvgIntegrable S (g2p Γ J f G P e.1 a e') V) :
    |PhiV S Γ J f G P Ef V| ≤
      (∑ e ∈ Finset.univ.filter q, ∑ a, ‖lhsV S Γ J f G P e a V‖) + Mfar := by
  have hM := h.far_nonneg hL1 q hfar
  unfold PhiV
  rw [avg_decomp hN hc S h.tree h.tree' Ef h.funG.2.1 h.fbc h.ident V q (h.avgInt1 hN hc hχ hL1 V)
    (h.avgInt2 hN hc hχ hL1 V) (h.avgInt3 hN hc hχ hL1 V) hn1 hn2]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    exact Lib.Misc.abs_inner_basis_le a _
  · exact abs_avg_le hN hc hχ S hL1 _ hM (fun A B hb => (h.bd_far _ hb).trans hfar) V

/-- **The `L^p(𝒰)` bound at one setting.** -/
theorem normPU_Phi_le (q : FreeT K.b (F.side m) → Prop) [DecidablePred q] {Mfar : ℝ}
    (hfar : ∑ e ∈ Finset.univ.filter (fun e => ¬ q e), Fintype.card (LieIdx N) *
      (G₀ * h.Fe e.1 * (2 * Real.log (F.βs m) ^ (2 * D + 7) * (1 + CJ) + CΓ * (2 + MP))) ≤ Mfar)
    {p : ℝ} (hp : 1 ≤ p) (hU0 : F.law (m + 1) hm1 S.𝒰 ≠ 0) (hU1 : F.law (m + 1) hm1 S.𝒰 ≠ ⊤)
    (hn : ∀ e : FreeT K.b (F.side m), q e → ∀ a,
      (∀ V ∈ S.𝒰, M2.AvgIntegrable S (g1p Γ J f G e.1 a) V ∧
        ∀ e', M2.AvgIntegrable S (g2p Γ J f G P e.1 a e') V) ∧
      AEMeasurable (fun V => ‖lhsV S Γ J f G P e a V‖) ((F.law (m + 1) hm1).restrict S.𝒰))
    (Mn : FreeT K.b (F.side m) → ℝ) (hMn : ∀ e, 0 ≤ Mn e)
    (hnb : ∀ e : FreeT K.b (F.side m), q e → ∀ a,
      normPU (F.law (m + 1) hm1) S.𝒰 p (fun V => ‖lhsV S Γ J f G P e a V‖) ≤ ENNReal.ofReal (Mn e)) :
    normPU (F.law (m + 1) hm1) S.𝒰 p (PhiV S Γ J f G P Ef) ≤
      ENNReal.ofReal ((∑ e ∈ Finset.univ.filter q, Fintype.card (LieIdx N) * Mn e) + Mfar) := by
  set μ := (F.law (m + 1) hm1).restrict S.𝒰
  set c := F.law (m + 1) hm1 S.𝒰
  set T := Finset.univ.filter q
  set Z : FreeT K.b (F.side m) → LieIdx N → Field (Torus (F.side (m + 1))) (SU N) → ℝ≥0∞ :=
    fun e a V => ‖‖lhsV S Γ J f G P e a V‖‖ₑ
  have hp0 : 0 < p := by linarith
  have hM := h.far_nonneg hL1 q hfar
  have hZm : ∀ e ∈ T, ∀ a ∈ (Finset.univ : Finset (LieIdx N)), AEMeasurable (Z e a) μ :=
    fun e he a _ => (hn e (Finset.mem_filter.1 he).2 a).2.enorm
  have hZm' : ∀ e ∈ T, AEMeasurable (fun V => ∑ a, Z e a V) μ := fun e he =>
    Finset.aemeasurable_fun_sum _ (hZm e he)
  have hpt : ∀ᵐ V ∂μ, ‖PhiV S Γ J f G P Ef V‖ₑ ≤ (∑ e ∈ T, ∑ a, Z e a V) + ENNReal.ofReal Mfar := by
    refine (ae_restrict_iff' S.𝒰_meas).2 (Filter.Eventually.of_forall fun V hV => ?_)
    have hb := h.abs_Phi_le hN hc hχ hL1 q hfar V (fun e he a => ((hn e he a).1 V hV).1)
      (fun e he a e' => ((hn e he a).1 V hV).2 e')
    rw [← ofReal_norm, Real.norm_eq_abs]
    refine (ENNReal.ofReal_le_ofReal hb).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) hM,
      ENNReal.ofReal_sum_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _]
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _]
    exact Finset.sum_congr rfl fun a _ => (Real.enorm_of_nonneg (norm_nonneg _)).symm
  have hconst : Lib.Resolvent.Qp μ c p (fun _ => ENNReal.ofReal Mfar) = ENNReal.ofReal Mfar := by
    have := Lib.Resolvent.Qp_const μ hp0 (by rwa [Measure.restrict_apply_univ]) (by rwa [Measure.restrict_apply_univ])
      (ENNReal.ofReal Mfar)
    rwa [Measure.restrict_apply_univ] at this
  have hnear : Lib.Resolvent.Qp μ c p (fun V => ∑ e ∈ T, ∑ a, Z e a V) ≤ ∑ e ∈ T, ∑ _a : LieIdx N, ENNReal.ofReal (Mn e) :=
    (Lib.Resolvent.Qp_sum μ c hp T hZm').trans (Finset.sum_le_sum fun e he => (Lib.Resolvent.Qp_sum μ c hp _ (hZm e he)).trans
      (Finset.sum_le_sum fun a _ => hnb e (Finset.mem_filter.1 he).2 a))
  calc normPU (F.law (m + 1) hm1) S.𝒰 p (PhiV S Γ J f G P Ef)
      = Lib.Resolvent.Qp μ c p (fun V => ‖PhiV S Γ J f G P Ef V‖ₑ) := rfl
    _ ≤ Lib.Resolvent.Qp μ c p (fun V => (∑ e ∈ T, ∑ a, Z e a V) + ENNReal.ofReal Mfar) := Lib.Resolvent.Qp_mono μ c hp0 hpt
    _ ≤ Lib.Resolvent.Qp μ c p (fun V => ∑ e ∈ T, ∑ a, Z e a V) + Lib.Resolvent.Qp μ c p (fun _ => ENNReal.ofReal Mfar) :=
        Lib.Resolvent.Qp_add μ c hp (Finset.aemeasurable_fun_sum _ hZm') aemeasurable_const
    _ ≤ (∑ e ∈ T, ∑ _a : LieIdx N, ENNReal.ofReal (Mn e)) + ENNReal.ofReal Mfar := by
        rw [hconst]; exact add_le_add hnear le_rfl
    _ = _ := by
        rw [ENNReal.ofReal_add (Finset.sum_nonneg fun e _ => by have := hMn e; positivity) hM,
          ENNReal.ofReal_sum_of_nonneg fun e _ => by have := hMn e; positivity]
        congr 1
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]

end Hyp

end YMFlow.M2.Proofs.HSEquation
