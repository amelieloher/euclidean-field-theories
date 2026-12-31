module

public import YMFlow.M1.Proofs.PolyZero.Ident3
public import YMFlow.M1.Proofs.PolyZero.One
public import YMFlow.M1.Statements.Compare
import YMFlow.Lib.Graphs.Graphs06
import YMFlow.Lib.Misc.XU3

/-!
# PolyZero, helper: `⟨f⟩ - E[f(J^ΛB + Z^Λ, B)]⟨1⟩ = Σ_{e,a} ⟨h^{ea}⟩`

Multiply (e.interpolation) by `χ` and integrate against `P̃_V` (note:1635-1637).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.PolyZero

open MeasureTheory YMFlow
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)}
  {c₁ : ℝ} {χ₀ : ℝ → ℝ} {D : ℝ}
  {G : Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → ℝ}
  {Fb : Link (Torus (F.side m)) → ℝ} (S : EventSetting F m hm1 c₁ χ₀ D)

/-- `χ G(A, B)` is integrable for `G` with `InterpHyp` (a polynomial bound in `|A|` for fixed `B`). -/
theorem integrable_chi_G (hL : LogRadius N c₁) (hχ : CutoffSpec χ₀) (hβ : 3 ≤ F.βs m)
    (hG : InterpHyp F m G) (V : Field (Torus (F.side (m + 1))) (SU N))
    (μ : Measure (Field (Torus (F.side m)) (SU N) × Ω (F.side (m + 1)))) [IsFiniteMeasure μ] :
    Integrable (fun p : Field (Torus (F.side m)) (SU N) × Ω (F.side (m + 1)) =>
      S.chi p.1 V • G (S.Afld p.1 V) (S.Bfld V)) μ := by
  have hlog : 0 < Real.log (F.βs m) := by linarith [Lib.Misc.one_lt_log hβ]
  have hr : 0 ≤ 2 * Real.log (F.βs m) ^ (2 * D + 7) :=
    mul_nonneg zero_le_two (Real.rpow_nonneg hlog.le _)
  obtain ⟨hcd, C, q, hCq⟩ := hG (S.Bfld V)
  have hcont : Continuous (fun A => G (zeroTree K.b A) (S.Bfld V)) :=
    hcd.continuous
  have hint := integrable_chi_smul S hL hχ hβ V μ (fun A => G (zeroTree K.b A) (S.Bfld V))
    hcont.measurable (|C| * (1 + 2 * Real.log (F.βs m) ^ (2 * D + 7)) ^ q) (by positivity) (by
      intro A hA0 hA
      rw [zeroTree_of_tree K.b hA0, Real.norm_eq_abs]
      have h1 := (hCq A hA0).1
      have h2 : ‖A‖ ≤ 2 * Real.log (F.βs m) ^ (2 * D + 7) := (pi_norm_le_iff_of_nonneg hr).2 hA
      refine h1.trans ?_
      have h3 : (1 + ‖A‖) ^ q ≤ (1 + 2 * Real.log (F.βs m) ^ (2 * D + 7)) ^ q :=
        pow_le_pow_left₀ (by positivity) (by linarith) q
      calc C * (1 + ‖A‖) ^ q ≤ |C| * (1 + ‖A‖) ^ q :=
            mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 (abs_nonneg C))
  refine hint.congr (Filter.Eventually.of_forall fun p => ?_)
  simp only
  rw [zeroTree_of_tree K.b (fun e he => Lib.Graphs.Afld_tree S hL (by have := K.two_le_N; omega) p.1 V e he)]

/-- The identity of Statement 6.14, step 1: `⟨f⟩ - E[f]⟨1⟩ = Σ_{e,a} ⟨h^{ea}⟩`. -/
theorem sum_avg_hRow (hI : Interpolation.Stmt N ε K) (hL : LogRadius N c₁) (hχ : CutoffSpec χ₀)
    (hβ : 3 ≤ F.βs m) (h : RowGood F m hm1 D G Fb) (V : Field (Torus (F.side (m + 1))) (SU N))
    (hP : IsProbabilityMeasure (F.condLaw m hm1 V)) :
    ∑ e : FreeT K.b (F.side m), ∑ a, S.avg (hRow F m hm1 G e.1 a) V =
      S.avg G V - F.ZExp m hm1 G (S.Bfld V) * S.avg (fun _ _ => (1 : ℝ)) V := by
  have hlog : 0 < Real.log (F.βs m) := by linarith [Lib.Misc.one_lt_log hβ]
  have hN : 0 < N := by have := K.two_le_N; omega
  unfold EventSetting.avg
  set μ := F.condLaw m hm1 V
  have hint : ∀ (e : FreeT K.b (F.side m)) (a : LieIdx N), Integrable (fun p : Field (Torus (F.side m)) (SU N) ×
      Ω (F.side (m + 1)) => S.chi p.1 V • hRow F m hm1 G e.1 a (S.Afld p.1 V) (S.Bfld V)) μ := by
    intro e a
    obtain ⟨M, hM0, hM⟩ := h.exists_bound_hRow e.2 hlog a
    exact integrable_chi_g S hL hχ hβ V μ _ (h.measurable_hRow e.2 a) M hM0 hM
  have hG := integrable_chi_G S hL hχ hβ h.hyp V μ
  have h1 := integrable_chi S hL hχ V μ
  have hpt : ∀ p : Field (Torus (F.side m)) (SU N) × Ω (F.side (m + 1)),
      ∑ e : FreeT K.b (F.side m), ∑ a, S.chi p.1 V • hRow F m hm1 G e.1 a (S.Afld p.1 V) (S.Bfld V) =
      S.chi p.1 V • G (S.Afld p.1 V) (S.Bfld V) -
        F.ZExp m hm1 G (S.Bfld V) * S.chi p.1 V := by
    intro p
    have hI' := (hI F m hm1 G h.hyp (S.Afld p.1 V) (S.Bfld V)
      (fun e he => Lib.Graphs.Afld_tree S hL hN p.1 V e he)).2
    have := sum_hRow h (S.Afld p.1 V) (S.Bfld V) hI'
    have hs : ∑ e : FreeT K.b (F.side m), ∑ a, S.chi p.1 V •
        hRow F m hm1 G e.1 a (S.Afld p.1 V) (S.Bfld V) = S.chi p.1 V •
        ∑ e : FreeT K.b (F.side m), ∑ a, hRow F m hm1 G e.1 a (S.Afld p.1 V) (S.Bfld V) := by
      simp only [Finset.smul_sum]
    rw [hs, this, smul_sub, smul_eq_mul]
    ring
  calc ∑ e : FreeT K.b (F.side m), ∑ a, ∫ p, S.chi p.1 V • hRow F m hm1 G e.1 a (S.Afld p.1 V) (S.Bfld V) ∂μ
      = ∫ p, ∑ e : FreeT K.b (F.side m), ∑ a, S.chi p.1 V •
          hRow F m hm1 G e.1 a (S.Afld p.1 V) (S.Bfld V) ∂μ := by
        rw [integral_finsetSum _ fun e _ => integrable_finsetSum _ fun a _ => hint e a]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [integral_finsetSum _ fun a _ => hint e a]
    _ = ∫ p, (S.chi p.1 V • G (S.Afld p.1 V) (S.Bfld V) -
          F.ZExp m hm1 G (S.Bfld V) * S.chi p.1 V) ∂μ := integral_congr_ae
        (Filter.Eventually.of_forall hpt)
    _ = _ := by
        rw [integral_sub hG (h1.const_mul _), integral_const_mul]
        simp [smul_eq_mul]

end YMFlow.M1.PolyZero
