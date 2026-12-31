module

public import YMFlow.M1.Proofs.PolyZero.Ident4
import YMFlow.Lib.Misc.XU3

/-!
# PolyZero, helper: the norm of `⟨f⟩ - E[f(J^ΛB + Z^Λ, B)]` from the rows

`⟨f⟩ - E[f] = Σ_{e near,a} ⟨h^{ea}⟩ + Σ_{e far,a} ⟨h^{ea}⟩ + E[f](⟨1⟩ - 1)`; the near rows are
bounded in `‖·‖_{1,𝒰}` (Statement 6.10), the far rows pointwise, the last term through `‖⟨1⟩ - 1‖_{1,𝒰}`.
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

theorem norm1U_total (hI : Interpolation.Stmt N ε K) (hL : LogRadius N c₁) (hχ : CutoffSpec χ₀)
    (hβ : 3 ≤ F.βs m) (hA : CondLaw.PartA N ε K) (h : RowGood F m hm1 D G Fb)
    (Near : FreeT K.b (F.side m) → Prop) [DecidablePred Near]
    (bn bf : FreeT K.b (F.side m) → ℝ) (hbn : ∀ e, 0 ≤ bn e) (hbf : ∀ e, 0 ≤ bf e)
    (hnear : ∀ e, Near e → ∀ a : LieIdx N,
      S.norm1U (fun V => S.avg (hRow F m hm1 G e.1 a) V) ≤ ENNReal.ofReal (bn e))
    (hfar : ∀ e, ¬ Near e → ∀ (a : LieIdx N) V, |S.avg (hRow F m hm1 G e.1 a) V| ≤ bf e)
    (Zc O : ℝ) (hZ0 : 0 ≤ Zc) (hO : 0 ≤ O)
    (hZ : ∀ V, |F.ZExp m hm1 G (S.Bfld V)| ≤ Zc)
    (hOne : S.norm1U (fun V => S.avg (fun _ _ => (1 : ℝ)) V - 1) ≤ ENNReal.ofReal O) :
    S.norm1U (fun V => S.avg G V - F.ZExp m hm1 G (S.Bfld V)) ≤
      ENNReal.ofReal ((Fintype.card (LieIdx N) : ℝ) * (∑ e ∈ Finset.univ.filter Near, bn e) +
        (Fintype.card (LieIdx N) : ℝ) * (∑ e ∈ Finset.univ.filter (fun e => ¬ Near e), bf e) +
        Zc * O) := by
  have hlog : 0 < Real.log (F.βs m) := by linarith [Lib.Misc.one_lt_log hβ]
  have hP : ∀ V, IsProbabilityMeasure (F.condLaw m hm1 V) := fun V => ((hA F m hm1).2.1 V).1
  let T : FreeT K.b (F.side m) → LieIdx N → Field (Torus (F.side (m + 1))) (SU N) → ℝ :=
    fun e a V => S.avg (hRow F m hm1 G e.1 a) V
  have hTm : ∀ e a, Measurable (T e a) := fun e a =>
    h.measurable_avg_hRow S hL hχ hβ hA e.2 a
  let Z1 : Field (Torus (F.side (m + 1))) (SU N) → ℝ := fun V =>
    ∑ e ∈ Finset.univ.filter Near, ∑ a, T e a V
  let Z2 : Field (Torus (F.side (m + 1))) (SU N) → ℝ := fun V =>
    ∑ e ∈ Finset.univ.filter (fun e => ¬ Near e), ∑ a, T e a V
  let Z3 : Field (Torus (F.side (m + 1))) (SU N) → ℝ := fun V =>
    F.ZExp m hm1 G (S.Bfld V) * (S.avg (fun _ _ => (1 : ℝ)) V - 1)
  have hZ1m : Measurable Z1 := Finset.measurable_sum _ fun e _ =>
    Finset.measurable_sum _ fun a _ => hTm e a
  have hZ2m : Measurable Z2 := Finset.measurable_sum _ fun e _ =>
    Finset.measurable_sum _ fun a _ => hTm e a
  have hid : (fun V => S.avg G V - F.ZExp m hm1 G (S.Bfld V)) = fun V => (Z1 V + Z2 V) + Z3 V := by
    funext V
    have h1 := sum_avg_hRow S hI hL hχ hβ h V (hP V)
    have h2 : ∑ e : FreeT K.b (F.side m), ∑ a, T e a V = Z1 V + Z2 V :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ Near _).symm
    simp only [Z3]
    have h3 : ∑ e : FreeT K.b (F.side m), ∑ a, T e a V =
        S.avg G V - F.ZExp m hm1 G (S.Bfld V) * S.avg (fun _ _ => (1 : ℝ)) V := h1
    rw [h2] at h3
    rw [h3]; ring
  rw [hid]
  have n1 := norm1U_add_le S (fun V => Z1 V + Z2 V) Z3 (hZ1m.add hZ2m)
  have n2 := norm1U_add_le S Z1 Z2 hZ1m
  -- near rows
  have n3 : S.norm1U Z1 ≤ ENNReal.ofReal ((Fintype.card (LieIdx N) : ℝ) *
      (∑ e ∈ Finset.univ.filter Near, bn e)) := by
    refine (norm1U_sum_le S _ (fun e V => ∑ a, T e a V)
      (fun e _ => Finset.measurable_sum _ fun a _ => hTm e a)).trans ?_
    have : ∀ e ∈ Finset.univ.filter Near, S.norm1U (fun V => ∑ a, T e a V) ≤
        ENNReal.ofReal ((Fintype.card (LieIdx N) : ℝ) * bn e) := by
      intro e he
      refine (norm1U_sum_le S _ (fun a V => T e a V) (fun a _ => hTm e a)).trans ?_
      calc ∑ a, S.norm1U (T e a) ≤ ∑ _a : LieIdx N, ENNReal.ofReal (bn e) :=
            Finset.sum_le_sum fun a _ => hnear e (Finset.mem_filter.1 he).2 a
        _ = ENNReal.ofReal ((Fintype.card (LieIdx N) : ℝ) * bn e) := by
            rw [ENNReal.ofReal_mul (Nat.cast_nonneg _)]
            simp [ENNReal.ofReal_natCast]
    refine (Finset.sum_le_sum this).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun e _ => mul_nonneg (Nat.cast_nonneg _) (hbn e)),
      ← Finset.mul_sum]
  -- far rows
  have n4 : S.norm1U Z2 ≤ ENNReal.ofReal ((Fintype.card (LieIdx N) : ℝ) *
      (∑ e ∈ Finset.univ.filter (fun e => ¬ Near e), bf e)) := by
    refine norm1U_le_const S Z2 _ fun V _ => ?_
    rw [Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun e he => ?_
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ a, |T e a V| ≤ ∑ _a : LieIdx N, bf e :=
          Finset.sum_le_sum fun a _ => hfar e (Finset.mem_filter.1 he).2 a V
      _ = (Fintype.card (LieIdx N) : ℝ) * bf e := by simp
  -- the last term
  have n5 : S.norm1U Z3 ≤ ENNReal.ofReal (Zc * O) := by
    refine (norm1U_mono S Z3 (fun V => S.avg (fun _ _ => (1 : ℝ)) V - 1) Zc fun V _ => ?_).trans ?_
    · simp only [Z3, norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hZ V) (abs_nonneg _)
    · rw [ENNReal.ofReal_mul hZ0]
      gcongr
  calc S.norm1U (fun V => (Z1 V + Z2 V) + Z3 V)
      ≤ S.norm1U (fun V => Z1 V + Z2 V) + S.norm1U Z3 := n1
    _ ≤ (S.norm1U Z1 + S.norm1U Z2) + S.norm1U Z3 := by gcongr
    _ ≤ (ENNReal.ofReal ((Fintype.card (LieIdx N) : ℝ) * (∑ e ∈ Finset.univ.filter Near, bn e)) +
        ENNReal.ofReal ((Fintype.card (LieIdx N) : ℝ) *
          (∑ e ∈ Finset.univ.filter (fun e => ¬ Near e), bf e))) + ENNReal.ofReal (Zc * O) := by
        gcongr
    _ = _ := by
        have hnn1 : 0 ≤ (Fintype.card (LieIdx N) : ℝ) * (∑ e ∈ Finset.univ.filter Near, bn e) :=
          mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun e _ => hbn e)
        have hnn2 : 0 ≤ (Fintype.card (LieIdx N) : ℝ) *
            (∑ e ∈ Finset.univ.filter (fun e => ¬ Near e), bf e) :=
          mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun e _ => hbf e)
        rw [← ENNReal.ofReal_add hnn1 hnn2, ← ENNReal.ofReal_add (add_nonneg hnn1 hnn2)
          (mul_nonneg hZ0 hO)]

end YMFlow.M1.PolyZero
