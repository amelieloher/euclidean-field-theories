module

public import YMFlow.M1.Proofs.Byparts.Near
import YMFlow.Lib.Graphs.Graphs05
public import YMFlow.Lib.Misc.Misc04
public import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.Series.Series03

/-!
# Byparts, helper: the total bound in real form

`‖lhs‖_{1,𝒰} ≤ Fb (W₀ (Cχ x_A + η + s C_L x_B) + T_l (P + 1))`, where `W₀` bounds `Σ_{near}|Γ(e,e')|`,
`T_l` bounds `Σ_{far}|Γ(e,e')|`, `x_A`, `x_B` are the bounds of Statement 6.9(a), (b).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Byparts

open MeasureTheory Metric YMFlow Matrix
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ} {D : ℝ} (S : EventSetting F m hm1 c₁ χ₀ D)

theorem combine_abd {Fb Cχ η sCL xA xB : ℝ} (hFb : 0 ≤ Fb) (hCχ : 0 ≤ Cχ) (hη : 0 ≤ η)
    (hs : 0 ≤ sCL) (hA : 0 ≤ xA) (hB : 0 ≤ xB) :
    ENNReal.ofReal (Fb * Cχ) * ENNReal.ofReal xA + ENNReal.ofReal (Fb * η) +
        ENNReal.ofReal (Fb * sCL) * ENNReal.ofReal xB =
      ENNReal.ofReal (Fb * (Cχ * xA + η + sCL * xB)) := by
  rw [← ENNReal.ofReal_mul (mul_nonneg hFb hCχ), ← ENNReal.ofReal_mul (mul_nonneg hFb hs),
    ← ENNReal.ofReal_add (mul_nonneg (mul_nonneg hFb hCχ) hA) (mul_nonneg hFb hη),
    ← ENNReal.ofReal_add (add_nonneg (mul_nonneg (mul_nonneg hFb hCχ) hA) (mul_nonneg hFb hη))
      (mul_nonneg (mul_nonneg hFb hs) hB)]
  congr 1; ring

theorem final_bound (hA : CondLaw.PartA N ε K) (hD : CondLaw.PartD N ε K) (hN : 0 < N)
    (hId : Jensen.Identity N ε K) (hc : LogRadius N c₁) (hχ : CutoffSpec χ₀)
    (hL : 0 < Real.log (F.βs m))
    (hPD : (stepMatT K.params (F.side (m + 1)) (F.side m) (F.Kt m hm1.prev)).PosDef)
    (hG : Continuous fun U => F.energyAt m hm1.prev U - F.S m hm1.prev U)
    (f : Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → ℝ)
    (hg : ∀ V, ContDiff ℝ 1 (Lib.Misc.fz K.b f (S.Bfld V))) (e : FreeT K.b (F.side m))
    (T : Finset (FreeT K.b (F.side m))) {Fb Cχ η CL xA xB Pm W0 Tl : ℝ} (hFb : 0 ≤ Fb)
    (hCχ : 0 ≤ Cχ) (hη : 0 ≤ η) (hCL : 0 ≤ CL) (hxA : 0 ≤ xA) (hxB : 0 ≤ xB) (hPm : 0 ≤ Pm)
    (hJA : S.mean1U (fun V => F.condAvgNN m hm1
      (fun q => S.bad.indicator (fun _ => (1 : ℝ≥0∞)) (q.1, V)) V) ≤ ENNReal.ofReal xA)
    (hJB : ∀ e, S.mean1U (fun V => F.condAvgNN m hm1
      (fun q => ‖lieGrad (fun U => F.energyAt m hm1.prev U - F.S m hm1.prev U) q.1 e‖ₑ) V) ≤
        ENNReal.ofReal xB)
    (hnear : ∀ V ∈ S.𝒰, ∀ e' ∈ T,
      ‖∫ p, PsiL S (Lib.Misc.fz K.b f (S.Bfld V)) (S.Bfld V) e'.1 (Lib.Misc.Uprime S V p.1) ∂(F.condLaw m hm1 V)‖ₑ ≤
        ∫⁻ p, (ENNReal.ofReal (Fb * Cχ) * S.bad.indicator (fun _ => (1 : ℝ≥0∞)) (p.1, V) +
          ENNReal.ofReal (Fb * η) + ENNReal.ofReal (Fb * S.s * CL) *
          ‖lieGrad (fun U => F.energyAt m hm1.prev U - F.S m hm1.prev U) p.1 e'.1‖ₑ)
          ∂(F.condLaw m hm1 V))
    (hfar : ∀ V ∈ S.𝒰, ∀ e' ∉ T,
      ‖∫ p, PsiL S (Lib.Misc.fz K.b f (S.Bfld V)) (S.Bfld V) e'.1 (Lib.Misc.Uprime S V p.1) ∂(F.condLaw m hm1 V)‖ₑ ≤
        ENNReal.ofReal (Fb * (Pm + 1)))
    (hW : ∑ e' ∈ T, |F.GammaL m hm1 e.1 e'.1| ≤ W0)
    (hTl : ∑ e' ∈ Tᶜ, |F.GammaL m hm1 e.1 e'.1| ≤ Tl) :
    S.norm1U (Byparts.lhs S f e.1) ≤
      ENNReal.ofReal (Fb * (W0 * (Cχ * xA + η + S.s * CL * xB) + Tl * (Pm + 1))) := by
  classical
  have hsCL : 0 ≤ S.s * CL := mul_nonneg (Lib.Graphs.s_pos S).le hCL
  have h1 := norm1U_lhs_le S hA hD hN hId hc hχ hL hPD hG f hg e T _ _ _ _ hJA hJB
    (by simpa only [mul_assoc] using hnear) hfar
  rw [combine_abd hFb hCχ hη hsCL hxA hxB] at h1
  have hQ : 0 ≤ Cχ * xA + η + S.s * CL * xB :=
    add_nonneg (add_nonneg (mul_nonneg hCχ hxA) hη) (mul_nonneg hsCL hxB)
  refine h1.trans ?_
  unfold wG
  rw [Lib.Series.sum_enorm_mul, Lib.Series.sum_enorm_mul, ← ENNReal.ofReal_add]
  rotate_left
  · exact mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (mul_nonneg hFb hQ)
  · exact mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (mul_nonneg hFb (by linarith))
  refine ENNReal.ofReal_le_ofReal ?_
  have := mul_le_mul_of_nonneg_right hW (mul_nonneg hFb hQ)
  have := mul_le_mul_of_nonneg_right hTl (mul_nonneg hFb (by linarith : (0 : ℝ) ≤ Pm + 1))
  nlinarith
end YMFlow.M1.Byparts
