module

public import YMFlow.M1.Proofs.Backstep.Bridge2
public import YMFlow.M1.Statements.Compare
public import YMFlow.M1.Statements.OneStep
import YMFlow.Lib.Misc.Misc01
import YMFlow.Lib.Misc.Misc21
import YMFlow.Lib.Misc.PJ1
import YMFlow.Lib.OneStep.OneStep01

/-!
# Backstep, helper: the Gaussian bridge for the kernels of the flow (Step 5 of the note)

With `η₁`, `ν₁`, `c₀` of Statement 7.1 and `ν_ε = min{ν₁, c₀ε₁/2}`: `K̃_{m'}` and `K_{m'}` are in the
class `(η₁, ν_ε)`, Statement 4.9 gives one pair `(c, C)` for both, and 7.1(iv) bounds
`‖K̃_{m'} - K_{m'}‖_{ν_ε} ≤ C β_{m'}^{-1/2+ε₁}`.
-/

open scoped ENNReal

@[expose] public section

noncomputable section

namespace YMFlow.M1.Backstep

open MeasureTheory YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem inClass_mono {η ν ν' : ℝ} {Kf : Kern} (h : InClass η ν Kf) (hν : ν' ≤ ν) :
    InClass η ν' Kf :=
  ⟨h.1, h.2.1, (Lib.OneStep.wnorm_mono_Stability hν Kf).trans h.2.2.1, h.2.2.2⟩

theorem bridge_app (hGC : GaussCompare.Stmt N) (hFl : Fluctuation.Stmt N ε K)
    (hKF : KForm.Stmt N ε K) (hFo : Forms.Stmt N ε K) {ε₁ : ℝ} (hε₁ : 0 < ε₁)
    (hε₁' : ε₁ < 1 / 2) :
    ∃ CG c C CF : ℝ, 0 < CG ∧ 0 < c ∧ 0 ≤ C ∧
      ∀ (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) {c₁ : ℝ} {χ₀ : ℝ → ℝ}
        (S : EventSetting F m hm1 c₁ χ₀ 10), S.o = 0 →
        ∀ {ν : ℝ}, 0 < ν → ∀ P : Poly N 4, P.wnorm ν ≤ 1 →
        ∀ (V : F.Coarse m) {r : ℝ}, 0 ≤ r → (∀ f, ‖S.Bfld V f‖ ≤ r) →
        |(∫ x, (PX P (Lib.Misc.Xset K.b S.RY)).eval (periodic (F.side m)
            (JLT K.params (F.side (m + 1)) (F.side m) (F.Kt m hm1.prev) (S.Bfld V) +
              fieldOfCoord x))
            ∂(ProbabilityTheory.multivariateGaussian 0 (covMatT (N := N) (F.GammaL m hm1)))) -
          gaussPolyExpGen P (((Kseq K.params m).jmap K.params).act (Lib.Misc.boxField S.RY (S.Bfld V)))
            (scalarCov ((Kseq K.params m).gamma K.params))| ≤
        CG * (4 * (2 * S.RY + 1) ^ 4 * C * r + 1 + (C + 1)) ^ 3 *
          ((4 * (2 * S.RY + 1) ^ 4 * r + 1) * (C * Lib.Misc.Sp c *
            Real.exp (-(c * (((F.side (m + 1) : ℕ) : ℝ) - 1 - (2 * K.b * S.RY + 2 * K.b)))) +
            C * max (CF * F.βs m ^ (-(1 / 2 : ℝ) + ε₁)) 0)) +
        CG * (4 * (2 * S.RY + 1) ^ 4 * C * r + 1 + (C + 1)) ^ 4 * Real.exp (-(ν * S.RY)) := by
  obtain ⟨η₁, ν₁, c₀, hη₁, hη₁1, hν₁, hc₀, hKs, hKt, hrest⟩ := hFo
  obtain ⟨CF, -, -, hiv⟩ := hrest (ε₁ / 2) (by positivity) (by linarith)
  set νe := min ν₁ (c₀ * (ε₁ / 2)) with hνe
  have hνe0 : 0 < νe := lt_min hν₁ (by positivity)
  obtain ⟨c, C, hc, hbody⟩ := hFl η₁ νe hη₁ hη₁1 hνe0
  obtain ⟨CG, hCG, hbr⟩ := bridge hGC
  have hC : 0 ≤ C :=
    C_nonneg_of_bound (hbody _ (inClass_mono (ν' := νe) (hKs 0).1 (min_le_left _ _))).1.2.2.2.1
  refine ⟨CG, c, C, CF, hCG, hc, hC, fun F m hm1 c₁ χ₀ S ho ν hν P hP V r hr hB => ?_⟩
  have hKtc : InClass η₁ νe (F.Kt m hm1.prev) := inClass_mono (hKt F m hm1.prev).1 (min_le_left _ _)
  have hKmc : InClass η₁ νe (Kseq K.params m) := inClass_mono (hKs m).1 (min_le_left _ _)
  have Bt := hbody _ hKtc
  have Bm := hbody _ hKmc
  have hW : (F.Kt m hm1.prev - Kseq K.params m).wnorm νe ≤
      ENNReal.ofReal (max (CF * F.βs m ^ (-(1 / 2 : ℝ) + ε₁)) 0) := by
    have := hiv F m hm1.prev
    rw [show 2 * (ε₁ / 2) = ε₁ by ring] at this
    exact this.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hb : 1 ≤ K.params.b := K.b_pos
  have hB0 : ∀ f, ¬ LinkOfCubeT (0 : Pt (Torus (F.side (m + 1)))) S.RY f → S.Bfld V f = 0 := by
    intro f hf
    unfold EventSetting.Bfld
    rw [ho, if_neg (fun h => hf h.2)]
  exact hbr K.params hb (F.side_succ hm1) S.RY_side hc Bt.1 Bt.2.2.2.2.2 Bt.2.2.2.2.1 hKmc Bm.1
    (le_max_right _ _) hW (Lib.Misc.gamma_psd hFl hKF F m hm1) hν P hP (S.Bfld V) hB0 hr hB

end YMFlow.M1.Backstep
