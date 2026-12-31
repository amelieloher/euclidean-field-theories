module

public import YMFlow.M1.Proofs.Fluctuation.TorK
import YMFlow.Lib.LatticeSym.LatticeSym03
import YMFlow.Lib.Misc.Misc02
public import YMFlow.Lib.SUChart.SUChart03
import YMFlow.Lib.Torus.Torus11

/-!
# Part (vi) of Statement 4.9: the step on a pair of tori (helper of Fluctuation)
-/

@[expose] public section

noncomputable section

open scoped Matrix ENNReal

namespace YMFlow.M1.Fluctuation

open YMFlow

/-- Weighted row sums of a periodic kernel are bounded by those of the kernel. -/
theorem rowW {L : ℕ+} (X : Kern) (f : Link (Torus L)) {ν : ℝ} (hν : 0 ≤ ν)
    (dT : Link (Torus L) → ℕ) (dZ : Link ℤ → ℕ) (hd : ∀ g, dT (projLink L g) ≤ dZ g) :
    ∑ f', ENNReal.ofReal (Real.exp (ν * dT f')) * (‖perKern L L X f f'‖₊ : ℝ≥0∞) ≤
      ∑' g, ENNReal.ofReal (Real.exp (ν * dZ g)) * (‖X (liftLink f) g‖₊ : ℝ≥0∞) := by
  rw [← ENNReal.tsum_fiberwise _ (projLink L), ← tsum_fintype (L := SummationFilter.unconditional _)]
  refine ENNReal.tsum_le_tsum fun f' => ?_
  unfold perKern
  calc ENNReal.ofReal (Real.exp (ν * dT f')) *
        (‖∑' g : (projLink L ⁻¹' {f'}), X (liftLink f) g‖₊ : ℝ≥0∞)
      ≤ ENNReal.ofReal (Real.exp (ν * dT f')) *
          ∑' g : (projLink L ⁻¹' {f'}), (‖X (liftLink f) g‖₊ : ℝ≥0∞) :=
        mul_le_mul_right (enorm_tsum_le_tsum_enorm
          (f := fun g : (projLink L ⁻¹' {f'}) => X (liftLink f) g)) _
    _ = ∑' g : (projLink L ⁻¹' {f'}),
          ENNReal.ofReal (Real.exp (ν * dT f')) * (‖X (liftLink f) g‖₊ : ℝ≥0∞) :=
        ENNReal.tsum_mul_left.symm
    _ ≤ _ := ENNReal.tsum_le_tsum fun g => by
        have hg : projLink L g.1 = f' := g.2
        have h1 : (dT f' : ℝ) ≤ dZ g.1 := by
          have := hd g.1; rw [hg] at this; exact_mod_cast this
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
          (mul_le_mul_of_nonneg_left h1 hν))) _

theorem torusWnorm_perKern {L : ℕ+} {X : Kern} (hX : PerInv L L X) {ν : ℝ} (hν : 0 ≤ ν) {C : ℝ}
    (hW : X.wnorm ν ≤ ENNReal.ofReal C) : torusWnorm ν (perKern L L X) ≤ ENNReal.ofReal C := by
  refine iSup_le fun f => max_le ?_ ?_
  · refine (rowW X f hν (ldist f) (ldist (liftLink f)) fun g => ?_).trans ?_
    · have := Lib.LatticeSym.pdist_proj_le L (liftPt f.1) g.1
      rw [Lib.Torus.proj_liftPt] at this
      exact this
    · exact (le_iSup_of_le (liftLink f) (le_max_left _ _)).trans hW
  · have e1 : ∀ f', perKern L L X f' f = perKern L L (Lib.Misc.ktr X) f f' := fun f' =>
      (perKern_ktr hX f f').symm
    simp only [e1]
    refine (rowW (Lib.Misc.ktr X) f hν (fun f' => ldist f' f) (fun g => ldist g (liftLink f))
      fun g => ?_).trans ?_
    · have := Lib.LatticeSym.pdist_proj_le L g.1 (liftPt f.1)
      rw [Lib.Torus.proj_liftPt] at this
      exact this
    · exact (le_iSup_of_le (liftLink f) (le_max_right _ _)).trans hW

variable {p : BlockParams} {K : Kern} (D : Setup p K)

theorem exp_trade {A C a c : ℝ} (hA : A ≤ C) (hA0 : 0 ≤ A) (hca : c ≤ a / 2) (d : ℝ) (hd : 0 ≤ d) :
    A * Real.exp (-(a / 2 * d)) ≤ C * Real.exp (-(c * d)) :=
  mul_le_mul hA (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_pos _).le (hA0.trans hA)

include D in
/-- **Part (vi)**. -/
theorem Setup.partVI {c C : ℝ} (hK : K.TransInv) (hK' : (K.prime p).TransInv) (hc : 0 < c)
    (hI : Fluctuation.PartI p c C K) (h1 : c ≤ D.a / 2)
    (hC1 : 2 * D.c⁻¹ * Lib.SUChart.expSum (D.a / 2) ≤ C) (hC2 : D.CJ * Lib.SUChart.expSum (D.a / 2) ≤ C) :
    Fluctuation.PartVI p c C K := by
  intro Lc Lf h
  have hpd := stepMat_posDef h D hK hc hI.2.2.1
  have hA1 : 0 ≤ 2 * D.c⁻¹ * Lib.SUChart.expSum (D.a / 2) := by
    have := D.hc; have := Lib.SUChart.expSum_nonneg (D.a / 2); positivity
  have hA2 : 0 ≤ D.CJ * Lib.SUChart.expSum (D.a / 2) := mul_nonneg D.CJ_nonneg (Lib.SUChart.expSum_nonneg _)
  refine ⟨hpd, fun x => ?_, gammaT_eq h D hK, jmapT_eq h D hK, gammaT_proj h D hK,
    jmapT_proj h D hK, primeT_eq h D hK, square_id hpd, fun e e' => ?_, fun e f => ?_, ?_⟩
  · rw [inv_eq h D hK]; exact P_bounds h D hK hI.2.2.1 x
  · exact (gammaT_decay h D hK e e').trans (exp_trade hC1 hA1 h1 _ (Nat.cast_nonneg _))
  · exact (jmapT_decay h D hK e f).trans (exp_trade hC2 hA2 h1 _ (Nat.cast_nonneg _))
  · rw [primeT_eq h D hK]
    exact torusWnorm_perKern (per_K hK' Lc) hc.le hI.2.2.2.2.2

end YMFlow.M1.Fluctuation
