module

public import SigmaModel.Proofs.Spin.ActionExpansion.ChartAction
public import SigmaModel.Proofs.Spin.ActionExpansion.FinalScales

/-!
# Transfer of the SpinActionExpansion remainder

L3472–L3477. The strict interior of the cutoff gives the chart identity on
a neighborhood of the product box, and subtracting the zero input removes
all monomials containing only output coordinates.
-/

public section

open Filter
open scoped Topology

namespace SigmaModel.SpinActionExpansion

noncomputable section

theorem joint_error_transfer {I J : Type} [Fintype I] [Fintype J]
    (R s B : ℝ) (f : (I ⊕ J → ℝ) → ℝ)
    (V : (I → ℝ) × (J → ℝ) → ℝ) (a₂ : (Fin 2 → I ⊕ J) → ℝ)
    (a₄ : (Fin 4 → I ⊕ J) → ℝ)
    (herr : ∀ Z, ‖Z‖ ≤ R →
      ErrorLe (fun v => f v - s * (spinWickEval a₂ v + spinWickEval a₄ v)) Z B)
    (z : I → ℝ) (w : J → ℝ) (hz : ‖z‖ ≤ R) (hw : ‖w‖ ≤ R)
    (hnear : V =ᶠ[𝓝 (z,w)] fun p => f (jointArray p) - f (zeroInput (jointArray p))) :
    ErrorLe (fun p => V p - s * (spinWickEval (inputCoefficients a₂) (Sum.elim p.1 p.2) +
      spinWickEval (inputCoefficients a₄) (Sum.elim p.1 p.2))) (z,w) (2*B) := by
  let Q : ((I → ℝ) × (J → ℝ)) →L[ℝ] (I ⊕ J → ℝ) := jointArray
  let P : (I ⊕ J → ℝ) →L[ℝ] (I ⊕ J → ℝ) := zeroInput
  have hQ : ‖Q‖ ≤ 1 := jointArray_norm_le (I := I) (J := J)
  have hP : ‖P‖ ≤ 1 := zeroInput_norm_le (I := I) (J := J)
  have hZ : ‖Q (z,w)‖ ≤ R := ((Q.le_opNorm (z,w)).trans
    (mul_le_of_le_one_left (norm_nonneg _) hQ)).trans (max_le hz hw)
  have hZ₀ : ‖P (Q (z,w))‖ ≤ R := ((P.le_opNorm (Q (z,w))).trans
    (mul_le_of_le_one_left (norm_nonneg _) hP)).trans hZ
  have he := reduce_error (f := f) (Q (z,w)) s B a₂ a₄
    ⟨herr (Q (z,w)) hZ,herr (P (Q (z,w))) hZ₀⟩
  have he' := ErrorLe.comp (x := (z,w)) Q hQ he
  refine he'.congr ?_
  filter_upwards [hnear] with p hp
  simp only [Function.comp_apply, Q, jointArray_apply]
  rw [hp, jointArray_apply]

theorem reduced_near {L r n : ℕ} [NeZero L] (D : SpinAuxiliary L r n)
    (grid : StepGrid) (K : StepRules) (i : ℕ) (κ : Lattice → ℝ)
    (f : (spinActionPatch D.σ 0 → Amb n) → ℝ) {A : ℕ → ℝ}
    (hgrid : grid.IsRegular A) (hn : 0 < n) (hb : 0 < D.b) (hσ : 1 ≤ D.σ)
    (hQ : D.ops.avg = foldKernel ((spinAux L r).per 1).lift ((spinAux L r).per 0).proj grid.avg)
    (hH : D.ops.gram ((spinAux L r).per 0).step D.c₀ = fun x y =>
      foldKernel ((spinAux L r).per 0).lift ((spinAux L r).per 0).proj (convKer κ) x y +
        kerMul (kerT D.ops.avg) D.ops.avg x y)
    (hact : D.action = spinActionFold ((spinAux L r).per 0)
      (fun x q => spinActionMain K i D.σ D.b κ x q + spinActionTranslate f x q))
    (e : Sph n) (z : (spinAux L r).Grp 0 × Fin n → ℝ)
    (w : (spinAux L r).Grp 1 × Fin n → ℝ)
    (hz : ‖z‖ ≤ D.σ ^ 18) (hw : ‖w‖ ≤ D.σ ^ 18)
    (hsmall : 2 * spinNoise D.b * D.σ ^ 20 ≤ 1/64)
    (hcut : Real.sqrt n * (2 * D.σ ^ 18) ≤ D.σ ^ 20) :
    let X := spinAux L r
    let F := chartAction grid (X.per 0) (X.per 1) e K i κ D.σ (spinNoise D.b) f
    D.reducedPotential grid e =ᶠ[𝓝 (z,w)] fun p =>
      F (jointArray p) - F (zeroInput (jointArray p)) := by
  intro X F
  let R := D.σ ^ 18
  have hR : 0 < R := pow_pos (zero_lt_one.trans_le hσ) _
  have hg : 0 < spinNoise D.b := inv_pos.mpr (Real.sqrt_pos.mpr hb)
  have hnZ : ‖(z,w)‖ ≤ R := max_le hz hw
  have hnear : ∀ᶠ p : ((X.Grp 0 × Fin n → ℝ) × (X.Grp 1 × Fin n → ℝ)) in 𝓝 (z,w),
      ‖p‖ < 2*R := continuous_norm.continuousAt.eventually_lt continuousAt_const
        (hnZ.trans_lt (by linarith))
  filter_upwards [hnear] with p hp
  have hz' (x : X.Grp 0) : ‖spinChartProject e p.1 x‖ ≤ D.σ ^ 20 :=
    (norm_projectCoordinates_le e p.1 x).trans
      ((mul_le_mul_of_nonneg_left ((norm_fst_le p).trans hp.le)
        (Real.sqrt_nonneg _)).trans hcut)
  have hw' (Y : X.Grp 1) : ‖spinChartProject e p.2 Y‖ ≤ D.σ ^ 20 :=
    (norm_projectCoordinates_le e p.2 Y).trans
      ((mul_le_mul_of_nonneg_left ((norm_snd_le p).trans hp.le)
        (Real.sqrt_nonneg _)).trans hcut)
  have hgz (x : X.Grp 0) : ‖spinNoise D.b • spinChartProject e p.1 x‖ ≤ 1/2 := by
    rw [norm_smul,Real.norm_of_nonneg hg.le]
    have h := mul_le_mul_of_nonneg_left (hz' x) hg.le
    linarith only [h,hsmall]
  have hgw (Y : X.Grp 1) : ‖spinNoise D.b • spinChartProject e p.2 Y‖ ≤ 1/2 := by
    rw [norm_smul,Real.norm_of_nonneg hg.le]
    have h := mul_le_mul_of_nonneg_left (hw' Y) hg.le
    linarith only [h,hsmall]
  have hred := chartAction_reduction D grid K i κ f hgrid hn hb
    (zero_lt_one.trans_le hσ) hQ hH hact e p.1 p.2 hz' hw' hgz hgw
  simp only [jointArray_apply,zeroInput_apply,F]
  exact hred

end

end SigmaModel.SpinActionExpansion
