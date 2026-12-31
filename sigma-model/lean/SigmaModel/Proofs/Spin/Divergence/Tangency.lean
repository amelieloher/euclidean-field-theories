module

public import SigmaModel.Statements.Spin.Divergence
public import SigmaModel.Proofs.Spin.Output.Readout
public import SigmaModel.Proofs.Spin.Contraction.ChartReadout
import SigmaModel.Proofs.Bg.Gauss.Cutoff.FlatCutoff

/-!
# Tangency and support of the auxiliary field

SpinDivergenceTransfer, L3314 and L3358–L3360. The differential
is applied only on the positive graph hemisphere.
-/

public section

open scoped RealInnerProductSpace

namespace SigmaModel.SpinDivergence

private theorem readout_tangent {X : Type} [Fintype X] {n : ℕ}
    (e : Sph n) {g σ : ℝ} (hg : 0 ≤ g) (hσ : 0 < σ) (hsmall : g * (2 * σ ^ 20) < 1)
    (x : X) (z v : X × Fin n → ℝ) :
    inner ℝ (spinChartReadAmbient e g σ z x : Amb n)
      (fderiv ℝ (fun w => (spinChartReadAmbient e g σ w x : Amb n)) z v) = 0 := by
  let R := fun w : X × Fin n → ℝ => (spinChartReadAmbient e g σ w x : Amb n)
  have hR : ContDiff ℝ 1 R :=
    ((contDiff_pi.mp (SpinOutput.chart_readout_smooth e hg hσ hsmall)) x).of_le (by simp)
  have hd := (hR.differentiable (by norm_num) z).hasFDerivAt.norm_sq
  have he : (fun w => ‖R w‖ ^ 2) = fun _ => (1 : ℝ) := by
    funext w
    simp [R]
  rw [he] at hd
  have h := congrArg (fun A : (X × Fin n → ℝ) →L[ℝ] ℝ => A v) hd.fderiv
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply] at h
  change (fderiv ℝ (fun _ : X × Fin n → ℝ => (1 : ℝ)) z) v =
    (2 : ℕ) • inner ℝ (R z) (fderiv ℝ R z v) at h
  rw [two_nsmul] at h
  have hzero : (fderiv ℝ (fun _ : X × Fin n → ℝ => (1 : ℝ)) z) v = 0 := by simp
  rw [hzero] at h
  change inner ℝ (R z) (fderiv ℝ R z v) = 0
  linarith

open Classical in
theorem transferred_field_support {L r n : ℕ} [NeZero L]
    {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (D : SpinAuxiliary L r n) (g : StepGrid) (T : Periods G) (T' : Periods G')
    (o : Lattice) (S' : Finset Lattice) (b' : ℝ) (J : ℕ)
    (F : Config ((spinAux L r).Grp 0) n → ℝ)
    (haux : ∀ y, SpinAuxiliary.inputLift (L := L) (r := r) g (g.index o) y ∈
      spinWindow o (6 * r)) (q : Config G n) (V : Config G' n)
    (x : G) (hx : x ∉ (spinWindow o (6 * r)).image T.proj) :
    spinTransferredField D g T T' o S' b' F J q V x = 0 := by
  classical
  unfold spinTransferredField
  dsimp only
  split
  · have h : (Finset.univ.filter (fun y : (spinAux L r).Grp 0 =>
          T.proj (SpinAuxiliary.inputLift g (g.index o) y) = x)) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro y _ he
      exact hx (Finset.mem_image.mpr ⟨_, haux y, he⟩)
    rw [h, Finset.sum_empty, smul_zero]
  · rfl

theorem transferred_field_tangent {L r n : ℕ} [NeZero L]
    {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (D : SpinAuxiliary L r n) (g : StepGrid) (T : Periods G) (T' : Periods G')
    (o : Lattice) (S' : Finset Lattice) (b' : ℝ) (J : ℕ)
    (F : Config ((spinAux L r).Grp 0) n → ℝ)
    (hg : 0 < spinNoise D.b) (hσ : 2 ≤ D.σ)
    (hsmall : spinNoise D.b * (2 * D.σ ^ 20) < 1)
    (q : Config G n) (V : Config G' n) (x : G) :
    inner ℝ (q x : Amb n) (spinTransferredField D g T T' o S' b' F J q V x) = 0 := by
  classical
  let X := spinAux L r
  let e := SpinAuxiliary.pole (SpinAuxiliary.pullOutput (L := L) (r := r) T' (g.index o) V)
  let label := fun y : X.Grp 0 => T.proj (SpinAuxiliary.inputLift g (g.index o) y)
  let q₀ : Config (X.Grp 0) n := fun y => q (label y)
  let z := fun i : X.Grp 0 × Fin n =>
    ((spinNoise D.b)⁻¹ • Bg.spinProj e (q₀ i.1 : Amb n)) i.2
  let χ := ∏ y : X.Grp 0, Bg.descendingCutoff 1 2
    (‖(WithLp.toLp 2 fun j : Fin n => z (y,j) : Amb n)‖ / D.σ ^ 16)
  let u := spinInverse (spinCovCoords n D.ops.cov)
    (D.mean (SpinAuxiliary.pullOutput T' (g.index o) V))
    (D.potential g (SpinAuxiliary.pullOutput T' (g.index o) V))
    (fun w => F (spinChartReadAmbient e (spinNoise D.b) D.σ w)) J z
  change inner ℝ (q x : Amb n) (if spinGood b' 3 (spinRestrict T' S' V) ∧
    (∀ y, 0 < inner ℝ (e : Amb n) (q₀ y : Amb n)) then
    χ • ∑ y ∈ Finset.univ.filter (fun y => label y = x),
      fderiv ℝ (fun w => (spinChartReadAmbient e (spinNoise D.b) D.σ w y : Amb n)) z u
    else 0) = 0
  split
  · rename_i hgood
    by_cases hχ : χ = 0
    · simp [hχ]
    rw [real_inner_smul_right, inner_sum]
    suffices hterm : ∀ y ∈ Finset.univ.filter (fun y => label y = x),
        inner ℝ (q x : Amb n) (fderiv ℝ
          (fun w => (spinChartReadAmbient e (spinNoise D.b) D.σ w y : Amb n)) z u) = 0 by
      rw [Finset.sum_eq_zero hterm, mul_zero]
    intro y hy
    have hyx := (Finset.mem_filter.mp hy).2
    have hz : ‖(spinNoise D.b)⁻¹ • Bg.spinProj e (q₀ y : Amb n)‖ ≤ D.σ ^ 20 := by
      obtain ⟨_, _, h⟩ := Bg.RescaledCutoff.proof 0
      have hzero := (h 1 2 (by norm_num)).2.2.2.1
      have hterm : Bg.descendingCutoff 1 2
        (‖(spinNoise D.b)⁻¹ • Bg.spinProj e (q₀ y : Amb n)‖ / D.σ ^ 16) ≠ 0 := by
        intro hz
        apply hχ
        exact Finset.prod_eq_zero (Finset.mem_univ y) hz
      have hlt : ‖(spinNoise D.b)⁻¹ • Bg.spinProj e (q₀ y : Amb n)‖ <
          2 * D.σ ^ 16 := by
        apply (div_lt_iff₀ (by positivity : 0 < D.σ ^ 16)).mp
        exact lt_of_not_ge (fun hle => hterm (hzero _ hle))
      have hpow : D.σ ^ 16 * 2 ≤ D.σ ^ 20 := by
        rw [show (20 : ℕ) = 16 + 4 by decide, pow_add]
        have h4 : 2 ≤ D.σ ^ 4 := by nlinarith [sq_nonneg (D.σ ^ 2 - 4)]
        gcongr
      linarith
    have hread := SpinContraction.chart_readout_recovers e q₀ y (by linarith) hg.ne'
      (by rwa [abs_of_pos hg]) (hgood.2 y).le hz
    have hread' : spinChartReadAmbient e (spinNoise D.b) D.σ z y = q x := by
      exact hread.trans (by simp [q₀,hyx])
    rw [← hread']
    exact readout_tangent e hg.le (by linarith) hsmall y z u
  · simp

end SigmaModel.SpinDivergence
