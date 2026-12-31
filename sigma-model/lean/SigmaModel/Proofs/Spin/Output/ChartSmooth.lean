module

public import SigmaModel.Proofs.Spin.Output.Readout
public import SigmaModel.Proofs.Spin.Output.ActionSmooth
import SigmaModel.Proofs.Loc.ActionDerivative.Ambient
import SigmaModel.Proofs.Loc.History.Transition
import SigmaModel.Proofs.Obs.Law.BlockKernel

/-! Smoothness of the frozen-pole potential in SpinOutputRegular, L3297–L3302, L5213. -/

public section

namespace SigmaModel.SpinOutput

open scoped Matrix

private theorem chart_area_smooth {X : Type} [Fintype X] {n : ℕ}
    (e : Sph n) {g σ : ℝ} (hg : 0 ≤ g) (hσ : 0 < σ) (hsmall : g * (2 * σ ^ 20) < 1) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : X × Fin n → ℝ =>
      (∑ x : X, Real.log (1 - g ^ 2 * ‖spinChartClip σ (spinChartProject e z x)‖ ^ 2)) / 2) := by
  apply ContDiff.div_const
  apply ContDiff.sum
  intro x _
  have hc := (clip_properties e hσ).1.comp (chart_project_smooth e x)
  apply ContDiff.log (contDiff_const.sub (contDiff_const.mul
    (ContDiff.norm_sq (𝕜 := ℝ) hc)))
  intro z
  have h := (mul_le_mul_of_nonneg_left
    ((clip_properties e hσ).2.1 (spinChartProject e z x)) hg).trans_lt hsmall
  change 1 - g ^ 2 * ‖spinChartClip σ (spinChartProject e z x)‖ ^ 2 ≠ 0
  rw [← mul_pow]
  nlinarith [mul_nonneg hg (norm_nonneg (spinChartClip σ (spinChartProject e z x)))]

private theorem chart_quadratic_smooth {I : Type} [Fintype I] {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    (H : Matrix I I ℝ) (q z : P → I → ℝ)
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hz : ContDiff ℝ (⊤ : ℕ∞) z) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p => spinChartQuadratic H (q p) (z p)) := by
  unfold spinChartQuadratic
  have hq' (i : I) : ContDiff ℝ (⊤ : ℕ∞) (fun p => q p i) := contDiff_pi.mp hq i
  have hz' (i : I) : ContDiff ℝ (⊤ : ℕ∞) (fun p => z p i) := contDiff_pi.mp hz i
  exact ContDiff.sub (ContDiff.div_const (ContDiff.sum fun i _ =>
    ContDiff.sum fun j _ => ContDiff.mul (ContDiff.mul (hz' i) contDiff_const) (hz' j)) _)
    (ContDiff.sum fun i _ => ContDiff.mul (hz' i) (hq' i))

private theorem clipped_array_smooth {X : Type} [Fintype X] {n : ℕ}
    (e : Sph n) {σ : ℝ} (hσ : 0 < σ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : X × Fin n → ℝ => fun i : X × Fin n =>
      (spinChartClip σ (spinChartProject e z i.1) : Amb n) i.2) := by
  apply contDiff_pi.mpr
  intro i
  exact (EuclideanSpace.proj i.2).contDiff.comp ((Bg.SpinTangent e).subtypeL.contDiff.comp
    ((clip_properties e hσ).1.comp (chart_project_smooth e i.1)))

private theorem fixed_source_smooth {L r n : ℕ} [NeZero L] {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    (D : SpinAuxiliary L r n) (e : Sph n) (v : P → Config ((spinAux L r).Grp 1) n)
    (hv : ContDiff ℝ (⊤ : ℕ∞) (fun p => Bg.ambientConfig (v p)))
    (hpole : ∀ p, SpinAuxiliary.pole (v p) = e) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p => fun i : (spinAux L r).Grp 0 × Fin n =>
      ∑ y, D.ops.avg y i.1 * D.coords (v p) y i.2) := by
  apply contDiff_pi.mpr
  intro i
  apply ContDiff.sum
  intro y _
  apply contDiff_const.mul
  have hd : ContDiff ℝ (⊤ : ℕ∞) (fun p => D.coords (v p) y) := by
    simp only [SpinAuxiliary.coords, hpole, ← project_coe]
    exact (((Bg.SpinTangent e).subtypeL.contDiff.comp (project e).contDiff).comp
      (contDiff_pi.mp hv y)).const_smul _
  exact (EuclideanSpace.proj i.2).contDiff.comp hd

private theorem transition_ambient_eq {n : ℕ} (X : TorusChain) (g : StepGrid) (b : ℝ)
    (q : Config (X.Grp 0) n) (v : Config (X.Grp 1) n) :
    LocDerivative.ambientTransition X g b 0 (Bg.ambientConfig v, Bg.ambientConfig q) =
      X.locTransition (fun _ => g) (fun _ => b) 0 q v := by
  classical
  unfold LocDerivative.ambientTransition TorusChain.locTransition
  apply Finset.prod_congr rfl
  intro y _
  apply LocDerivative.blockKernel_congr
  intro k hk
  rfl

private theorem fixed_cost_smooth {n : ℕ} {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    (X : TorusChain) (b : ℝ) (g : StepGrid) (A : ℕ → ℝ)
    (hn : 2 ≤ n) (hg : g.IsRegular A) (hb : 0 < b)
    (q : P → Config (X.Grp 0) n) (v : P → Config (X.Grp 1) n)
    (hq : ContDiff ℝ (⊤ : ℕ∞) (fun p => Bg.ambientConfig (q p)))
    (hv : ContDiff ℝ (⊤ : ℕ∞) (fun p => Bg.ambientConfig (v p))) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p => -Real.log (X.locTransition
      (fun _ => g) (fun _ => b) 0 (q p) (v p))) := by
  have hs : ContDiff ℝ (⊤ : ℕ∞) (LocDerivative.ambientTransition (n := n) X g b 0) :=
    LocDerivative.ambientTransition_smooth X BlockKernel.proof hn hg hb 0
  have hc := hs.comp (hv.prodMk hq)
  have ht : ContDiff ℝ (⊤ : ℕ∞) (fun p => X.locTransition
      (fun _ => g) (fun _ => b) 0 (q p) (v p)) := by
    simpa only [Function.comp_def, transition_ambient_eq] using hc
  exact (ht.log fun p => (LocHistoryProof.transition_pos X (fun _ => g)
    (fun _ => b) BlockKernel.proof A hn 0 hg hb (q p) (v p)).ne').neg

/-- Smoothness of the chart potential along any smooth parameter with fixed pole. -/
theorem fixed_potential_smooth {L r n : ℕ} [NeZero L] {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    (D : SpinAuxiliary L r n) (e : Sph n) (g : StepGrid) (A : ℕ → ℝ)
    (hn : 2 ≤ n) (hg : g.IsRegular A) (hb : 0 < D.b) (hσ : 0 < D.σ)
    (hsmall : spinNoise D.b * (2 * D.σ ^ 20) < 1)
    (U : ((spinAux L r).Grp 0 → Amb n) → ℝ) (hU : ContDiff ℝ (⊤ : ℕ∞) U)
    (hact : ∀ q, U (Bg.ambientConfig q) = D.action q)
    (z : P → (spinAux L r).Grp 0 × Fin n → ℝ)
    (v : P → Config ((spinAux L r).Grp 1) n)
    (hz : ContDiff ℝ (⊤ : ℕ∞) z)
    (hv : ContDiff ℝ (⊤ : ℕ∞) (fun p => Bg.ambientConfig (v p)))
    (hpole : ∀ p, SpinAuxiliary.pole (v p) = e) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p => D.potential g (v p) (z p)) := by
  let X := spinAux L r
  have hg₀ : 0 ≤ spinNoise D.b := by unfold spinNoise; positivity
  let q := fun p => spinChartReadAmbient e (spinNoise D.b) D.σ (z p)
  have hq : ContDiff ℝ (⊤ : ℕ∞) (fun p => Bg.ambientConfig (q p)) :=
    (chart_readout_smooth e hg₀ hσ hsmall).comp hz
  have hW := fixed_cost_smooth X D.b g A hn hg hb q v hq hv
  have harea := (chart_area_smooth (X := X.Grp 0) e hg₀ hσ hsmall).comp hz
  have hquad := chart_quadratic_smooth (spinCovCoords n (D.ops.gram (X.per 0).step D.c₀))
    (fun p i => ∑ y, D.ops.avg y i.1 * D.coords (v p) y i.2)
    (fun p i => (spinChartClip D.σ (spinChartProject e (z p) i.1) : Amb n) i.2)
    (fixed_source_smooth D e v hv hpole) ((clipped_array_smooth e hσ).comp hz)
  have he (p : P) : D.potential g (v p) (z p) =
    U (Bg.ambientConfig (q p)) +
      (-Real.log (X.locTransition (fun _ => g) (fun _ => D.b) 0 (q p) (v p))) +
      (∑ x : X.Grp 0, Real.log (1 - spinNoise D.b ^ 2 *
        ‖spinChartClip D.σ (spinChartProject e (z p) x)‖ ^ 2)) / 2 -
      spinChartQuadratic (spinCovCoords n (D.ops.gram (X.per 0).step D.c₀))
        (fun i => ∑ y, D.ops.avg y i.1 * D.coords (v p) y i.2)
        (fun i => (spinChartClip D.σ (spinChartProject e (z p) i.1) : Amb n) i.2) := by
    simp only [SpinAuxiliary.potential, spinChartPotentialAmbient, hpole, q, hact]
    rfl
  simp_rw [he]
  exact (((hU.comp hq).add hW).add harea).sub hquad

theorem reduced_potential_smooth {L r n : ℕ} [NeZero L]
    (D : SpinAuxiliary L r n) (e : Sph n) (g : StepGrid) (A : ℕ → ℝ)
    (hn : 2 ≤ n) (hg : g.IsRegular A) (hb : 0 < D.b) (hσ : 0 < D.σ)
    (hsmall : spinNoise D.b * (2 * D.σ ^ 20) < 1)
    (U : ((spinAux L r).Grp 0 → Amb n) → ℝ) (hU : ContDiff ℝ (⊤ : ℕ∞) U)
    (hact : ∀ q, U (Bg.ambientConfig q) = D.action q) :
    ContDiff ℝ (⊤ : ℕ∞) (D.reducedPotential g e) := by
  let X := spinAux L r
  let P := (X.Grp 0 × Fin n → ℝ) × (X.Grp 1 × Fin n → ℝ)
  let v := fun p : P => D.outputAt e p.2
  have hnoise : 0 ≤ spinNoise D.b := by unfold spinNoise; positivity
  have hv : ContDiff ℝ (⊤ : ℕ∞) (fun p => Bg.ambientConfig (v p)) :=
    (fixed_outputAt_smooth D e hnoise hσ hsmall).comp contDiff_snd
  have hpole (p : P) : SpinAuxiliary.pole (v p) = e := by
    simp [v, SpinAuxiliary.pole, SpinAuxiliary.outputAt]
  have h1 := fixed_potential_smooth D e g A hn hg hb hσ hsmall U hU hact
    Prod.fst v contDiff_fst hv hpole
  change ContDiff ℝ (⊤ : ℕ∞) (fun p : P =>
    D.potential g (v p) p.1 - D.potential g (v p) 0)
  have hzero : ContDiff ℝ (⊤ : ℕ∞) (fun p : P =>
    D.potential g (v p) 0) :=
    fixed_potential_smooth D e g A hn hg hb hσ hsmall U hU hact
      (fun _ : P => 0) v contDiff_const hv hpole
  exact h1.sub hzero

end SigmaModel.SpinOutput
