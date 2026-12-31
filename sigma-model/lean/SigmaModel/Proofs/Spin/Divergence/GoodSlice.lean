module

public import SigmaModel.Proofs.Spin.Divergence.ResidualAssembly
public import SigmaModel.Proofs.Spin.Divergence.ScoreEstimate

/-!
# Fixed-output divergence error
L3358–L3367. The finite inverse residual controls the interior approximation.
The additional cutoff error is confined to the complement of the good event.
-/

public section

open MeasureTheory
open scoped RealInnerProductSpace ENNReal

namespace SigmaModel.SpinDivergence

open Bg LiftFlatScore
noncomputable section

variable {L r n : ℕ} [NeZero L] {G S : Type}
  [Fintype G]
variable {D : SpinAuxiliary L r n} {g : StepGrid} {V : Config ((spinAux L r).Grp 1) n}

open Classical in
theorem good_slice_residual
    (B : AuxiliaryTransfer (G := G) D g V)
    (ι : S → (spinAux L r).Grp 0) (f : (S → Amb n) → ℝ) (Mf : ℝ) (hMf : 0 ≤ Mf)
    (hM : ∀ q : Config S n, |f (ambientConfig q)| ≤ Mf)
    (A : (G → Amb n) → ℝ) (ha : ContDiff ℝ 1 B.action)
    (a : (spinAux L r).Grp 0 × Fin n → ℝ) (J : ℕ)
    (q : Config G n) (good : Prop) (m δ E : ℝ)
    (hm : 0 ≤ m) (hδ : 0 ≤ δ) (hE : 0 ≤ E) :
    let F := fun v : Config ((spinAux L r).Grp 0) n => f (fun y => v (ι y))
    let u := B.inverse F J
    let z := B.chart.coords (ambientConfig q)
    let Q := D.predict g F V
    let f₀ := f (fun y => (q (B.chart.label (ι y)) : Amb n))
    let μ := spinChartLaw (spinCovCoords n D.ops.cov) (D.mean V) (D.potential g V)
    let χ := B.chart.cutoff z
    ContDiff ℝ 1 (B.source F) →
    (∀ w i, |coordDeriv i (B.source F) w| ≤ a i) →
    ContDiff ℝ 1 u →
    |Q| ≤ Mf →
    |B.residual F J z - ∫ w, B.residual F J w ∂μ| ≤ δ*Mf →
    |fderiv ℝ B.chart.cutoff z (projectedCoords B.chart.pole (u z))| ≤ m →
    (good → (∀ x, 0 < inner ℝ (B.chart.pole : Amb n) (q (B.chart.label x) : Amb n)) ∧
      χ = 1) →
    (χ ≠ 0 → (∀ x, 0 < inner ℝ (B.chart.pole : Amb n) (q (B.chart.label x) : Amb n)) →
      |fderiv ℝ A (ambientConfig q) (B.chart.field u (ambientConfig q)) -
        fderiv ℝ B.action z (χ • projectedCoords B.chart.pole (u z))| ≤ E) →
    |f₀ - Q - B.chart.returnedDivergence A u q| ≤
      (if good then 0 else 2*Mf+m) + δ*Mf+E := by
  intro F u z Q f₀ μ χ hF hFa hu hQ hε hcut hgood hscore
  have hf₀ : |f₀| ≤ Mf := hM (fun y => q (B.chart.label (ι y)))
  by_cases hactive : χ ≠ 0 ∧ ∀ x,
      0 < inner ℝ (B.chart.pole : Amb n) (q (B.chart.label x) : Amb n)
  · have hMF (w) : |B.source F w| ≤ Mf :=
      hM (fun y => spinChartReadAmbient B.chart.pole B.chart.noise B.chart.σ w (ι y))
    have H := B.active_identity A ha F hF Mf a hMF hFa J q hactive.1 hactive.2
    have hsource : B.source F z = f₀ := by
      unfold AuxiliaryTransfer.source
      apply congrArg f
      funext y
      exact congrArg Subtype.val (B.chart.read_recovers q hactive.1 hactive.2 (ι y))
    have hmean : (∫ w, B.source F w ∂μ) = Q := by
      unfold AuxiliaryTransfer.source Q SpinAuxiliary.predict
      rw [B.pole_eq,B.noise_eq,B.sigma_eq]
      rfl
    let ε := B.residual F J z - ∫ w, B.residual F J w ∂μ
    let k := fderiv ℝ B.chart.cutoff z (projectedCoords B.chart.pole (u z))
    let s := fderiv ℝ A (ambientConfig q) (B.chart.field u (ambientConfig q)) -
      fderiv ℝ B.action z (χ • projectedCoords B.chart.pole (u z))
    change B.chart.returnedDivergence A u q =
      χ*((B.source F z-∫ w, B.source F w ∂μ)-ε)-k+s at H
    rw [hsource,hmean] at H
    rw [H,show f₀-Q-(χ*((f₀-Q)-ε)-k+s) = (1-χ)*(f₀-Q)+χ*ε+k-s by ring]
    exact residual_scalar_bound f₀ Q χ ε k s Mf m δ E hf₀ hQ
      ⟨B.chart.cutoff_nonneg _,B.chart.cutoff_le_one _⟩ hε hcut (hscore hactive.1 hactive.2)
      good (fun h => ⟨(hgood h).2,by
        dsimp only [k]
        rw [cutoff_deriv_zero_of_one B.chart z (hgood h).2,zero_apply]⟩)
  · have hg : ¬ good := fun h => hactive ⟨by rw [(hgood h).2]; norm_num,(hgood h).1⟩
    have hi : χ = 0 ∨ ¬ ∀ x, 0 < inner ℝ (B.chart.pole : Amb n)
        (q (B.chart.label x) : Amb n) := by tauto
    rw [B.chart.returned_inactive A u hu q hi,sub_zero,ite_eq_right hg]
    exact (abs_sub _ _).trans (by nlinarith [mul_nonneg hδ hMf])

end

end SigmaModel.SpinDivergence
