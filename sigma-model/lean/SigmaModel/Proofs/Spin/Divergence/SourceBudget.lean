module

public import SigmaModel.Proofs.Spin.Divergence.FixedBudget
public import SigmaModel.Proofs.Spin.Divergence.CutoffBound
public import SigmaModel.Proofs.Spin.Divergence.DistanceTransfer

/-!
# Fixed-source consequences of the weighted inverse budget

L3312, L3354–L3364. The derivative data of the test control the same
inverse field, while the value bound controls its finite residual.
-/

public section

open MeasureTheory
open scoped Matrix RealInnerProductSpace ENNReal

namespace SigmaModel.SpinDivergence

open Bg LiftFlatScore LiftPushforward

noncomputable section

variable {L r n : ℕ} [NeZero L] {G S : Type} [Fintype G] [Fintype S] [DecidableEq S]
variable {D : SpinAuxiliary L r n} {g : StepGrid} {V : Config ((spinAux L r).Grp 1) n}

theorem half_geometric_sum (J : ℕ) : ∑ h ∈ Finset.range (J+1), (1/2:ℝ)^h ≤ 2 := by
  have h (J : ℕ) : ∑ h ∈ Finset.range (J+1), (1/2:ℝ)^h = 2-(1/2:ℝ)^J := by
    induction J with
    | zero => norm_num
    | succ J ih => rw [Finset.sum_range_succ,ih,pow_succ]; ring
  rw [h]
  exact sub_le_self _ (by positivity)

omit [Fintype G] in
theorem source_budget (α P₀ : ℝ) (hα : 0 < α) (hP₀ : 1 ≤ P₀)
    (W : WeightedAuxiliary (G := G) D g V α P₀ (1/2) (spinNoise D.b))
    (C : ℝ) (hC : 0 ≤ C)
    (hvel : ∀ (z v : (spinAux L r).Grp 0 × Fin n → ℝ) (x : (spinAux L r).Grp 0),
      let q := spinChartReadAmbient W.chart.pole W.chart.noise W.chart.σ z
      let d := fderiv ℝ (fun w => (spinChartReadAmbient W.chart.pole W.chart.noise
        W.chart.σ w x : Amb n)) z v
      inner ℝ (q x : Amb n) d = 0 ∧ ‖d‖ ≤ C * |W.chart.noise| * ‖siteVector x v‖)
    (ι : S → (spinAux L r).Grp 0) (f : (S → Amb n) → ℝ) (hf : SpinCOne f)
    (m : S → ℝ) (Mf : ℝ) (hMf : ∀ q : Config S n, |f (ambientConfig q)| ≤ Mf)
    (hm : ∀ y, 0 ≤ m y)
    (hsite : ∀ q : Config S n, ∀ y, spinSiteDeriv f q y ≤ ENNReal.ofReal (m y))
    (J : ℕ) :
    let B := W.toAuxiliaryTransfer
    let F := fun q : Config ((spinAux L r).Grp 0) n => f (fun y => q (ι y))
    let P := spinCovCoords n D.ops.cov
    let μ := spinChartLaw P (D.mean V) (D.potential g V)
    let u := B.inverse F J
    (ContDiff ℝ 1 (B.source F)) ∧
    (∀ z i, |coordDeriv i (B.source F) z| ≤
      C*spinNoise D.b*∑ y ∈ Finset.univ.filter (fun y => ι y = i.1), m y) ∧
    ContDiff ℝ 1 u ∧
    (|D.predict g F V| ≤ Mf) ∧
    (∀ z, |B.residual F J z - ∫ w, B.residual F J w ∂μ| ≤
      2*Mf*spinNoise D.b^(J+1)) ∧
    ∀ z x, ‖siteVector x (u z)‖ ≤
      (Real.sqrt n*P₀*2*n*C)*spinNoise D.b *
      ∑ y, (spinInverseWeight α D.σ (((spinAux L r).per 0).dist x (ι y)))⁻¹*m y := by
  intro B F P μ u
  let X := spinAux L r
  let T := X.per 0
  let γ := spinNoise D.b
  have hγ : 0 < γ := by
    change 0 < spinNoise D.b
    rw [← B.noise_eq]
    exact B.chart.noise_pos
  have hσ : 0 < D.σ := by rw [← B.sigma_eq]; linarith [B.chart.sigma_ge]
  obtain ⟨hF,hFa⟩ := source_derivative_envelope B.chart.pole B.chart.noise B.chart.σ
    B.chart.noise_pos.le (by linarith [B.chart.sigma_ge]) B.chart.small
    ι f hf m hm hsite C hC hvel
  change ContDiff ℝ 1 (B.source F) at hF
  change ∀ z i, |coordDeriv i (B.source F) z| ≤
    C*B.chart.noise*∑ y ∈ Finset.univ.filter (fun y => ι y = i.1), m y at hFa
  rw [B.noise_eq] at hFa
  have hM (z) : |B.source F z| ≤ Mf := hMf (fun y =>
    spinChartReadAmbient B.chart.pole B.chart.noise B.chart.σ z (ι y))
  have hu := B.source_inverse_smooth F hF Mf _ hM hFa J
  have hr := inverse_residual_bound P (D.mean V) (D.potential g V) (B.source F)
    B.cov_posDef (B.potential_smooth.of_le (by decide)) hF.continuous.measurable
    Mf B.potential_bound B.s hM B.potential_bounded B.score_bound J
  change IsProbabilityMeasure μ ∧ |∫ z, B.source F z ∂μ| ≤ Mf ∧
    ∀ z, |B.residual F J z - ∫ w, B.residual F J w ∂μ| ≤
      2*Mf*(∑ i, B.s i*(Real.pi/2)*Real.sqrt (P i i))^(J+1) at hr
  have hMean : |D.predict g F V| ≤ Mf := by
    have he : (fun z => B.source F z) =
        fun z => F (spinChartReadAmbient (SpinAuxiliary.pole V) γ D.σ z) := by
      simp [AuxiliaryTransfer.source,B.pole_eq,B.noise_eq,B.sigma_eq,γ]
    change |∫ z, F (spinChartReadAmbient (SpinAuxiliary.pole V) γ D.σ z) ∂μ| ≤ Mf
    rw [← he]
    exact hr.2.1
  have hK : 0 ≤ ∑ i, B.s i*(Real.pi/2)*Real.sqrt (P i i) :=
    Finset.sum_nonneg fun i _ => mul_nonneg
      (mul_nonneg ((abs_nonneg _).trans (B.score_bound 0 i)) (by positivity)) (Real.sqrt_nonneg _)
  refine ⟨hF,hFa,hu,hMean,fun z => (hr.2.2 z).trans ?_,fun z x => ?_⟩
  · exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hK W.neumann_factor _) (by linarith [(abs_nonneg _).trans (hM 0)])
  · have hdiag (x : X.Grp 0) : T.dist x x = 0 := le_antisymm
      (by simpa [euclNorm] using ObsTorus.dist_le T (z := 0) (by simp : T.proj 0 = x-x))
      (Tools.dist_nonneg _ _ _)
    have H := inverse_site_envelope T.dist (Tools.dist_nonneg _) hdiag (Tools.dist_triangle _) α D.σ
      hα hσ P (D.mean V) (D.potential g V) (B.source F) B.s B.H P₀ (1/2) (C*γ)
      B.cov_posDef (zero_le_one.trans hP₀) (by norm_num) (mul_nonneg hC hγ.le)
      B.potential_smooth hF B.score_bound B.hess_bound ι m hm hFa
      W.weight_cov W.weight_inverse J z x
    refine H.trans ?_
    have hm₀ : 0 ≤ ∑ y,
        (spinInverseWeight α D.σ (T.dist x (ι y)))⁻¹*m y := Finset.sum_nonneg fun y _ =>
      mul_nonneg (inv_nonneg.mpr
        ((weight_ge_one hα.le (Tools.dist_nonneg _ _ _)).trans' zero_le_one))
        (hm y)
    calc
      _ ≤ Real.sqrt n*P₀*2*n*(C*γ)*
          ∑ y, (spinInverseWeight α D.σ (T.dist x (ι y)))⁻¹*m y := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (half_geometric_sum J)
            (by positivity)) (by positivity)) (mul_nonneg hC hγ.le)) hm₀
      _ = _ := by ring

theorem projected_site_norm {X : Type} [Fintype X] {n : ℕ} (e : Sph n)
    (z : X × Fin n → ℝ) (x : X) :
    ‖siteVector x (projectedCoords e z)‖ ≤ ‖siteVector x z‖ := by
  have he : siteVector x (projectedCoords e z) = ambientProj e (siteVector x z) := by
    ext j
    rw [siteVector_apply,projected_coords_apply,ambientProj_apply]
    simp [spinProj,siteVector_apply]
  rw [he]
  exact SpinOutput.project_norm_le e _

/-- Summing nonnegative source weights on a finite set is controlled by
their overall maximum. -/
theorem source_sum_le {S : Type} [Fintype S] (m : S → ℝ) :
    ∑ y, m y ≤ (Fintype.card S : ℝ) * sSup (insert 0 (Set.range m)) := by
  have hb : BddAbove (insert 0 (Set.range m)) :=
    ((Set.finite_range m).insert 0).bddAbove
  calc
    _ ≤ ∑ _ : S, sSup (insert 0 (Set.range m)) := Finset.sum_le_sum fun y _ =>
      le_csSup hb (Set.mem_insert_of_mem _ (Set.mem_range_self _))
    _ = _ := by simp

theorem source_sup_nonneg {S : Type} [Fintype S] (m : S → ℝ) :
    0 ≤ sSup (insert 0 (Set.range m)) :=
  le_csSup (((Set.finite_range m).insert 0).bddAbove) (Set.mem_insert _ _)

end

end SigmaModel.SpinDivergence
