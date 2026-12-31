module

public import SigmaModel.Proofs.Spin.Output.Region
public import SigmaModel.Proofs.Spin.Output.KernelBounds

/-! The polynomial logarithmic score bound in SpinOutputRegular, L5214–L5216. -/

public section

open MeasureTheory Matrix
open scoped Matrix

namespace SigmaModel.SpinOutput

theorem uniform_region_score {L r n : ℕ} [NeZero L] {S : Finset Lattice}
    (D : SpinAuxiliary L r n) (g : StepGrid) (p : S) (locate : (spinAux L r).Grp 1 → S)
    (hsite : locate 0 = p)
    (hex : D.ops.IsExact ((spinAux L r).per 0).step ((spinAux L r).per 1).step D.c₀)
    (hn : 1 ≤ n) (hσ : 1 ≤ D.σ) (hg : 0 < spinNoise D.b)
    (K N R₀ Cg : ℝ) (hK : 1 ≤ K) (hN : 1 ≤ N) (hR₀ : 0 < R₀) (hCg : 0 < Cg)
    (hcard₀ : (Fintype.card ((spinAux L r).Grp 0 × Fin n) : ℝ) ≤ N * D.σ ^ 20)
    (hcard₁ : (Fintype.card ((spinAux L r).Grp 1 × Fin n) : ℝ) ≤ N * D.σ ^ 20)
    (hpred : ∀ x, ∑ y, ‖D.ops.pred x y‖ ≤ K)
    (havg : ∀ x y, ‖D.ops.avg y x‖ ≤ K)
    (hGauss : ∀ m : (spinAux L r).Grp 0 × Fin n → ℝ,
      (∫ z, ‖z‖ ∂Bg.gaussianCoords m (spinCovCoords n D.ops.cov)) ≤
        ‖m‖ + Cg * (1 + (Fintype.card ((spinAux L r).Grp 0 × Fin n) : ℝ)) *
          (1 + Real.sqrt K))
    (hW : ∀ e : Sph n, ContDiff ℝ (⊤ : ℕ∞) (D.reducedPotential g e))
    (hj : ∀ e : Sph n, ∀ w : (spinAux L r).Grp 1 × Fin n → ℝ,
      ‖w‖ ≤ R₀ * D.σ ^ 12 → ∀ z, |D.reducedPotential g e (z,w)| ≤ 1)
    (q : Config S n) (hq : q ∈ poleRegion p (spinNoise D.b * (R₀ * D.σ ^ 12) / 2))
    (M : ℝ) (hM : 0 ≤ M) :
    let X := spinAux L r
    let w := fixedPoleCoords (q p) (spinNoise D.b) locate (Bg.ambientConfig q)
    let J := linearSource n D.ops.avg
    let C := spinCovCoords n D.ops.cov
    let R := R₀ * D.σ ^ 12
    let B₀ := 2 * Real.exp 2 *
      (1 + ((1 + R₀) * N * N * K) * (K * R₀ + Cg * (1 + N) * (1 + Real.sqrt K)))
    2 * M * spinChartPredict C (C *ᵥ J w) (fun z => D.reducedPotential g (q p) (z,w))
        (fun z => 1 + ((1 + R) * (Fintype.card (X.Grp 0 × Fin n) : ℝ) * ‖J‖) * ‖z‖) ≤
      B₀ * M * D.σ ^ 72 := by
  intro X w J C R B₀
  have hR : 0 < R := by dsimp only [R]; positivity
  have hw : ‖w‖ ≤ R := by
    have h := fixedPoleCoords_chord_le (q p) hg locate q
      (show 0 ≤ spinNoise D.b * R / 2 by positivity) (fun y => (hq y).le)
    change ‖w‖ ≤ _ at h
    change ‖w‖ ≤ (spinNoise D.b)⁻¹ * (spinNoise D.b * R / 2) at h
    rw [show (spinNoise D.b)⁻¹ * (spinNoise D.b * R / 2) = R / 2 by
      field_simp] at h
    linarith
  let V := q ∘ locate
  have hwe : w = fun i => D.coords V i.1 i.2 := lifted_coords_eq D q p locate hsite
  have hm : C *ᵥ J w = D.mean V := by
    change spinCovCoords n D.ops.cov *ᵥ linearSource n D.ops.avg w = _
    rw [hwe, linearSource_apply, auxiliary_mean_eq D hex V]
  have hmean : ‖C *ᵥ J w‖ ≤ K * R := by
    rw [hm]
    exact mean_norm_le D V (by linarith) hR.le hpred (by rw [← hwe]; exact hw)
  have hcardY : (Fintype.card (X.Grp 1) : ℝ) ≤ N * D.σ ^ 20 := by
    refine le_trans ?_ hcard₁
    rw [Fintype.card_prod (α := (spinAux L r).Grp 1) (β := Fin n),
      Fintype.card_fin, Nat.cast_mul]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast hn)
  have hJ := (linearSource_norm_le n D.ops.avg K (by linarith) havg).trans
    (mul_le_mul_of_nonneg_right hcardY (by linarith))
  let B := (1 + R) * (Fintype.card (X.Grp 0 × Fin n) : ℝ) * ‖J‖
  let T := K * R₀ + Cg * (1 + N) * (1 + Real.sqrt K)
  let U := (1 + R₀) * N * N * K
  have hB : B ≤ U * D.σ ^ 52 := by
    have hR' : 1 + R ≤ (1 + R₀) * D.σ ^ 12 := by
      dsimp [R]
      nlinarith [one_le_pow₀ hσ (n := 12)]
    calc
      _ ≤ (1 + R₀) * D.σ ^ 12 * (N * D.σ ^ 20) * (N * D.σ ^ 20 * K) := by
        dsimp only [B]
        gcongr
      _ = _ := by dsimp only [U]; ring
  have hmoment : (∫ z, ‖z‖ ∂Bg.gaussianCoords (C *ᵥ J w) C) ≤ T * D.σ ^ 20 := by
    have hR' : R ≤ R₀ * D.σ ^ 20 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hσ (by decide)) hR₀.le
    have hc : 1 + (Fintype.card (X.Grp 0 × Fin n) : ℝ) ≤ (1 + N) * D.σ ^ 20 := by
      nlinarith [one_le_pow₀ hσ (n := 20)]
    calc
      _ ≤ ‖C *ᵥ J w‖ + Cg * (1 + (Fintype.card (X.Grp 0 × Fin n) : ℝ)) *
          (1 + Real.sqrt K) := hGauss _
      _ ≤ K * (R₀ * D.σ ^ 20) + Cg * ((1 + N) * D.σ ^ 20) * (1 + Real.sqrt K) := by
        gcongr
        exact hmean.trans (mul_le_mul_of_nonneg_left hR' (by linarith))
      _ = _ := by dsimp only [T]; ring
  have hWm : Measurable (fun z => D.reducedPotential g (q p) (z,w)) :=
    ((hW _).continuous.comp (continuous_id.prodMk continuous_const)).measurable
  have hh := affine_score_bound C (C *ᵥ J w) _ hWm (hj _ w hw) 1 B zero_le_one
    (by dsimp only [B]; positivity) _ hmoment
  change 2 * M * spinChartPredict C (C *ᵥ J w) _ (fun z => 1 + B * ‖z‖) ≤ _
  calc
    _ ≤ 2 * M * (Real.exp 2 * (1 + B * (T * D.σ ^ 20))) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ ≤ 2 * M * (Real.exp 2 * ((1 + U * T) * D.σ ^ 72)) := by
      gcongr
      have h := mul_le_mul_of_nonneg_right hB (show 0 ≤ T * D.σ ^ 20 by positivity)
      have he : (U * D.σ ^ 52) * (T * D.σ ^ 20) = U * T * D.σ ^ 72 := by ring
      rw [he] at h
      nlinarith [one_le_pow₀ hσ (n := 72)]
    _ = _ := by dsimp only [B₀, U, T]; ring

end SigmaModel.SpinOutput
