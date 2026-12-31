module

public import SigmaModel.Proofs.Spin.Source.UniformChartBudget
public import SigmaModel.Proofs.Spin.Source.OutputReadout
public import SigmaModel.Proofs.Spin.Contraction.ChartGeometry

/-!
# Full output chart at the input noise scale
L3491–L3500. The actual output window is expressed in tangent
coordinates at its centre, with the same noise as the input chart.
-/

public section

namespace SigmaModel.SpinSource

open Bg SpinContraction ObsTorus
open scoped RealInnerProductSpace

/-- The scaled projection of an output field, at the output centre. -/
@[expose] noncomputable def fullCoords {X : Type} {n : ℕ} (e : Sph n) (g : ℝ)
    (v : X → Amb n) : X × Fin n → ℝ :=
  fun j => (g⁻¹ • spinProj (e : Amb n) (v j.1) : Amb n) j.2

/-- The full output has uniform value, direction and cardinality bounds. -/
theorem full_output_bounds {n : ℕ} [NeZero n] {O : Lattice} {b' σ g J : ℝ}
    (hb' : 1 < b') (hlog : 1 ≤ Real.log b') (hlog' : Real.log b' ≤ 4 * σ) (hσ : 1 ≤ σ)
    (hg : 0 < g) (hRatio : spinNoise b' / g ≤ 2) (hJ : 1 ≤ J)
    (Y : spinWindow O (spinRadius 1 b')) (hY : Y.1 = O)
    (V : Config (spinWindow O (spinRadius 1 b')) n) (hV : spinGood b' 3 V)
    (u : spinWindow O (spinRadius 1 b') → Amb n) (hu : SpinVelocity Y b' V u) :
    let S := spinWindow O (spinRadius 1 b')
    let w := fullCoords (V Y) g (ambientConfig V)
    let h := fullCoords (V Y) g u
    let d := fun i j : S × Fin n => euclNorm (i.1.1 - j.1.1)
    let M := (spinSize Y b' J V).toReal
    (∀ y, ‖(V y : Amb n) - V Y‖ ≤ (48 * 4 ^ 12) * g * σ ^ 12) ∧
    (∀ y, ‖g⁻¹ • spinProj (V Y : Amb n) (V y : Amb n)‖ ≤ (48 * 4 ^ 12) * σ ^ 12) ∧
    (∀ y, ‖g⁻¹ • spinProj (V Y : Amb n) (u y)‖ ≤ (32 * 4 ^ 20) * σ ^ 20) ∧
    ReadoutChartBounds (0 : Matrix (S × Fin n) (S × Fin n) ℝ) w h d (Y, 0) σ
      (1 + 48 * 4 ^ 12 + 32 * 4 ^ 20 + 25 * 8 ^ 20 * n) ((1 + 2 * J) * M) := by
  intro S w h d M
  have hbnoise : 0 < spinNoise b' := by
    unfold spinNoise
    have hbpos : 0 < b' := by linarith
    positivity
  have hM : 1 ≤ M := (spinSize_chord_weight Y hbnoise (by linarith) V).1
  have hσ₀ : 0 ≤ σ := by linarith
  have hg' : spinNoise b' ≤ 2 * g := (div_le_iff₀ hg).mp hRatio
  have hd (y : S) : euclNorm (y.1 - O) ≤ 4 * Real.log b' ^ 10 :=
    (SpinLinearBounds.window_distance y).trans (by
      have H := SpinLinearBounds.radius_le_of_log_ge_one hlog
      linarith only [H])
  have hch (y : S) : ‖(V y : Amb n) - V Y‖ ≤ (48 * 4 ^ 12) * g * σ ^ 12 := by
    have H := SpinLinearBounds.chord_from_centre Y hY V hV y
    have hh := (mul_le_mul_of_nonneg_left (hd y) (by positivity :
      0 ≤ 6 * spinNoise b' * Real.log b' ^ 2))
    refine H.trans (hh.trans ?_)
    calc
      _ = 24 * spinNoise b' * Real.log b' ^ 12 := by
        rw [show Real.log b' ^ 12 = Real.log b' ^ 2 * Real.log b' ^ 10 by rw [← pow_add]]
        ring
      _ ≤ 24 * (2 * g) * (4 * σ) ^ 12 := by gcongr
      _ = _ := by ring
  have hw (y : S) : ‖g⁻¹ • spinProj (V Y : Amb n) (V y : Amb n)‖ ≤
      (48 * 4 ^ 12) * σ ^ 12 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hg.le)]
    refine (mul_le_mul_of_nonneg_left ((spinProj_chord_le _ _).trans (hch y))
      (by positivity)).trans_eq ?_
    field_simp
  have hh (y : S) : ‖g⁻¹ • spinProj (V Y : Amb n) (u y)‖ ≤ (32 * 4 ^ 20) * σ ^ 20 := by
    refine (output_projection_velocity Y b' hg V u hu y).trans ?_
    rw [hY]
    calc
      _ ≤ 2 * (4 * Real.log b' ^ 10) ^ 2 := by
        gcongr
        · exact euclNorm_nonneg _
        · exact hd y
      _ ≤ 2 * (4 * (4 * σ) ^ 10) ^ 2 := by gcongr
      _ = _ := by ring
  let K := 1 + 48 * 4 ^ 12 + 32 * 4 ^ 20 + 25 * 8 ^ 20 * (n : ℝ)
  have hK : 1 ≤ K := by
    dsimp only [K]
    linarith [show 0 ≤ 25 * 8 ^ 20 * (n : ℝ) by positivity]
  refine ⟨hch, hw, hh, ?_⟩
  refine ⟨Matrix.PosSemidef.zero, fun i => by change (0 : ℝ) ≤ K; linarith,
    fun i => euclNorm_nonneg _, ?_, ?_,
    ?_, ?_, ?_⟩
  · intro i
    have H := output_coords_size (J := J) Y V hg hbnoise (by linarith) i.1
    refine ((PiLp.norm_apply_le _ i.2).trans H).trans ?_
    have H' : J * ((spinSize Y b' J V).toReal - 1) * (spinNoise b' / g) ≤
        (1 + 2 * J) * M := by
      change J * (M - 1) * (spinNoise b' / g) ≤ _
      have hjm : 0 ≤ J * (M - 1) := by positivity
      nlinarith only [mul_le_mul_of_nonneg_left hRatio hjm, hJ, hM]
    have hd' : euclNorm (i.1.1 - Y.1) ^ 2 ≤ (1 + d (Y, 0) i) ^ 2 := by
      dsimp only [d]
      rw [← euclNorm_neg, neg_sub]
      nlinarith [euclNorm_nonneg (Y.1 - i.1.1)]
    exact mul_le_mul H' hd' (sq_nonneg _) (by positivity)
  · intro i
    have H := output_projection_velocity Y b' hg V u hu i.1
    refine ((PiLp.norm_apply_le _ i.2).trans H).trans ?_
    have hM' : 2 ≤ (1 + 2 * J) * M := by
      nlinarith only [hM, hJ, mul_nonneg (sub_nonneg.mpr hJ) (sub_nonneg.mpr hM)]
    have hd' : euclNorm (i.1.1 - Y.1) ^ 2 ≤ (1 + d (Y, 0) i) ^ 2 := by
      dsimp only [d]
      rw [← euclNorm_neg, neg_sub]
      nlinarith [euclNorm_nonneg (Y.1 - i.1.1)]
    exact mul_le_mul (hRatio.trans hM') hd' (sq_nonneg _) (by positivity)
  · intro i
    refine ((PiLp.norm_apply_le _ i.2).trans (hw i.1)).trans ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith [show 0 ≤ 25 * 8 ^ 20 * (n : ℝ) by positivity]
  · refine (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ K * σ ^ 20)).2 fun i => ?_
    refine ((PiLp.norm_apply_le _ i.2).trans (hh i.1)).trans ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    dsimp only [K]
    linarith [show 0 ≤ 25 * 8 ^ 20 * (n : ℝ) by positivity]
  · rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    have H := SpinCutoffBounds.window_card_le O (by linarith : 0 ≤ Real.log b')
    have hs : (1 + Real.log b') ^ 20 ≤ (8 * σ) ^ 20 := by
      exact pow_le_pow_left₀ (by linarith) (by linarith) _
    calc
      _ ≤ 25 * (8 * σ) ^ 20 * n := by
        gcongr
        exact H.trans (mul_le_mul_of_nonneg_left hs (by norm_num))
      _ = 25 * 8 ^ 20 * n * σ ^ 20 := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith

end SigmaModel.SpinSource
