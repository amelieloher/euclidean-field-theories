module

public import SigmaModel.Proofs.Spin.Contraction.PointRows
public import SigmaModel.Proofs.Spin.Contraction.WindowChords

/-!
# The pointwise velocity and score bounds
L3456–L3459. The good event permits a common rotation. On every
sample, the global graph derivative and the joint-potential derivative
are bounded by fixed chart polynomials.
-/

public section

namespace SigmaModel.SpinContraction

open Bg MeasureTheory

namespace PredictionPoint

variable {L r n : ℕ} [NeZero L] {S' : Finset Lattice} {o : Lattice}
variable (P : PredictionPoint L r n (spinWindow o r) S')

/-- Chart-scale bounds for the derivative directions. -/
theorem point_velocity {B Babs Cvel : ℝ}
    (hrows : P.RowBounds B Babs) (hB : 0 < B) (hBabs : 0 ≤ Babs)
    (hσ : 1 < P.D.σ) (hg : 0 < spinNoise P.D.b)
    (hclip : |spinNoise P.D.b| * (2 * P.D.σ ^ 20) ≤ 1 / 2)
    (hlog : Real.log P.D.b ≤ 2 * P.D.σ) (hb : 1 < P.D.b)
    (hCvel : 4 * (Babs * (32 * 4 ^ 20)) + 24 * (2 * B + 1) ≤ Cvel)
    (hsmall : Cvel * (spinNoise P.D.b * P.D.σ ^ 38) ≤ 1)
    (u : S' → Amb n) (hu : SpinVelocity P.Y P.b' P.V u) :
    ∀ z ∉ P.bad, spinGood P.D.b 1 (P.q z) ∧ ∃ (R : Amb n →L[ℝ] Amb n),
      SpinSkew R ∧ ‖R‖ ≤ (2 * B + 1) * spinNoise P.D.b ∧
      ‖P.vel u z P.x‖ ≤ (2 * B + 1) * spinNoise P.D.b ∧
      (∀ y, inner ℝ (P.q z y : Amb n) (P.vel u z y - R (P.q z y)) = 0) ∧
      ∀ y, ‖P.vel u z y - R (P.q z y)‖ ≤
        (2 * B / L + Cvel * (spinNoise P.D.b * P.D.σ ^ 38)) *
          (spinNoise P.D.b * euclNorm (y.1 - P.x.1) ^ 2) := by
  intro z hz
  have hbad : ¬ ((∃ x : (spinAux L r).Grp 0,
      ‖(WithLp.toLp 2 fun j => z (x,j) : Amb n)‖ > P.D.σ ^ 18) ∨
      ¬ spinGood P.D.b 1 (P.q z)) := hz
  rw [not_or, not_not] at hbad
  obtain ⟨hZ, hgood⟩ := hbad
  let H := Babs * (32 * 4 ^ 20) * P.D.σ ^ 20
  let w (y : spinWindow o r) : Amb n := WithLp.toLp 2 fun j => z (P.inLabel y,j)
  let m := fun y => P.translatedAt u (P.inLabel y)
  have ht (y : spinWindow o r) : inner ℝ (P.q z y : Amb n) (P.vel u z y) = 0 := by
    obtain ⟨_, _, HV⟩ := site_velocity_bound n
    exact (HV P.pole (spinNoise P.D.b) P.D.σ (zero_lt_one.trans hσ) hclip
      z (P.translated u) (P.inLabel y)).1
  have hd (y : spinWindow o r) (hy : y ≠ P.x) :
      1 ≤ euclNorm (y.1 - P.x.1) := SpinCutoffBounds.one_le_distance
        (fun h => hy (Subtype.ext h))
  have hgood' : spinGood P.D.b 3 (P.q z) := by
    intro d hd
    exact (hgood d hd).trans (by
      have H : 0 ≤ spinNoise P.D.b * Real.log P.D.b ^ 2 := by positivity
      nlinarith only [H])
  have hch (y : spinWindow o r) (hy : y ≠ P.x) :
      ‖(P.q z y : Amb n) - P.q z P.x‖ ≤
        24 * spinNoise P.D.b * P.D.σ ^ 2 * euclNorm (y.1 - P.x.1) ^ 2 := by
    refine (window_chord_pair (P.q z) hgood' P.x y).trans ?_
    have h₁ : Real.log P.D.b ^ 2 ≤ 4 * P.D.σ ^ 2 := by
      have hh := pow_le_pow_left₀ (Real.log_nonneg hb.le) hlog 2
      nlinarith only [hh]
    have h₂ : euclNorm (y.1 - P.x.1) ≤ euclNorm (y.1 - P.x.1) ^ 2 := by
      nlinarith only [hd y hy]
    calc
      _ ≤ 6 * spinNoise P.D.b * (4 * P.D.σ ^ 2) * euclNorm (y.1 - P.x.1) ^ 2 := by
        gcongr
        exact ObsTorus.euclNorm_nonneg _
      _ = _ := by ring
  have hconst : 0 ≤ Babs * (32 * 4 ^ 20) := by positivity
  have hsmall' : 2 * spinNoise P.D.b * P.D.σ ^ 18 * H ≤ 1 := by
    have hh : 2 * (Babs * (32 * 4 ^ 20)) ≤ Cvel := by
      nlinarith only [hCvel, hconst, hB]
    refine (le_trans ?_ hsmall)
    dsimp only [H]
    calc
      _ = (2 * (Babs * (32 * 4 ^ 20))) * (spinNoise P.D.b * P.D.σ ^ 38) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hh (by positivity)
  obtain ⟨hR, hRn, hrem⟩ := good_chart_velocity P.x P.pole (P.q z) w m (P.vel u z)
    hg hσ hclip (fun y => le_of_not_gt (fun h => hZ ⟨P.inLabel y, h⟩))
    (fun y => hrows.translatedSup u hu (P.inLabel y)) (fun y => hrows.translatedTangent u _)
    (hrows.translatedDiff u hu) (hrows.translatedCentre u hu) ht (fun _ => rfl)
    hch hd hsmall'
  let R := spinGenerator (P.q z P.x : Amb n) (P.vel u z P.x)
  have hcen : P.vel u z P.x = R (P.q z P.x) := by
    apply sub_eq_zero.mp
    simpa [R, euclNorm] using (hrem P.x).2
  have hcv : 4 * P.D.σ ^ 18 * H + 24 * (2 * B + 1) * P.D.σ ^ 2 ≤ Cvel * P.D.σ ^ 38 := by
    have hp : P.D.σ ^ 2 ≤ P.D.σ ^ 38 := pow_le_pow_right₀ hσ.le (by decide)
    calc
      _ ≤ (4 * (Babs * (32 * 4 ^ 20)) + 24 * (2 * B + 1)) * P.D.σ ^ 38 := by
        dsimp only [H]
        have H := mul_le_mul_of_nonneg_left hp (show 0 ≤ 24 * (2 * B + 1) by positivity)
        rw [show P.D.σ ^ 38 = P.D.σ ^ 18 * P.D.σ ^ 20 by rw [← pow_add]]
        nlinarith only [H]
      _ ≤ _ := mul_le_mul_of_nonneg_right hCvel (by positivity)
  refine ⟨hgood, R, hR, hRn.trans_eq (mul_comm _ _), ?_, fun y => (hrem y).1, ?_⟩
  · rw [hcen]
    exact (R.le_opNorm (P.q z P.x : Amb n)).trans (by simpa using hRn.trans_eq (mul_comm _ _))
  · intro y
    refine (hrem y).2.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have H := mul_le_mul_of_nonneg_left hcv hg.le
    linarith only [H]

/-- The global bounds for all input graph velocities are polynomial. -/
theorem point_global_velocity {B Babs Cv : ℝ} (hrows : P.RowBounds B Babs)
    (_hBabs : 0 ≤ Babs) (hCv : 0 ≤ Cv)
    (hV : ∀ (e : Sph n) (g σ : ℝ), 0 < σ → |g| * (2 * σ ^ 20) ≤ 1 / 2 →
      ∀ (z h : Src L r n) (x : (spinAux L r).Grp 0),
      let q := spinChartReadAmbient e g σ z
      let v := siteReadoutVelocity e g σ z h x
      inner ℝ (q x : Amb n) v = 0 ∧
        ‖v‖ ≤ Cv * |g| * ‖(WithLp.toLp 2 fun j => h (x,j) : Amb n)‖)
    (hσ : 0 < P.D.σ) (hg : 0 < spinNoise P.D.b)
    (hclip : |spinNoise P.D.b| * (2 * P.D.σ ^ 20) ≤ 1 / 2)
    (u : S' → Amb n) (hu : SpinVelocity P.Y P.b' P.V u) :
    ∀ z y, inner ℝ (P.q z y : Amb n) (P.vel u z y) = 0 ∧
      ‖P.vel u z y‖ ≤ spinNoise P.D.b * (Cv * Babs * (32 * 4 ^ 20) * P.D.σ ^ 20) := by
  intro z y
  have H := hV P.pole (spinNoise P.D.b) P.D.σ hσ hclip z (P.translated u) (P.inLabel y)
  refine ⟨H.1, H.2.trans ?_⟩
  rw [abs_of_nonneg hg.le]
  exact (mul_le_mul_of_nonneg_left (hrows.translatedSup u hu _) (by positivity)).trans_eq (by ring)

end PredictionPoint

end SigmaModel.SpinContraction
