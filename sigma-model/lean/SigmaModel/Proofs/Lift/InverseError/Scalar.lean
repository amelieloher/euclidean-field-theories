module

public import SigmaModel.Proofs.Lift.InverseError.Spectral
public import SigmaModel.Proofs.Lift.InverseError.SeriesGrowth
public import SigmaModel.Proofs.Lift.InverseError.Scales
public import SigmaModel.Proofs.Lift.Gaussian.ScalarSeries
public import SigmaModel.Proofs.Tools.Jet.Conversions
public import SigmaModel.Statements.Lift.InverseError

/-!
# LiftInverseScalarError
L3919–L3924, L3944–L3948, L3981.
-/

public section

namespace SigmaModel

open Bg LiftFlatScore LiftInverseError Tools Finset Filter
open scoped Matrix

namespace LiftInverseError

private theorem score_offset {I : Type} [Fintype I] [DecidableEq I]
    (P H : Matrix I I ℝ) (linear : I → ℝ) (hP : P.PosDef) (z : I → ℝ) :
    H *ᵥ z + linear - gaussianScore (liftGaussianMean P linear) P z =
      (H - P⁻¹) *ᵥ z := by
  rw [gaussianScore, liftGaussianMean, sub_neg_eq_add, Matrix.mulVec_add,
    Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hP.det_pos.ne'.isUnit,
    Matrix.one_mulVec, Matrix.sub_mulVec]
  abel

private theorem linear_error_jet {I : Type} [Fintype I] [DecidableEq I]
    (Q : Matrix I I ℝ) (ε : ℝ) (hQ : ∀ i j, |Q i j| ≤ ε)
    (i : I) (z : I → ℝ) :
    JetAt 1 (fun y => (Q *ᵥ y) i) z
      ((Fintype.card I : ℝ) * ε * (1 + ‖z‖)) := by
  have hj (j : I) : JetAt 1 (fun y : I → ℝ => y j) z (1 + ‖z‖) := by
    let L := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) j
    refine (JetAt.linear (r := 1) L z).mono ?_
    have hn : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      (fun y => by simpa [L] using norm_le_pi_norm y j)
    calc
      _ ≤ 1 * max 1 ‖z‖ := mul_le_mul_of_nonneg_right hn (by positivity)
      _ ≤ _ := by
        rw [one_mul]
        exact max_le (by linarith [norm_nonneg z]) (by linarith [norm_nonneg z])
  have hsum := JetAt.sum univ (fun j _ =>
    ((hj j).smul (Q i j)).mono (mul_le_mul_of_nonneg_right (hQ i j) (by positivity)))
  change JetAt 1 (fun y => ∑ j, Q i j * y j) z _
  refine hsum.mono ?_
  rw [sum_const, card_univ, nsmul_eq_mul]
  ring_nf
  exact le_rfl

end LiftInverseError

theorem LiftInverseScalarError.proof : LiftInverseScalarError.Stmt := by
  intro c C B D d A a u v M hc hcC hB hu huv hM
  obtain ⟨J₀, hJ₀⟩ := exists_nat_ge ((A : ℝ) + M + 1)
  obtain ⟨U, hU⟩ := exists_nat_ge u
  obtain ⟨R, ρ, hR, hρ, hρ', hcov⟩ := covariance_error c C hc hcC
  refine ⟨J₀, ?_⟩
  intro J hJ
  obtain ⟨K₁, e₁, hK₁, hiter⟩ :=
    gaussianG0_contract_iterate_growth c⁻¹ B D 45 1 a d 0 (J + 1)
      (by positivity) hB.le
  obtain ⟨K₂, e₂, hK₂, hseries⟩ :=
    scalar_series_growth c⁻¹ B D d a 1 J (by positivity) hB.le
  let K := K₁ * B * (2 : ℝ) ^ a * B ^ (J + 1) +
    4 * B ^ 3 * K₂ * R * 2 ^ a
  have hJ' : (A : ℝ) + M + 1 ≤ J + 1 := by
    exact hJ₀.trans (by exact_mod_cast Nat.le_succ_of_le hJ)
  have hevent : ∀ᶠ b : ℝ in atTop,
      b ^ A * (B * b⁻¹) ^ (J + 1) * Real.log b ^ (e₁ + U * a) ≤
        B ^ (J + 1) * b ^ (-M) ∧
      ρ ^ (⌈Real.log b ^ 2⌉₊ + 1) ≤ b ^ (-(A + M + 1 : ℝ)) ∧
      Real.log b ^ (D + D + U + e₂ + U * a) ≤ b ∧
      max (Real.exp 2) B ≤ b := by
    have hlog := LocScore.logPower_eventually_le
      ((D + D + U + e₂ + U * a : ℕ) : ℝ) (a := 1) zero_lt_one zero_lt_one
    filter_upwards [iterate_scale_eventually_le A J (e₁ + U * a) B M hB hJ',
      geometric_log_eventually_le hρ hρ' (A + M + 1), hlog,
      eventually_ge_atTop (max (Real.exp 2) B)] with b h₁ h₂ h₃ h₄
    exact ⟨h₁, h₂, by simpa only [Real.rpow_natCast, Real.rpow_one, one_mul] using h₃, h₄⟩
  obtain ⟨b₀, hb₀⟩ := eventually_atTop.mp hevent
  refine ⟨K, max b₀ (Real.exp 2), by dsimp [K]; positivity,
    (Real.exp_lt_exp.mpr (by norm_num)).trans_le (le_max_right _ _), ?_⟩
  intro I _ _ b H linear W f hb hdata hf hfj P m score S
  obtain ⟨hscale₁, hscale₂, hscale₃, hb1⟩ := hb₀ b ((le_max_left _ _).trans hb)
  have hb2 : Real.exp 2 ≤ b := (le_max_left _ _).trans hb1
  have hbpos : 0 < b := (Real.exp_pos 2).trans_le hb2
  let s := Real.log b
  have hs : 1 ≤ s := by
    have h := Real.strictMonoOn_log.monotoneOn (Real.exp_pos 2) hbpos hb2
    rw [Real.log_exp] at h
    linarith
  have hη : 0 ≤ B * b⁻¹ := by positivity
  have hη1 : B * b⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hbpos]
    exact (le_max_right _ _).trans hb1
  obtain ⟨hH, hcard, hm, hW, hWj⟩ := hdata
  obtain ⟨hP, hdiag, hQ⟩ := hcov H s hH
  have hW₁ (i : I) (z : I → ℝ) :
      LiftFlatScore.JetAt 1 (coordDeriv i W) z (B * b⁻¹ * s ^ d) := by
    have hj := jetAt_of_liftJetLe (hWj i) (by simp : Set.univ ∈ nhds z)
    refine ⟨hj.smooth.of_le (by norm_num), fun j hj' => hj.norm_le j (by omega)⟩
  have hf₁ (z : I → ℝ) : LiftFlatScore.JetAt 1 f z
      (B * b ^ A * (1 + ‖z‖) ^ a) :=
    ⟨hf.1.contDiffAt.of_le (by simp), fun j hj => hfj j (by omega) z⟩
  have hI := hiter s (B * b ^ A) (B * b⁻¹) P m (fun z i => coordDeriv i W z) f
    hs (by positivity) hη hP.posSemidef hdiag hcard hm (by simpa using hW₁) hf₁
  have hS := hseries s (B * b ^ A) (B * b⁻¹) P m W f hs (by positivity)
    hη hη1 hP.posSemidef hdiag hcard hm hW₁ hf₁
  refine jetAt_to_liftJetLe fun z hz => ?_
  have hzU : ‖z‖ ≤ s ^ U := hz.trans
    (by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hs hU)
  have hz1 : 1 + ‖z‖ ≤ 2 * s ^ U := by linarith [one_le_pow₀ (n := U) hs]
  have hzpow : (1 + ‖z‖) ^ a ≤ 2 ^ a * s ^ (U * a) := by
    rw [pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hz1 _
  have hterm : LiftFlatScore.JetAt 1 ((spinInverseStep P m W)^[J + 1] f) z
      (K₁ * B * 2 ^ a * B ^ (J + 1) * b ^ (-M)) := by
    change ∀ z, LiftFlatScore.JetAt 1 ((spinInverseStep P m W)^[J + 1] f) z _ at hI
    refine (hI z).mono ?_
    simp only [Nat.mul_zero, Nat.add_zero]
    calc
      _ ≤ K₁ * (B * b ^ A) * (B * b⁻¹) ^ (J + 1) * s ^ e₁ *
          (2 ^ a * s ^ (U * a)) := by gcongr
      _ = K₁ * B * 2 ^ a * (b ^ A * (B * b⁻¹) ^ (J + 1) *
          s ^ (e₁ + U * a)) := by rw [pow_add]; ring
      _ ≤ _ := by rw [mul_assoc (K₁ * B * 2 ^ a)]; gcongr
  have hprod (i : I) :
      LiftFlatScore.JetAt 1 (fun y => ((H - P⁻¹) *ᵥ y) i * S y i) z
        (4 * B ^ 2 * K₂ * R * 2 ^ a * b ^ A * ρ ^ (⌈s ^ 2⌉₊ + 1) *
          s ^ (D + U + e₂ + U * a)) := by
    refine ((linear_error_jet (H - P⁻¹) _ hQ i z).mul (hS i z)).mono ?_
    calc
      _ ≤ 2 ^ (1 : ℕ) * (B * s ^ D * (R * ρ ^ (⌈s ^ 2⌉₊ + 1)) * (2 * s ^ U)) *
        (K₂ * (B * b ^ A) * s ^ e₂ * (2 ^ a * s ^ (U * a))) := by gcongr
      _ = _ := by simp only [pow_add]; ring
  have htotal := LiftFlatScore.JetAt.sum univ (fun i _ => hprod i)
  have herror : LiftFlatScore.JetAt 1
      (fun y => ∑ i, ((H - P⁻¹) *ᵥ y) i * S y i) z
      (4 * B ^ 3 * K₂ * R * 2 ^ a * b ^ (-M)) := by
    refine htotal.mono ?_
    rw [sum_const, card_univ, nsmul_eq_mul]
    calc
      _ ≤ (B * s ^ D) * (4 * B ^ 2 * K₂ * R * 2 ^ a * b ^ A *
          ρ ^ (⌈s ^ 2⌉₊ + 1) * s ^ (D + U + e₂ + U * a)) := by gcongr
      _ = (4 * B ^ 3 * K₂ * R * 2 ^ a) *
          (b ^ A * ρ ^ (⌈s ^ 2⌉₊ + 1) * s ^ (D + D + U + e₂ + U * a)) := by
        simp only [pow_add]
        ring
      _ ≤ (4 * B ^ 3 * K₂ * R * 2 ^ a) * (b ^ A * b ^ (-(A + M + 1 : ℝ)) * b) := by
        gcongr
      _ = _ := by
        congr 1
        calc
          _ = b ^ (A : ℝ) * b ^ (-(A + M + 1 : ℝ)) * b ^ (1 : ℝ) := by simp
          _ = _ := by rw [← Real.rpow_add hbpos, ← Real.rpow_add hbpos]; congr 1; ring
  have heq : (fun y => f y - coordDiv score S y - liftInverseMean P m W f J) =
      fun y => ((spinInverseStep P m W)^[J + 1] f) y -
        ∑ i, ((H - P⁻¹) *ᵥ y) i * S y i := by
    funext y
    have hy := (LiftScalarSeries.proof P H m linear W f J hP hW hf).2.2 y
    have ho (i : I) : (H *ᵥ y + linear) i - gaussianScore m P y i =
        ((H - P⁻¹) *ᵥ y) i :=
      congrFun (score_offset P H linear hP y) i
    simp only [ho] at hy
    change f y - coordDiv (fun z i => (H *ᵥ z + linear) i + coordDeriv i W z)
      (liftInverseScalar P m W f J) y - liftInverseMean P m W f J = _
    rw [hy]
    dsimp only [S]
    ring
  rw [heq]
  refine (hterm.sub herror).mono ?_
  dsimp only [K]
  ring_nf
  exact le_rfl

end SigmaModel
