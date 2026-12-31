module

public import SigmaModel.Proofs.Pin.Source.ChartLinear
import SigmaModel.Proofs.Pin.Source.AffineProduct
import SigmaModel.Proofs.Tools.TorusDist.Distance
import SigmaModel.Proofs.Lift.Velocity.Box
import SigmaModel.Proofs.Spin.Linear.Window

/-! L4430–L4434, L4495–L4502: assembly of the constant and affine chart
coefficients from an affine rotation expansion. -/

public section

open scoped Matrix
open ContinuousLinearMap

namespace SigmaModel.PinSourceChart

open Bg LiftFlat LiftVelocity

noncomputable section

variable {n L : ℕ} [NeZero L] (D : LiftStepData n L)

/-- Affine coefficient data in a fixed pair of input and output coordinate arrays. -/
structure AffineData (I Z W : Type) where
  leading : I → ℝ
  offset : I → ℝ
  input : Matrix I Z ℝ
  output : Matrix I W ℝ

variable {I Z W : Type} [Fintype Z] [Fintype W]

@[expose] def AffineData.firstOrder (A : AffineData I Z W) (p : (W → ℝ) × (Z → ℝ)) : I → ℝ :=
  A.offset + A.input *ᵥ p.2 + A.output *ᵥ p.1

abbrev RotationData := AffineData (LiftLabel ((liftAux L D.strength).Grp 0) n)
  D.InputCoord D.OutputCoord

abbrev ChartData := AffineData D.InputCoord D.InputCoord D.OutputCoord

/-- Compose the first two coefficients of the rotation expansion with those of
the chart multiplier. -/
@[expose] def transform (e : Sph n) (A : RotationData D) : ChartData D where
  leading a := ∑ τ, baseCoeff D e a τ * A.leading (a.1, τ)
  offset a := ∑ τ, baseCoeff D e a τ * A.offset (a.1, τ)
  input a b := ∑ τ, (baseCoeff D e a τ * A.input (a.1, τ) b +
    inputSlope D e a τ b * A.leading (a.1, τ))
  output a b := ∑ τ, (baseCoeff D e a τ * A.output (a.1, τ) b +
    outputSlope D e a τ b * A.leading (a.1, τ))

/-- The first-order transformed polynomial is exactly the coefficient of the
first power of the noise in the product. -/
theorem transform_firstOrder (e : Sph n) (A : RotationData D) (p : D.CommonCoords)
    (a : D.InputCoord) :
    (transform D e A).firstOrder p a =
      ∑ τ, (baseCoeff D e a τ * A.firstOrder p (a.1, τ) +
        slope D e a τ p * A.leading (a.1, τ)) := by
  classical
  simp only [AffineData.firstOrder, transform, Pi.add_apply, Matrix.mulVec, dotProduct,
    Finset.sum_add_distrib, add_mul, Finset.sum_mul, slope_apply, mul_add, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := D.InputCoord)),
    Finset.sum_comm (s := Finset.univ (α := D.OutputCoord))]
  rw [Finset.sum_comm (s := Finset.univ (α := D.InputCoord)),
    Finset.sum_comm (s := Finset.univ (α := D.OutputCoord))]
  have h₁ : (∑ τ, ∑ b, baseCoeff D e a τ * A.input (a.1, τ) b * p.2 b) =
      ∑ τ, ∑ b, baseCoeff D e a τ * (A.input (a.1, τ) b * p.2 b) := by
    simp only [mul_assoc]
  have h₂ : (∑ τ, ∑ b, baseCoeff D e a τ * A.output (a.1, τ) b * p.1 b) =
      ∑ τ, ∑ b, baseCoeff D e a τ * (A.output (a.1, τ) b * p.1 b) := by
    simp only [mul_assoc]
  have h₃ : (∑ τ, ∑ b, inputSlope D e a τ b * A.leading (a.1, τ) * p.2 b) =
      ∑ τ, ∑ b, inputSlope D e a τ b * p.2 b * A.leading (a.1, τ) := by
    exact Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun b _ => by ring
  have h₄ : (∑ τ, ∑ b, outputSlope D e a τ b * A.leading (a.1, τ) * p.1 b) =
      ∑ τ, ∑ b, outputSlope D e a τ b * p.1 b * A.leading (a.1, τ) := by
    exact Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun b _ => by ring
  rw [h₁, h₂, h₃, h₄]
  abel

/-- The input derivative of the multiplier is sitewise, so the diagram's
diameter weight is preserved when transporting the leading coefficients. -/
theorem transform_decay (e : Sph n) (A : RotationData D)
    (S : PinSource ((liftAux L D.strength).Grp 1) n)
    {B K rate : ℝ} (hB : 1 ≤ B) (hK : 0 ≤ K)
    (hjet : ∀ (τ : RotPlane n) (i : Fin n),
      LiftFlatScore.JetAt 2 (fun p => actionCoeff p τ i) ((e : Amb n), 0, 0) B)
    (hU : ∀ a, |A.leading a| ≤ K * Real.exp (-rate * D.pinDiameter S a.1 a.1))
    (hM : ∀ a b, |A.input a b| ≤ K * Real.exp (-rate * D.pinDiameter S a.1 b.1)) :
    let C := 2 * (Fintype.card (RotPlane n) : ℝ) * B * K
    (∀ a, |(transform D e A).leading a| ≤ C * Real.exp (-rate * D.pinDiameter S a.1 a.1)) ∧
    (∀ a b, |(transform D e A).input a b| ≤ C * Real.exp (-rate * D.pinDiameter S a.1 b.1)) := by
  classical
  dsimp only
  have hbase (a : D.InputCoord) (τ : RotPlane n) : |baseCoeff D e a τ| ≤ B := by
    simpa only [baseCoeff, norm_iteratedFDeriv_zero, Real.norm_eq_abs] using
      (hjet τ a.2).norm_le 0 (by omega)
  have hder (a : D.InputCoord) (τ : RotPlane n) :
      ‖fderiv ℝ (fun p => actionCoeff p τ a.2) (e, 0, 0)‖ ≤ B := by
    simpa only [norm_iteratedFDeriv_one] using (hjet τ a.2).norm_le 1 (by omega)
  constructor
  · intro a
    let w := Real.exp (-rate * D.pinDiameter S a.1 a.1)
    have hw : 0 ≤ w := (Real.exp_pos _).le
    change |∑ τ, baseCoeff D e a τ * A.leading (a.1, τ)| ≤ _
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ : RotPlane n, B * (K * w) := by
        apply Finset.sum_le_sum
        intro τ _
        rw [abs_mul]
        exact mul_le_mul (hbase a τ) (hU (a.1, τ)) (abs_nonneg _) (by linarith)
      _ ≤ _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        change _ ≤ 2 * (Fintype.card (RotPlane n) : ℝ) * B * K * w
        nlinarith [show 0 ≤ (Fintype.card (RotPlane n) : ℝ) * B * K * w by positivity]
  · intro a b
    let w := Real.exp (-rate * D.pinDiameter S a.1 b.1)
    have hw : 0 ≤ w := (Real.exp_pos _).le
    change |∑ τ, (baseCoeff D e a τ * A.input (a.1, τ) b +
        inputSlope D e a τ b * A.leading (a.1, τ))| ≤ _
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ : RotPlane n, 2 * B * K * w := by
        apply Finset.sum_le_sum
        intro τ _
        refine (abs_add_le _ _).trans ?_
        have h₁ : |baseCoeff D e a τ * A.input (a.1, τ) b| ≤ B * (K * w) := by
          rw [abs_mul]
          exact mul_le_mul (hbase a τ) (hM (a.1, τ) b) (abs_nonneg _) (by linarith)
        obtain ⟨hb, hz⟩ := inputSlope_bound D e a b τ (by linarith : 0 ≤ B) (hder a τ)
        have h₂ : |inputSlope D e a τ b * A.leading (a.1, τ)| ≤ B * (K * w) := by
          by_cases hab : a.1 = b.1
          · rw [abs_mul]
            apply mul_le_mul hb _ (abs_nonneg _) (by linarith)
            dsimp [w]
            rw [← hab]
            exact hU (a.1, τ)
          · rw [hz hab, zero_mul, abs_zero]
            positivity
        linarith
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        dsimp [w]
        ring

/-- The leading chart coefficient vanishes for a predicted vertical array. -/
theorem transform_vertical (e : Sph n) (A : RotationData D)
    (a : LiftLabel ((liftAux L D.strength).Grp 1) n)
    (hU : A.leading =
      D.chartPrediction (fun _ => e) (fun _ => e) *ᵥ pinVertical (fun _ => e) (pinBasis a)) :
    (transform D e A).leading = 0 := by
  funext x
  simp only [transform, hU, LiftStepData.chartPrediction, Pi.zero_apply, baseCoeff]
  exact vertical_base_zero _ e (pinBasis a) x.1 x.2

/-- The quadratic error of the rotation expansion remains quadratic after
multiplying by the local chart coefficients. Dividing by the noise then gives
the first-order chart error. -/
theorem transform_error (e : Sph n) (A : RotationData D)
    (S : PinSource ((liftAux L D.strength).Grp 1) n) (p : D.CommonCoords)
    {B R K H : ℝ} (hB : 1 ≤ B) (hR : 0 ≤ R) (hK : 0 ≤ K) (hH : 0 ≤ H)
    (hs : 0 < Real.log D.strength) (hg : 0 < spinNoise D.strength)
    (hgR : spinNoise D.strength * R ≤ 1 / 4)
    (hclip : R ≤ Real.log D.strength ^ 60)
    (hp : ∀ x, ‖localExtract D x p‖ ≤ R)
    (hjet : ∀ u v : Amb n, ‖u‖ ≤ 1 / 2 → ‖v‖ ≤ 1 / 2 → ∀ τ i,
      LiftFlatScore.JetAt 2 (fun q => actionCoeff q τ i) (e, u, v) B)
    (hU : ‖A.leading‖ ≤ K) (hA : ‖A.firstOrder p‖ ≤ H)
    (hF : ‖pinSource D.uncut (D.commonRead e p).1 (D.commonRead e p).2 S -
      (A.leading + spinNoise D.strength • A.firstOrder p)‖ ≤
        K * spinNoise D.strength ^ 2) :
    let V := D.chart.outputAt e p.1
    let Q := D.chart.commonFrame e V
    let g := spinNoise D.strength
    let f := Qᵀ *ᵥ D.pinChartSource V S (Q *ᵥ p.2)
    ‖f - (g⁻¹ • (transform D e A).leading + (transform D e A).firstOrder p)‖ ≤
      (Fintype.card (RotPlane n) : ℝ) * B * g * (K + K * R ^ 2 + 2 * H * R) := by
  classical
  dsimp only
  let g := spinNoise D.strength
  let V := D.chart.outputAt e p.1
  let Q := D.chart.commonFrame e V
  let F := pinSource D.uncut (D.commonRead e p).1 (D.commonRead e p).2 S
  let f := Qᵀ *ᵥ D.pinChartSource V S (Q *ᵥ p.2)
  let C := transform D e A
  have hlocal (x : (liftAux L D.strength).Grp 0) :
      ‖coordinatesAt p.1 (D.chart.parent x)‖ ≤ R ∧ ‖coordinatesAt p.2 x‖ ≤ R := by
    have hh := hp x
    rw [localExtract_apply] at hh
    exact max_le_iff.mp ((le_max_right _ _).trans hh)
  have hu (x : (liftAux L D.strength).Grp 0) :
      ‖g • coordinatesAt p.1 (D.chart.parent x)‖ ≤ 1 / 4 := by
    rw [norm_smul, Real.norm_of_nonneg hg.le]
    exact (mul_le_mul_of_nonneg_left (hlocal x).1 hg.le).trans hgR
  have hv (x : (liftAux L D.strength).Grp 0) :
      ‖g • coordinatesAt p.2 x‖ ≤ 1 / 4 := by
    rw [norm_smul, Real.norm_of_nonneg hg.le]
    exact (mul_le_mul_of_nonneg_left (hlocal x).2 hg.le).trans hgR
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro a
  let t := fun τ => actionCoeff (e, g • coordinatesAt p.1 (D.chart.parent a.1),
      g • coordinatesAt p.2 a.1) τ a.2
  have hf : f a = g⁻¹ * ∑ τ, t τ * F (a.1, τ) :=
    chartSource_eq D e S p hs hu hv (fun x => (hlocal x).2.trans hclip) a
  have herr (τ : RotPlane n) :
      |t τ * F (a.1, τ) - (baseCoeff D e a τ * A.leading (a.1, τ) +
        g * (baseCoeff D e a τ * A.firstOrder p (a.1, τ) +
          slope D e a τ p * A.leading (a.1, τ)))| ≤
        B * g ^ 2 * (K + K * R ^ 2 + 2 * H * R) := by
    obtain ⟨ht, ht₁, htErr⟩ := scaled_coeff_taylor D e a τ hB hg.le
      (hgR.trans (by norm_num)) (fun u v hu hv => hjet u v hu hv τ a.2) p (hp a.1)
    apply affine_product_error hg.le hR (by linarith : 0 ≤ B) hH ht ht₁ htErr
    · exact (norm_le_pi_norm A.leading (a.1, τ)).trans hU
    · exact (norm_le_pi_norm (A.firstOrder p) (a.1, τ)).trans hA
    · exact (norm_le_pi_norm _ (a.1, τ)).trans hF
    · exact hgR.trans (by norm_num)
  have he : f a - (g⁻¹ * C.leading a + C.firstOrder p a) =
      g⁻¹ * ∑ τ, (t τ * F (a.1, τ) - (baseCoeff D e a τ * A.leading (a.1, τ) +
        g * (baseCoeff D e a τ * A.firstOrder p (a.1, τ) +
          slope D e a τ p * A.leading (a.1, τ)))) := by
    rw [hf, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    change _ - (g⁻¹ * (transform D e A).leading a +
      (transform D e A).firstOrder p a) = _
    rw [transform_firstOrder]
    simp only [transform]
    have hgg : g ≠ 0 := hg.ne'
    field_simp [hgg]
  change |f a - (g⁻¹ * C.leading a + C.firstOrder p a)| ≤ _
  rw [he, abs_mul, abs_inv, abs_of_nonneg hg.le]
  calc
    _ ≤ g⁻¹ * ∑ τ, |t τ * F (a.1, τ) - (baseCoeff D e a τ * A.leading (a.1, τ) +
        g * (baseCoeff D e a τ * A.firstOrder p (a.1, τ) +
          slope D e a τ p * A.leading (a.1, τ)))| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ g⁻¹ * ∑ _ : RotPlane n, B * g ^ 2 * (K + K * R ^ 2 + 2 * H * R) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun τ _ => herr τ) (by positivity)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change _ = (Fintype.card (RotPlane n) : ℝ) * B * g * _
      field_simp

/-- The source diameter is nonnegative. -/
theorem diameter_nonneg (S : PinSource ((liftAux L D.strength).Grp 1) n)
    (x y : (liftAux L D.strength).Grp 0) : 0 ≤ D.pinDiameter S x y := by
  have h := Tools.dist_nonneg ((liftAux L D.strength).per 0) x y
  cases S with
  | inl a => exact h.trans (le_max_left _ _)
  | inr a =>
      rcases a with ⟨a, b⟩
      exact h.trans ((le_max_left _ _).trans (le_max_left _ _))

/-- Choose the strength threshold for the small chart, uniformly in the
auxiliary-period size. -/
theorem chart_scale (n : ℕ) : ∃ b₀ : ℝ, Real.exp 1 < b₀ ∧ ∀ b ≥ b₀,
    1 ≤ Real.log b ∧ 0 < spinNoise b ∧
    spinNoise b * ((n + 1 : ℝ) * Real.log b ^ 55) ≤ 1 / 4 ∧
    (n + 1 : ℝ) * Real.log b ^ 55 ≤ Real.log b ^ 60 := by
  obtain ⟨b₁, hb₁, h⟩ := SpinLinearBounds.eventual_noise_log_pow_small 55
    (ε := 1 / (4 * (n + 1 : ℝ))) (by positivity)
  refine ⟨max b₁ (Real.exp (n + 2 : ℝ)), ?_, ?_⟩
  · have hn : (1 : ℝ) < n + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact (Real.exp_lt_exp.mpr hn).trans_le (le_max_right _ _)
  intro b hb
  have hb₂ := (le_max_left b₁ (Real.exp (n + 2 : ℝ))).trans hb
  have hbe := (le_max_right b₁ (Real.exp (n + 2 : ℝ))).trans hb
  have hbpos : 0 < b := (Real.exp_pos _).trans_le hbe
  obtain ⟨hs, hsmall⟩ := h b hb₂
  have hlog : (n + 2 : ℝ) ≤ Real.log b := by
    rw [← Real.log_exp (n + 2 : ℝ)]
    exact Real.log_le_log (Real.exp_pos _) hbe
  refine ⟨hs, by unfold spinNoise; positivity, ?_, ?_⟩
  · calc
      _ = (n + 1 : ℝ) * (spinNoise b * Real.log b ^ 55) := by ring
      _ ≤ (n + 1 : ℝ) * (1 / (4 * (n + 1 : ℝ))) :=
        mul_le_mul_of_nonneg_left hsmall (by positivity)
      _ = _ := by field_simp
  · have hpow : Real.log b ≤ Real.log b ^ 5 := by
      exact le_self_pow₀ hs (by norm_num)
    calc
      _ ≤ Real.log b ^ 5 * Real.log b ^ 55 :=
        mul_le_mul_of_nonneg_right ((by linarith : (n + 1 : ℝ) ≤ Real.log b).trans hpow)
          (by positivity)
      _ = _ := by rw [← pow_add]

/-- Uniform logarithmic error on the common box, from a first-order rotation
coefficient budget on that box. -/
theorem transform_commonBox_error (e : Sph n) (A : RotationData D)
    (S : PinSource ((liftAux L D.strength).Grp 1) n)
    {B K C H rate : ℝ} (hB : 1 ≤ B) (hK : 0 ≤ K) (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hrate : 0 ≤ rate) (r : ℕ) (hs : 1 ≤ Real.log D.strength)
    (hg : 0 < spinNoise D.strength)
    (hgR : spinNoise D.strength * ((n + 1 : ℝ) * Real.log D.strength ^ 55) ≤ 1 / 4)
    (hclip : (n + 1 : ℝ) * Real.log D.strength ^ 55 ≤ Real.log D.strength ^ 60)
    (hjet : ∀ u v : Amb n, ‖u‖ ≤ 1 / 2 → ‖v‖ ≤ 1 / 2 → ∀ τ i,
      LiftFlatScore.JetAt 2 (fun q => actionCoeff q τ i) (e, u, v) B)
    (hU : ∀ a, |A.leading a| ≤ K * Real.exp (-rate * D.pinDiameter S a.1 a.1))
    (p : D.CommonCoords) (hp : p ∈ D.commonBox 55)
    (hA : ‖A.firstOrder p‖ ≤ H * Real.log D.strength ^ r)
    (hF : ‖pinSource D.uncut (D.commonRead e p).1 (D.commonRead e p).2 S -
      (A.leading + spinNoise D.strength • A.firstOrder p)‖ ≤
        C * spinNoise D.strength ^ 2 * Real.log D.strength ^ r) :
    let V := D.chart.outputAt e p.1
    let Q := D.chart.commonFrame e V
    let g := spinNoise D.strength
    let f := Qᵀ *ᵥ D.pinChartSource V S (Q *ᵥ p.2)
    ‖f - (g⁻¹ • (transform D e A).leading + (transform D e A).firstOrder p)‖ ≤
      ((Fintype.card (RotPlane n) : ℝ) * B *
        ((K + C) * (1 + (n + 1 : ℝ) ^ 2) + 2 * H * (n + 1 : ℝ))) *
        g * Real.log D.strength ^ (r + 110) := by
  classical
  dsimp only
  let s := Real.log D.strength
  let g := spinNoise D.strength
  let R := (n + 1 : ℝ) * s ^ 55
  let E := (K + C) * s ^ r
  have hsp : 0 ≤ s := zero_le_one.trans hs
  have hs1 : 1 ≤ s ^ r := one_le_pow₀ hs
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hlead : ‖A.leading‖ ≤ E := by
    apply (pi_norm_le_iff_of_nonneg hE).2
    intro a
    rw [Real.norm_eq_abs]
    refine (hU a).trans ?_
    have he : Real.exp (-rate * D.pinDiameter S a.1 a.1) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by
        have := diameter_nonneg D S a.1 a.1
        nlinarith)
    exact (mul_le_of_le_one_right hK he).trans
      ((le_add_of_nonneg_right hC).trans (le_mul_of_one_le_right (by positivity) hs1))
  have hlocal (x : (liftAux L D.strength).Grp 0) : ‖localExtract D x p‖ ≤ R := by
    refine ((localExtract D x).le_opNorm p).trans ?_
    exact mul_le_mul ((localExtract_norm D x).trans (by linarith))
      (box_norm D hs hp) (norm_nonneg _) (by positivity)
  have hFe : ‖pinSource D.uncut (D.commonRead e p).1 (D.commonRead e p).2 S -
      (A.leading + g • A.firstOrder p)‖ ≤ E * g ^ 2 := by
    refine hF.trans ?_
    change C * g ^ 2 * s ^ r ≤ (K + C) * s ^ r * g ^ 2
    nlinarith only [show 0 ≤ K * s ^ r * g ^ 2 by positivity]
  have herr := transform_error D e A S p (R := R) (K := E) hB (by dsimp [R]; positivity)
    hE (by positivity : 0 ≤ H * s ^ r) (by linarith) hg hgR hclip hlocal hjet hlead hA hFe
  refine herr.trans ?_
  have hp₁ : s ^ r ≤ s ^ (r + 110) := pow_le_pow_right₀ hs (by omega)
  have hp₂ : s ^ (r + 55) ≤ s ^ (r + 110) := pow_le_pow_right₀ hs (by omega)
  have hE' : E + E * R ^ 2 + 2 * (H * s ^ r) * R ≤
      ((K + C) * (1 + (n + 1 : ℝ) ^ 2) + 2 * H * (n + 1 : ℝ)) * s ^ (r + 110) := by
    dsimp [E, R]
    rw [mul_pow, ← pow_mul]
    norm_num
    rw [show (K + C) * s ^ r * ((n + 1 : ℝ) ^ 2 * s ^ 110) =
      (K+C) * (n+1 : ℝ)^2 * s ^ (r+110) by rw [pow_add]; ring]
    rw [show 2 * (H * s ^ r) * ((n+1 : ℝ) * s^55) =
      2 * H * (n+1 : ℝ) * s ^ (r+55) by rw [pow_add]; ring]
    nlinarith only [mul_le_mul_of_nonneg_left hp₁ (by positivity : 0 ≤ K + C),
      mul_le_mul_of_nonneg_left hp₂ (by positivity : 0 ≤ 2 * H * (n + 1 : ℝ))]
  calc
    _ ≤ (Fintype.card (RotPlane n) : ℝ) * B * g * _ :=
      mul_le_mul_of_nonneg_left hE' (by positivity)
    _ = _ := by ring

end

end SigmaModel.PinSourceChart
