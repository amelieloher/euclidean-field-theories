module

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.Moments.Covariance
import Phi44Eps.Proofs.S20.Mixed.Wick
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Tactic.LinearCombination

/-!
# The free chain in place of the chain

Paper `paper/phi44eps.tex`, lines 9083–9091, in the proof of Lemma 20.11. `(X,Y,Z)` is Gaussian, with the scales `A`, `D`, `E` and with the means of `Y` and `Z` at most `η D` and `η E`; `U`, `V`, `W` are close to `X`, `Y`, `Z` in the norm of `L⁴`, with the
errors `ε A`, `ε D`, `ε E`. Then the mean of `U² V W` is `(Var X + (E X)²) cov(Y,Z) + 2 cov(X,Y) cov(X,Z)` up to `500 (ε + η) A² D E`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.LongWave

private theorem four_le (a b c d : ℝ) : a * b * c * d ≤ (a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4) / 4 := by
  have h1 : a * b * c * d ≤ ((a * b) ^ 2 + (c * d) ^ 2) / 2 := by nlinarith only [sq_nonneg (a * b - c * d)]
  have h2 : (a * b) ^ 2 ≤ (a ^ 4 + b ^ 4) / 2 := by nlinarith only [sq_nonneg (a ^ 2 - b ^ 2)]
  have h3 : (c * d) ^ 2 ≤ (c ^ 4 + d ^ 4) / 2 := by nlinarith only [sq_nonneg (c ^ 2 - d ^ 2)]
  linarith

/-- The difference of the products, with the normalized differences `p`, `q`, `r`. -/
private theorem abs_diff_le {x y z p q r ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) :
    |(x + ε * p) ^ 2 * ((y + ε * q) * (z + ε * r)) - x ^ 2 * (y * z)| ≤ 15 * ε * (x ^ 4 + y ^ 4 + z ^ 4 + p ^ 4 + q ^ 4 + r ^ 4) := by
  have e4 (a : ℝ) : |a| ^ 4 = a ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
  set S := x ^ 4 + y ^ 4 + z ^ 4 + p ^ 4 + q ^ 4 + r ^ 4 with hS
  have hx := e4 x
  have hy := e4 y
  have hz := e4 z
  have hp := e4 p
  have hq := e4 q
  have hr := e4 r
  have x0 : 0 ≤ x ^ 4 := by positivity
  have y0 : 0 ≤ y ^ 4 := by positivity
  have z0 : 0 ≤ z ^ 4 := by positivity
  have p0 : 0 ≤ p ^ 4 := by positivity
  have q0 : 0 ≤ q ^ 4 := by positivity
  have r0 : 0 ≤ r ^ 4 := by positivity
  have key {a b c d : ℝ} (ha : |a| ^ 4 ≤ S) (hb : |b| ^ 4 ≤ S) (hc : |c| ^ 4 ≤ S) (hd : |d| ^ 4 ≤ S) : |a * b * c * d| ≤ S := by
    rw [abs_mul, abs_mul, abs_mul]
    have := four_le |a| |b| |c| |d|
    linarith
  have sx : |x| ^ 4 ≤ S := by linarith
  have sy : |y| ^ 4 ≤ S := by linarith
  have sz : |z| ^ 4 ≤ S := by linarith
  have sp : |p| ^ 4 ≤ S := by linarith
  have sq : |q| ^ 4 ≤ S := by linarith
  have sr : |r| ^ 4 ≤ S := by linarith
  have sc {a b : ℝ} (hb : |b| ≤ S) (ha0 : 0 ≤ a) {c : ℝ} (ha : a ≤ c) (hc : 0 ≤ c) : |a * b| ≤ c * S := by
    rw [abs_mul, abs_of_nonneg ha0]
    exact mul_le_mul ha hb (abs_nonneg _) hc
  have ε2 : ε ^ 2 ≤ 1 := by nlinarith
  have ε3 : ε ^ 3 ≤ 1 := by nlinarith
  have e : (x + ε * p) ^ 2 * ((y + ε * q) * (z + ε * r)) - x ^ 2 * (y * z) =
      ε * (2 * (p * x * y * z) + 2 * ε * (p * x * y * r) + 2 * ε * (p * x * q * z) + 2 * ε ^ 2 * (p * x * q * r) + ε * (p * p * y * z) + ε ^ 2 * (p * p * y * r) + ε ^ 2 * (p * p * q * z) + ε ^ 3 * (p * p * q * r) +
        1 * (x * x * q * z) + ε * (x * x * q * r) + 1 * (x * x * y * r)) := by ring
  have t1 := sc (key sp sx sy sz) (by norm_num : (0 : ℝ) ≤ 2) le_rfl (by norm_num)
  have t2 := sc (key sp sx sy sr) (by linarith : (0 : ℝ) ≤ 2 * ε) (by linarith : 2 * ε ≤ 2) (by norm_num)
  have t3 := sc (key sp sx sq sz) (by linarith : (0 : ℝ) ≤ 2 * ε) (by linarith : 2 * ε ≤ 2) (by norm_num)
  have t4 := sc (key sp sx sq sr) (by positivity : (0 : ℝ) ≤ 2 * ε ^ 2) (by linarith : 2 * ε ^ 2 ≤ 2) (by norm_num)
  have t5 := sc (key sp sp sy sz) hε hε1 (by norm_num)
  have t6 := sc (key sp sp sy sr) (by positivity : (0 : ℝ) ≤ ε ^ 2) ε2 (by norm_num)
  have t7 := sc (key sp sp sq sz) (by positivity : (0 : ℝ) ≤ ε ^ 2) ε2 (by norm_num)
  have t8 := sc (key sp sp sq sr) (by positivity : (0 : ℝ) ≤ ε ^ 3) ε3 (by norm_num)
  have t9 := sc (key sx sx sq sz) (by norm_num : (0 : ℝ) ≤ 1) le_rfl (by norm_num)
  have t10 := sc (key sx sx sq sr) hε hε1 (by norm_num)
  have t11 := sc (key sx sx sy sr) (by norm_num : (0 : ℝ) ≤ 1) le_rfl (by norm_num)
  rw [e, abs_mul, abs_of_nonneg hε, show 15 * ε * S = ε * (15 * S) by ring]
  refine mul_le_mul_of_nonneg_left ?_ hε
  rw [abs_le] at t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 ⊢
  constructor
  · linarith [t1.1, t2.1, t3.1, t4.1, t5.1, t6.1, t7.1, t8.1, t9.1, t10.1, t11.1]
  · linarith [t1.2, t2.2, t3.2, t4.2, t5.2, t6.2, t7.2, t8.2, t9.2, t10.2, t11.2]

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- The fourth moment of a Gaussian variable with the scale `A`. -/
private theorem fourth_le {X : Ω → ℝ} (h : HasGaussianLaw X P) {A : ℝ} (hA : 0 < A) (hm : |∫ ω, X ω ∂P| ≤ A) (hv : Var[X; P] ≤ A ^ 2) :
    Integrable (fun ω => (X ω / A) ^ 4) P ∧ ∫ ω, (X ω / A) ^ 4 ∂P ≤ 10 := by
  have h9 := h.isProbabilityMeasure
  have h1 : HasGaussianLaw (fun ω => (X ω, X ω, X ω)) P :=
    (h.map_fun ((ContinuousLinearMap.id ℝ ℝ).prod ((ContinuousLinearMap.id ℝ ℝ).prod (ContinuousLinearMap.id ℝ ℝ)))).congr (.of_forall fun ω => rfl)
  have h2 := (wick_mean h1).const_mul ((A ^ 4)⁻¹)
  rw [covariance_self h.aemeasurable] at h2
  have e : (fun ω => (A ^ 4)⁻¹ * (X ω ^ 2 * (X ω * X ω))) = fun ω => (X ω / A) ^ 4 := by
    funext ω
    rw [div_pow]
    ring
  rw [e] at h2
  refine ⟨h2.integrable, h2.integral_eq.trans_le ?_⟩
  set m := ∫ ω, X ω ∂P with hm'
  set v := Var[X; P] with hv'
  have v0 : 0 ≤ v := variance_nonneg _ _
  have m2 : m ^ 2 ≤ A ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg m) hm 2
    rwa [sq_abs] at this
  have hA4 : 0 < A ^ 4 := by positivity
  rw [inv_mul_le_iff₀ hA4]
  nlinarith [mul_le_mul hv hv v0 (sq_nonneg A), mul_le_mul m2 hv v0 (sq_nonneg A), mul_le_mul m2 m2 (sq_nonneg m) (sq_nonneg A)]

/-- The normalized difference. -/
private theorem diff_fourth {U X : Ω → ℝ} {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) (hi : Integrable (fun ω => |U ω - X ω| ^ 4) P) (h : ∫ ω, |U ω - X ω| ^ 4 ∂P ≤ (A * ε) ^ 4) :
    Integrable (fun ω => ((U ω - X ω) / (A * ε)) ^ 4) P ∧ ∫ ω, ((U ω - X ω) / (A * ε)) ^ 4 ∂P ≤ 1 := by
  have e : (fun ω => ((U ω - X ω) / (A * ε)) ^ 4) = fun ω => |U ω - X ω| ^ 4 / (A * ε) ^ 4 := by
    funext ω
    rw [div_pow, ← abs_pow, abs_of_nonneg (by positivity)]
  rw [e]
  refine ⟨hi.div_const _, ?_⟩
  rw [integral_div]
  exact (div_le_one (by positivity)).2 h

/-- The difference of the products at one point, with the scales. -/
private theorem abs_diff_scaled {U V W X Y Z A D E ε : ℝ} (hA : 0 < A) (hD : 0 < D) (hE : 0 < E) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    |U ^ 2 * (V * W) - X ^ 2 * (Y * Z)| ≤
      15 * ε * (A ^ 2 * (D * E)) * ((X / A) ^ 4 + (Y / D) ^ 4 + (Z / E) ^ 4 + ((U - X) / (A * ε)) ^ 4 + ((V - Y) / (D * ε)) ^ 4 + ((W - Z) / (E * ε)) ^ 4) := by
  have h1 := abs_diff_le (x := X / A) (y := Y / D) (z := Z / E) (p := (U - X) / (A * ε)) (q := (V - Y) / (D * ε)) (r := (W - Z) / (E * ε)) hε.le hε1
  have e (a b c : ℝ) (hc : 0 < c) : b / c + ε * ((a - b) / (c * ε)) = a / c := by field_simp; ring
  rw [e U X A hA, e V Y D hD, e W Z E hE] at h1
  have e4 : U ^ 2 * (V * W) - X ^ 2 * (Y * Z) = (A ^ 2 * (D * E)) * ((U / A) ^ 2 * (V / D * (W / E)) - (X / A) ^ 2 * (Y / D * (Z / E))) := by field_simp
  have h0 : 0 < A ^ 2 * (D * E) := by positivity
  rw [e4, abs_mul, abs_of_pos h0]
  refine (mul_le_mul_of_nonneg_left h1 h0.le).trans_eq ?_
  ring

/-- The terms with a mean of `Y` or `Z`. -/
private theorem mean_terms {v m a b cz cy A D E η : ℝ} (hA : 0 < A) (hD : 0 < D) (hE : 0 < E) (hη : 0 ≤ η) (hη1 : η ≤ 1) (v0 : 0 ≤ v) (hv : v ≤ A ^ 2) (hm : |m| ≤ A) (ha : |a| ≤ D * η) (hb : |b| ≤ E * η) (hy : |cy| ≤ A * D)
    (hz : |cz| ≤ A * E) : |(v + m ^ 2) * (a * b) + 2 * m * (a * cz + b * cy)| ≤ 6 * η * (A ^ 2 * (D * E)) := by
  have m2 : m ^ 2 ≤ A ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg m) hm 2
    rwa [sq_abs] at this
  have hη2 : η * η ≤ η := mul_le_of_le_one_left hη hη1
  have t1 : |(v + m ^ 2) * (a * b)| ≤ 2 * η * (A ^ 2 * (D * E)) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ v + m ^ 2)]
    calc _ ≤ (A ^ 2 + A ^ 2) * ((D * η) * (E * η)) := by gcongr
      _ = 2 * (η * η) * (A ^ 2 * (D * E)) := by ring
      _ ≤ _ := by gcongr
  have t2 : |2 * m * (a * cz + b * cy)| ≤ 4 * η * (A ^ 2 * (D * E)) := by
    rw [abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    have t3 : |a * cz + b * cy| ≤ (D * η) * (A * E) + (E * η) * (A * D) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      gcongr
    calc _ ≤ 2 * A * ((D * η) * (A * E) + (E * η) * (A * D)) := by gcongr
      _ = _ := by ring
  refine (abs_add_le _ _).trans ((add_le_add t1 t2).trans_eq ?_)
  ring

section

variable {U V W X Y Z : Ω → ℝ} {A D E ε η : ℝ}

/-- The replacement. -/
private theorem replace_le (hA : 0 < A) (hD : 0 < D) (hE : 0 < E) (hε : 0 < ε) (hε1 : ε ≤ 1) (hUm : AEStronglyMeasurable U P) (hVm : AEStronglyMeasurable V P) (hWm : AEStronglyMeasurable W P)
    (hi : Integrable (fun ω => X ω ^ 2 * (Y ω * Z ω)) P) (x4 : Integrable (fun ω => (X ω / A) ^ 4) P ∧ ∫ ω, (X ω / A) ^ 4 ∂P ≤ 10) (y4 : Integrable (fun ω => (Y ω / D) ^ 4) P ∧ ∫ ω, (Y ω / D) ^ 4 ∂P ≤ 10)
    (z4 : Integrable (fun ω => (Z ω / E) ^ 4) P ∧ ∫ ω, (Z ω / E) ^ 4 ∂P ≤ 10) (u4 : Integrable (fun ω => ((U ω - X ω) / (A * ε)) ^ 4) P ∧ ∫ ω, ((U ω - X ω) / (A * ε)) ^ 4 ∂P ≤ 1)
    (v4 : Integrable (fun ω => ((V ω - Y ω) / (D * ε)) ^ 4) P ∧ ∫ ω, ((V ω - Y ω) / (D * ε)) ^ 4 ∂P ≤ 1) (w4 : Integrable (fun ω => ((W ω - Z ω) / (E * ε)) ^ 4) P ∧ ∫ ω, ((W ω - Z ω) / (E * ε)) ^ 4 ∂P ≤ 1) :
    Integrable (fun ω => U ω ^ 2 * (V ω * W ω)) P ∧ |∫ ω, U ω ^ 2 * (V ω * W ω) ∂P - ∫ ω, X ω ^ 2 * (Y ω * Z ω) ∂P| ≤ 495 * ε * (A ^ 2 * (D * E)) := by
  have hS := ((((HasMean.mk x4.1 rfl).add ⟨y4.1, rfl⟩).add ⟨z4.1, rfl⟩).add ⟨u4.1, rfl⟩).add ⟨v4.1, rfl⟩ |>.add ⟨w4.1, rfl⟩
  have hS' := hS.const_mul (15 * ε * (A ^ 2 * (D * E)))
  have hpt (ω : Ω) := abs_diff_scaled (U := U ω) (V := V ω) (W := W ω) (X := X ω) (Y := Y ω) (Z := Z ω) hA hD hE hε hε1
  have hdi : Integrable (fun ω => U ω ^ 2 * (V ω * W ω) - X ω ^ 2 * (Y ω * Z ω)) P :=
    hS'.integrable.mono' (((hUm.pow 2).mul (hVm.mul hWm)).sub hi.aestronglyMeasurable) (.of_forall hpt)
  have hi' : Integrable (fun ω => U ω ^ 2 * (V ω * W ω)) P := (hdi.add hi).congr (.of_forall fun ω => sub_add_cancel _ _)
  refine ⟨hi', ?_⟩
  rw [← integral_sub hi' hi]
  refine (abs_integral_le_integral_abs).trans ((integral_mono hdi.abs hS'.integrable hpt).trans ?_)
  rw [hS'.integral_eq]
  have h0 : 0 ≤ 15 * ε * (A ^ 2 * (D * E)) := by positivity
  refine (mul_le_mul_of_nonneg_left (c := 33) ?_ h0).trans_eq (by ring)
  linarith [x4.2, y4.2, z4.2, u4.2, v4.2, w4.2]

/-- **The replacement and Wick's formula.** -/
theorem mean_compare (hA : 0 < A) (hD : 0 < D) (hE : 0 < E) (hε : 0 < ε) (hε1 : ε ≤ 1) (hη : 0 ≤ η) (hη1 : η ≤ 1) (hG : HasGaussianLaw (fun ω => (X ω, Y ω, Z ω)) P)
    (hUm : AEStronglyMeasurable U P) (hVm : AEStronglyMeasurable V P) (hWm : AEStronglyMeasurable W P)
    (hU : Integrable (fun ω => |U ω - X ω| ^ 4) P ∧ ∫ ω, |U ω - X ω| ^ 4 ∂P ≤ (A * ε) ^ 4) (hV : Integrable (fun ω => |V ω - Y ω| ^ 4) P ∧ ∫ ω, |V ω - Y ω| ^ 4 ∂P ≤ (D * ε) ^ 4)
    (hW : Integrable (fun ω => |W ω - Z ω| ^ 4) P ∧ ∫ ω, |W ω - Z ω| ^ 4 ∂P ≤ (E * ε) ^ 4)
    (hx : |∫ ω, X ω ∂P| ≤ A) (hy : |∫ ω, Y ω ∂P| ≤ D * η) (hz : |∫ ω, Z ω ∂P| ≤ E * η) (vx : Var[X; P] ≤ A ^ 2) (vy : Var[Y; P] ≤ D ^ 2) (vz : Var[Z; P] ≤ E ^ 2)
    (cxy : |cov[X, Y; P]| ≤ A * D) (cxz : |cov[X, Z; P]| ≤ A * E) :
    Integrable (fun ω => U ω ^ 2 * (V ω * W ω)) P ∧
      |∫ ω, U ω ^ 2 * (V ω * W ω) ∂P - ((Var[X; P] + (∫ ω, X ω ∂P) ^ 2) * cov[Y, Z; P] + 2 * (cov[X, Y; P] * cov[X, Z; P]))| ≤ 501 * (ε + η) * (A ^ 2 * (D * E)) := by
  have lx : HasGaussianLaw X P := hG.fst
  have ly : HasGaussianLaw Y P := hG.snd.fst
  have lz : HasGaussianLaw Z P := hG.snd.snd
  have hw := wick_mean hG
  obtain ⟨hi, hd⟩ := replace_le hA hD hE hε hε1 hUm hVm hWm hw.integrable (fourth_le lx hA hx vx) (fourth_le ly hD (hy.trans (mul_le_of_le_one_right hD.le hη1)) vy)
    (fourth_le lz hE (hz.trans (mul_le_of_le_one_right hE.le hη1)) vz) (diff_fourth hA hε hU.1 hU.2) (diff_fourth hD hε hV.1 hV.2) (diff_fourth hE hε hW.1 hW.2)
  refine ⟨hi, ?_⟩
  have ht := mean_terms hA hD hE hη hη1 (variance_nonneg X P) vx hx hy hz cxy cxz
  rw [hw.integral_eq] at hd
  have h1 (I M T : ℝ) : I - M = (I - (M + T)) + T := by ring
  rw [h1 _ _ _]
  refine (abs_add_le _ _).trans ((add_le_add hd ht).trans ?_)
  have t0 : 0 ≤ A ^ 2 * (D * E) := by positivity
  nlinarith only [mul_nonneg hε.le t0, mul_nonneg hη t0]

end

end Phi44Eps.Proofs.LongWave
