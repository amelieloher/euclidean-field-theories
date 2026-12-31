module

public import SigmaModel.Proofs.Stiff.RegularJetEstimate.SphereChart
public import SigmaModel.Proofs.Stiff.RegularJetEstimate.Laplace

/-!
# `RegularJetEstimate`: growth of the coefficients of the action

P2:L2731–2733. The two coefficients of the action are polynomially bounded in the fluctuation,
with a single constant which also bounds the remainders.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Stiff SigmaModel.Pred

namespace SigmaModel.RegularJetEstimate

variable {g : Grid} {d : ℕ}

/-- The first coefficient of the action. -/
@[expose] noncomputable def act2 (Φ : (g.Y → Amb d) × (g.X × Fin d → ℝ) → ℝ)
    (v : g.Y → Amb d) (w0 y : g.X × Fin d → ℝ) : ℝ :=
  taylorTerm Φ 4 (v, w0 + y) - (∑ x, ‖fieldEquiv g.X d (w0 + y) x‖^2) / 2

/-- The second coefficient of the action. -/
@[expose] noncomputable def act4 (Φ : (g.Y → Amb d) × (g.X × Fin d → ℝ) → ℝ)
    (v : g.Y → Amb d) (w0 y : g.X × Fin d → ℝ) : ℝ :=
  taylorTerm Φ 6 (v, w0 + y) - (∑ x, ‖fieldEquiv g.X d (w0 + y) x‖^4) / 4

/-- The bound for one site of the shifted fine field. -/
@[expose] noncomputable def fieldW (g : Grid) (d : ℕ) (w0 : g.X × Fin d → ℝ) : ℝ :=
  ‖(fieldEquiv g.X d : (g.X × Fin d → ℝ) →L[ℝ] (g.X → Amb d))‖ * (‖w0‖ + 1)

/-- The bound for the shifted pair of fields. -/
@[expose] noncomputable def lineN (v : g.Y → Amb d) (w0 : g.X × Fin d → ℝ) : ℝ :=
  ‖v‖ + ‖w0‖ + 1

/-- The single constant of all the bounds. -/
@[expose] noncomputable def repConst (Φ : (g.Y → Amb d) × (g.X × Fin d → ℝ) → ℝ) (CT : ℝ)
    (v : g.Y → Amb d) (w0 : g.X × Fin d → ℝ) : ℝ :=
  ‖iteratedFDeriv ℝ 4 Φ 0‖ * lineN v w0^4 + ‖iteratedFDeriv ℝ 6 Φ 0‖ * lineN v w0^6 +
    (Fintype.card g.X : ℝ) * fieldW g d w0^2 + (Fintype.card g.X : ℝ) * fieldW g d w0^4 +
    CT * lineN v w0^7 + (Fintype.card g.X : ℝ) * fieldW g d w0^6

theorem fieldW_nonneg (w0 : g.X × Fin d → ℝ) : 0 ≤ fieldW g d w0 :=
  mul_nonneg (norm_nonneg _) (by positivity)

theorem lineN_nonneg (v : g.Y → Amb d) (w0 : g.X × Fin d → ℝ) : 0 ≤ lineN v w0 := by
  unfold lineN
  positivity

theorem norm_field_le (w0 y : g.X × Fin d → ℝ) (x : g.X) :
    ‖fieldEquiv g.X d (w0 + y) x‖ ≤ fieldW g d w0 * (1 + ‖y‖) := by
  set L : (g.X × Fin d → ℝ) →L[ℝ] (g.X → Amb d) :=
    (fieldEquiv g.X d : (g.X × Fin d → ℝ) →L[ℝ] (g.X → Amb d)) with hL
  refine (norm_le_pi_norm (L (w0 + y)) x).trans ((L.le_opNorm _).trans ?_)
  unfold fieldW
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (norm_nonneg _)
  nlinarith [norm_nonneg w0, norm_nonneg y]

theorem norm_line_le (v : g.Y → Amb d) (w0 y : g.X × Fin d → ℝ) :
    ‖((v, w0 + y) : (g.Y → Amb d) × (g.X × Fin d → ℝ))‖ ≤ lineN v w0 * (1 + ‖y‖) := by
  have h0 := norm_nonneg y
  have h1 := norm_nonneg v
  have h2 := norm_nonneg w0
  rw [Prod.norm_mk]
  unfold lineN
  refine max_le ?_ ((norm_add_le _ _).trans ?_)
  · nlinarith [mul_nonneg h1 h0, mul_nonneg h2 h0]
  · nlinarith [mul_nonneg h1 h0, mul_nonneg h2 h0]

theorem sum_field_nonneg (k : ℕ) (w0 y : g.X × Fin d → ℝ) :
    0 ≤ ∑ x, ‖fieldEquiv g.X d (w0 + y) x‖^k :=
  Finset.sum_nonneg fun _ _ => pow_nonneg (norm_nonneg _) _

theorem sum_field_le (k m : ℕ) (hkm : k ≤ m) (w0 y : g.X × Fin d → ℝ) :
    (∑ x, ‖fieldEquiv g.X d (w0 + y) x‖^k) ≤
      (Fintype.card g.X : ℝ) * fieldW g d w0^k * (1+‖y‖)^m := by
  have h1 : (1:ℝ) ≤ 1+‖y‖ := le_add_of_nonneg_right (norm_nonneg y)
  refine (Finset.sum_le_sum fun x _ =>
    pow_le_pow_left₀ (norm_nonneg _) (norm_field_le w0 y x) k).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 hkm)
    (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (fieldW_nonneg _) _))

theorem abs_taylorTerm_line_le (Φ : (g.Y → Amb d) × (g.X × Fin d → ℝ) → ℝ) (j m : ℕ)
    (hjm : j ≤ m) (v : g.Y → Amb d) (w0 y : g.X × Fin d → ℝ) :
    |taylorTerm Φ j (v, w0 + y)| ≤
      ‖iteratedFDeriv ℝ j Φ 0‖ * lineN v w0^j * (1+‖y‖)^m := by
  have h1 : (1:ℝ) ≤ 1+‖y‖ := le_add_of_nonneg_right (norm_nonneg y)
  refine (abs_taylorTerm_le Φ j _).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_line_le v w0 y) j).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 hjm) (pow_nonneg (lineN_nonneg _ _) _)

variable (Φ : (g.Y → Amb d) × (g.X × Fin d → ℝ) → ℝ) {CT : ℝ} (hCT : 0 ≤ CT)
  (v : g.Y → Amb d) (w0 : g.X × Fin d → ℝ)
include hCT

/-- The constant dominates each of its parts. -/
theorem repConst_parts :
    0 ≤ repConst Φ CT v w0 ∧
    ‖iteratedFDeriv ℝ 4 Φ 0‖ * lineN v w0^4 + (Fintype.card g.X : ℝ) * fieldW g d w0^2 ≤
      repConst Φ CT v w0 ∧
    ‖iteratedFDeriv ℝ 6 Φ 0‖ * lineN v w0^6 + (Fintype.card g.X : ℝ) * fieldW g d w0^4 ≤
      repConst Φ CT v w0 ∧
    CT * lineN v w0^7 + (Fintype.card g.X : ℝ) * fieldW g d w0^6 ≤ repConst Φ CT v w0 := by
  have hW := fieldW_nonneg (g := g) w0
  have hN := lineN_nonneg v w0
  have k1 : 0 ≤ ‖iteratedFDeriv ℝ 4 Φ 0‖ * lineN v w0^4 :=
    mul_nonneg (norm_nonneg _) (pow_nonneg hN _)
  have k2 : 0 ≤ ‖iteratedFDeriv ℝ 6 Φ 0‖ * lineN v w0^6 :=
    mul_nonneg (norm_nonneg _) (pow_nonneg hN _)
  have k3 : 0 ≤ (Fintype.card g.X : ℝ) * fieldW g d w0^2 :=
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hW _)
  have k4 : 0 ≤ (Fintype.card g.X : ℝ) * fieldW g d w0^4 :=
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hW _)
  have k5 : 0 ≤ CT * lineN v w0^7 := mul_nonneg hCT (pow_nonneg hN _)
  have k6 : 0 ≤ (Fintype.card g.X : ℝ) * fieldW g d w0^6 :=
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hW _)
  unfold repConst
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [k1, k2, k3, k4, k5, k6]

theorem abs_act2_le (y : g.X × Fin d → ℝ) :
    |act2 Φ v w0 y| ≤ repConst Φ CT v w0 * (1+‖y‖)^4 := by
  have h1 : (1:ℝ) ≤ 1+‖y‖ := le_add_of_nonneg_right (norm_nonneg y)
  have h3 := sum_field_le 2 4 (by norm_num) w0 y
  have h4 := abs_taylorTerm_line_le Φ 4 4 le_rfl v w0 y
  have h5 := sum_field_nonneg 2 w0 y
  have h7 := mul_le_mul_of_nonneg_right (repConst_parts Φ hCT v w0).2.1
    (pow_nonneg (zero_le_one.trans h1) 4)
  rw [add_mul] at h7
  unfold act2
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (div_nonneg h5 zero_le_two)]
  linarith only [h3, h4, h5, h7]

theorem abs_act4_le (y : g.X × Fin d → ℝ) :
    |act4 Φ v w0 y| ≤ repConst Φ CT v w0 * (1+‖y‖)^6 := by
  have h1 : (1:ℝ) ≤ 1+‖y‖ := le_add_of_nonneg_right (norm_nonneg y)
  have h3 := sum_field_le 4 6 (by norm_num) w0 y
  have h4 := abs_taylorTerm_line_le Φ 6 6 le_rfl v w0 y
  have h5 := sum_field_nonneg 4 w0 y
  have h7 := mul_le_mul_of_nonneg_right (repConst_parts Φ hCT v w0).2.2.1
    (pow_nonneg (zero_le_one.trans h1) 6)
  rw [add_mul] at h7
  unfold act4
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (div_nonneg h5 (by norm_num))]
  linarith only [h3, h4, h5, h7]

omit hCT

theorem continuous_field (w0 : g.X × Fin d → ℝ) (x : g.X) :
    Continuous fun y : g.X × Fin d → ℝ => fieldEquiv g.X d (w0 + y) x :=
  (continuous_apply x).comp
    ((fieldEquiv g.X d).continuous.comp (continuous_const.add continuous_id))

theorem continuous_line (v : g.Y → Amb d) (w0 : g.X × Fin d → ℝ) :
    Continuous fun y : g.X × Fin d → ℝ =>
      ((v, w0 + y) : (g.Y → Amb d) × (g.X × Fin d → ℝ)) :=
  continuous_const.prodMk (continuous_const.add continuous_id)

theorem continuous_act2 (Φ : (g.Y → Amb d) × (g.X × Fin d → ℝ) → ℝ) (v : g.Y → Amb d)
    (w0 : g.X × Fin d → ℝ) : Continuous (act2 Φ v w0) :=
  ((continuous_taylorTerm Φ 4).comp (continuous_line v w0)).sub
    ((continuous_finsetSum _ fun x _ => (continuous_field w0 x).norm.pow 2).div_const 2)

theorem continuous_act4 (Φ : (g.Y → Amb d) × (g.X × Fin d → ℝ) → ℝ) (v : g.Y → Amb d)
    (w0 : g.X × Fin d → ℝ) : Continuous (act4 Φ v w0) :=
  ((continuous_taylorTerm Φ 6).comp (continuous_line v w0)).sub
    ((continuous_finsetSum _ fun x _ => (continuous_field w0 x).norm.pow 4).div_const 4)

/-- A function of polynomial growth is integrable against a measure with a Gaussian moment. -/
theorem integrable_of_growth {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] (μ : Measure E) {ε : ℝ} (hε : 0 < ε)
    (hint : Integrable (fun y => Real.exp (2*ε*‖y‖^2)) μ) (m : ℕ) (f : E → ℝ)
    (hf : Continuous f) (c : ℝ) (hc : 0 ≤ c) (h : ∀ y, |f y| ≤ c*(1+‖y‖)^m) :
    Integrable f μ := by
  refine ((integrable_poly_exp μ hε hint m).const_mul c).mono' hf.aestronglyMeasurable
    (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs]
  refine (h y).trans (mul_le_mul_of_nonneg_left ?_ hc)
  exact le_mul_of_one_le_right (pow_nonneg (by positivity) _)
    (Real.one_le_exp (by positivity))

end SigmaModel.RegularJetEstimate
