module

public import Phi44Eps.Proofs.S18A.Stationary.Abstract
public import Phi44Eps.Proofs.S18A.Stationary.Interpolate

/-!
# The interpolated recursion is a recursion in finitely many coordinates

Paper `paper/phi44eps.tex`, lines 7770–7812. The interpolated field `∑ b(x,z) h(p z)` is a function of the numbers `κ(z) = ρ h(p z)`, `z ∈ Z`, where `ρ` is the natural unit. In these coordinates the recursion is
`Ψ_{m+1}(κ) = ∫ Ψ_m(P κ + c y) λ(dy)` (`coord_succ`), where `λ` is the law of the noise at the points `p z`.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.FrozenLimit

open FrozenDrift

variable {X : Type} {Z : Type} [Fintype Z]

/-- The field with the values `ρ⁻¹ κ(z)` at the points `z`. -/
def fill (b : X → Z → ℝ) (ρ : ℝ) (κ : Z → ℝ) : X → ℝ := fun x => ρ⁻¹ * ∑ z, b x z * κ z

omit [Fintype Z] in
/-- The values of a field at the points `p z`, in natural units. -/
def look (p : Z → X) (ρ : ℝ) (h : X → ℝ) : Z → ℝ := fun z => ρ * h (p z)

/-- The interpolated field in the coordinates. -/
theorem fill_look (b : X → Z → ℝ) (p : Z → X) {ρ : ℝ} (hρ : ρ ≠ 0) (h : X → ℝ) : fill b ρ (look p ρ h) = interpolate b p h := by
  funext x
  simp only [fill, look, interpolate, Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ => by field_simp

theorem abs_fill_sub_le {b : X → Z → ℝ} (hb : ∀ x z, 0 ≤ b x z) (hb1 : ∀ x, ∑ z, b x z ≤ 1) {ρ : ℝ} (hρ : 0 < ρ) (κ κ' : Z → ℝ) (x : X) : |fill b ρ κ x - fill b ρ κ' x| ≤ ρ⁻¹ * ‖κ - κ'‖ := by
  rw [fill, fill, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.2 hρ)]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (inv_pos.2 hρ).le
  calc ∑ z, |b x z * κ z - b x z * κ' z| ≤ ∑ z, b x z * ‖κ - κ'‖ := by
        refine Finset.sum_le_sum fun z _ => ?_
        rw [← mul_sub, abs_mul, abs_of_nonneg (hb x z)]
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (κ - κ') z) (hb x z)
    _ = (∑ z, b x z) * ‖κ - κ'‖ := (Finset.sum_mul ..).symm
    _ ≤ _ := mul_le_of_le_one_left (norm_nonneg _) (hb1 x)

omit [Fintype Z] in
theorem measurable_look (p : Z → X) (ρ : ℝ) : Measurable (look p ρ) := by
  unfold look
  fun_prop

theorem continuous_fill (b : X → Z → ℝ) (ρ : ℝ) : Continuous (fill b ρ) := by
  unfold fill
  fun_prop

variable [Fintype X] [DecidableEq X] {M : (X → ℝ) → X → ℝ} {S : Matrix X X ℝ} {σ : ℝ} {b : X → Z → ℝ} {p : Z → X} {ρ : ℝ} {F : (X → ℝ) → ℝ}

/-- The map of the recursion in the coordinates. -/
def coordMap (M : (X → ℝ) → X → ℝ) (σ : ℝ) (b : X → Z → ℝ) (p : Z → X) (ρ : ℝ) (κ : Z → ℝ) : Z → ℝ :=
  Real.exp (-σ) • look p ρ (fill b ρ κ) + (1 - Real.exp (-σ)) • look p ρ (M (fill b ρ κ))

/-- The functions of the recursion in the coordinates. -/
def coord (M : (X → ℝ) → X → ℝ) (S : Matrix X X ℝ) (σ : ℝ) (b : X → Z → ℝ) (p : Z → X) (ρ : ℝ) (F : (X → ℝ) → ℝ) (m : ℕ) (κ : Z → ℝ) : ℝ := interp M S σ (interpolate b p) F m (fill b ρ κ)

theorem coord_zero (κ : Z → ℝ) : coord M S σ b p ρ F 0 κ = F (fill b ρ κ) := rfl

/-- The recursion in the coordinates. -/
theorem coord_succ (hρ : ρ ≠ 0) (hU : ∀ m, Continuous fun κ => coord M S σ b p ρ F m κ) (m : ℕ) (κ : Z → ℝ) :
    coord M S σ b p ρ F (m + 1) κ = ∫ y, coord M S σ b p ρ F m (coordMap M σ b p ρ κ + √(1 - Real.exp (-2 * σ)) • y) ∂(centredGaussian S).map (look p ρ) := by
  have hc : Continuous fun y : Z → ℝ => coord M S σ b p ρ F m (coordMap M σ b p ρ κ + √(1 - Real.exp (-2 * σ)) • y) := (hU m).comp (by fun_prop)
  rw [integral_map (measurable_look p ρ).aemeasurable hc.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
  simp only [coord]
  rw [← fill_look b p hρ]
  congr 2
  funext z
  simp only [look, coordMap, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The correlation in the coordinates. -/
theorem integral_coord (hρ : ρ ≠ 0) (hU : ∀ m, Continuous fun κ => coord M S σ b p ρ F m κ) (μ : Measure (X → ℝ)) (j : ℕ) :
    ∫ h, F (interpolate b p h) * interp M S σ (interpolate b p) F j (interpolate b p h) ∂μ = ∫ κ, coord M S σ b p ρ F 0 κ * coord M S σ b p ρ F j κ ∂μ.map (look p ρ) := by
  have hc : Continuous fun κ : Z → ℝ => coord M S σ b p ρ F 0 κ * coord M S σ b p ρ F j κ := (hU 0).mul (hU j)
  rw [integral_map (measurable_look p ρ).aemeasurable hc.aestronglyMeasurable]
  simp only [coord, fill_look b p hρ]
  rfl

omit [DecidableEq X] in
/-- The map in the coordinates is Lipschitz. -/
theorem norm_coordMap_sub_le (hb : ∀ x z, 0 ≤ b x z) (hb1 : ∀ x, ∑ z, b x z ≤ 1) (hρ : 0 < ρ) (hσ : 0 ≤ σ) {A : X → X → ℝ} {a : ℝ} (hA : ∀ x y, 0 ≤ A x y) (ha : 0 ≤ a) (hrow : ∀ x, ∑ y, A x y ≤ a)
    (hM : ∀ h h' x, |M h x - M h' x| ≤ ∑ y, A x y * |h y - h' y|) (κ κ' : Z → ℝ) : ‖coordMap M σ b p ρ κ - coordMap M σ b p ρ κ'‖ ≤ (1 + a) * ‖κ - κ'‖ := by
  have hq0 : 0 ≤ Real.exp (-σ) := (Real.exp_pos _).le
  have hq1 : Real.exp (-σ) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 hσ)
  have hn := norm_nonneg (κ - κ')
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun z => ?_
  have h1 := abs_fill_sub_le hb hb1 hρ κ κ'
  have h2 : |M (fill b ρ κ) (p z) - M (fill b ρ κ') (p z)| ≤ a * (ρ⁻¹ * ‖κ - κ'‖) := by
    refine (hM _ _ _).trans ((Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h1 y) (hA _ y)).trans ?_)
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hrow _) (by positivity)
  have e : (coordMap M σ b p ρ κ - coordMap M σ b p ρ κ') z =
      Real.exp (-σ) * (ρ * (fill b ρ κ (p z) - fill b ρ κ' (p z))) + (1 - Real.exp (-σ)) * (ρ * (M (fill b ρ κ) (p z) - M (fill b ρ κ') (p z))) := by
    simp only [coordMap, look, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e, Real.norm_eq_abs]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hq0, abs_of_nonneg (sub_nonneg.2 hq1), abs_of_pos hρ]
  have g1 : ρ * |fill b ρ κ (p z) - fill b ρ κ' (p z)| ≤ ‖κ - κ'‖ := by
    refine (mul_le_mul_of_nonneg_left (h1 _) hρ.le).trans_eq ?_
    field_simp
  have g2 : ρ * |M (fill b ρ κ) (p z) - M (fill b ρ κ') (p z)| ≤ a * ‖κ - κ'‖ := by
    refine (mul_le_mul_of_nonneg_left h2 hρ.le).trans_eq ?_
    field_simp
  have g3 := mul_le_mul hq1 g1 (by positivity) zero_le_one
  have g4 := mul_le_mul (sub_le_self (1 : ℝ) hq0) g2 (by positivity) zero_le_one
  linarith only [g3, g4]

/-- The first function in the coordinates is Lipschitz. -/
theorem abs_coord_zero_sub_le (hb : ∀ x z, 0 ≤ b x z) (hb1 : ∀ x, ∑ z, b x z ≤ 1) (hρ : 0 < ρ) {w : X → ℝ} (hF : HasWeight w F) {L : ℝ} (hw : ∑ x, w x ≤ L * ρ) (κ κ' : Z → ℝ) :
    |coord M S σ b p ρ F 0 κ - coord M S σ b p ρ F 0 κ'| ≤ L * ‖κ - κ'‖ := by
  rw [coord_zero, coord_zero]
  refine (hF.le _ _).trans ((Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (abs_fill_sub_le hb hb1 hρ κ κ' x) (hF.nonneg x)).trans ?_)
  rw [← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_right hw (by positivity)).trans_eq ?_
  field_simp

/-- The functions of the interpolated recursion are continuous in the coordinates. -/
theorem continuous_coord {A : X → X → ℝ} {ω : X → ℝ} {a c : ℝ} (hA : ∀ x y, 0 ≤ A x y) (hω : ∀ x, 0 ≤ ω x) (ha : 0 ≤ a) (hσ : 0 ≤ σ) (hrow : ∀ x, ∑ y, A x y * ω y ≤ a * ω x)
    (hML : ∀ h h' x, |M h x - M h' x| ≤ ∑ y, A x y * |h y - h' y|) (hI : ∀ {w : X → ℝ} {G : (X → ℝ) → ℝ}, HasWeight w G → ∃ w', HasWeight w' (fun h => G (interpolate b p h)) ∧ ∑ x, w' x * ω x ≤ c * ∑ x, w x * ω x)
    {w : X → ℝ} (hF : HasWeight w F) (m : ℕ) : Continuous fun κ => coord M S σ b p ρ F m κ := by
  have h : ∃ w', HasWeight w' (interp M S σ (interpolate b p) F m) := by
    induction m with
    | zero => exact ⟨w, hF⟩
    | succ m ih =>
      obtain ⟨w₁, h₁⟩ := ih
      obtain ⟨w₂, h₂, -⟩ := hI h₁
      obtain ⟨w₃, h₃, -⟩ := hasWeight_step (S := S) h₂ hA hω ha hrow hML hσ
      exact ⟨w₃, h₃⟩
  exact h.choose_spec.continuous.comp (continuous_fill b ρ)

end Phi44Eps.Proofs.FrozenLimit
