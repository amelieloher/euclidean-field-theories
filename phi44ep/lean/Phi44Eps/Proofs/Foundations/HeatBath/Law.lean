module

public import Phi44Eps.Proofs.Foundations.HeatBath.Resample
import Phi44Eps.Proofs.S5.Signs.SignSum

/-!
# The law of the finite Ising model and the resampling of one spin

Paper `paper/phi44eps.tex`, lines 749 and 9342–9346. The law is a finite sum over the configurations with the positive probabilities `gibbs b J h σ`; every function is integrable.
The resampling of the spin at `x` is the conditional expectation given the other spins: it is an orthogonal projection in the space `L²` of the law (`sum_gibbs_resample_mul`).
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped Matrix

namespace Phi44Eps.Proofs.HeatBath

open Signs

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The probability of the configuration `σ`. -/
def gibbs (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ) (σ : X → Bool) : ℝ :=
  Real.exp (ferroExponent J h (spinField b σ)) / ∑ τ : X → Bool, Real.exp (ferroExponent J h (spinField b τ))

variable (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ)

private theorem weight_sum_pos : 0 < ∑ τ : X → Bool, Real.exp (ferroExponent J h (spinField b τ)) :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

theorem gibbs_pos (σ : X → Bool) : 0 < gibbs b J h σ := div_pos (Real.exp_pos _) (weight_sum_pos b J h)

theorem sum_gibbs : ∑ σ, gibbs b J h σ = 1 := by
  simp only [gibbs]
  rw [← Finset.sum_div, div_self (weight_sum_pos b J h).ne']

/-! ### The law as a finite sum -/

/-- Signs as Booleans. -/
private def boolSign : Bool ≃ ℤˣ where
  toFun s := if s then 1 else -1
  invFun u := decide (u = 1)
  left_inv s := by cases s <;> decide
  right_inv u := by rcases Int.units_eq_one_or u with rfl | rfl <;> decide

omit [Fintype X] [DecidableEq X] in
private theorem signField_boolSign (σ : X → Bool) : signField b (fun x => boolSign (σ x)) = spinField b σ := by
  funext x
  rw [signField_apply, spinField_apply]
  cases σ x <;> simp [boolSign, spinValue]

private theorem sum_sign_eq (f : (X → ℤˣ) → ℝ) : ∑ s, f s = ∑ σ : X → Bool, f fun x => boolSign (σ x) :=
  (Equiv.sum_comp (Equiv.arrowCongr (Equiv.refl X) boolSign) f).symm

/-- The expectation is a finite sum over the configurations. -/
theorem integral_law (F : (X → ℝ) → ℝ) : ∫ φ, F φ ∂ferroLaw ⊤ b J h = ∑ σ, gibbs b J h σ * F (spinField b σ) := by
  have := ferroExpect_top b J h F
  rw [ferroExpect, sum_sign_eq, sum_sign_eq] at this
  simp only [signWeight, signField_boolSign] at this
  rw [this, Finset.sum_div]
  exact Finset.sum_congr rfl fun σ _ => by rw [gibbs, div_mul_eq_mul_div]

theorem law_real (s : Set (X → ℝ)) (hs : MeasurableSet s) : (ferroLaw ⊤ b J h).real s = ∑ σ, gibbs b J h σ * s.indicator 1 (spinField b σ) := by
  rw [← integral_law, integral_indicator_one hs]

variable {b}

theorem law_real_singleton (hb : 0 < b) (σ : X → Bool) : (ferroLaw ⊤ b J h).real {spinField b σ} = gibbs b J h σ := by
  rw [law_real b J h _ (measurableSet_singleton _), Finset.sum_eq_single σ]
  · simp
  · intro τ _ hτ
    have hn : spinField b τ ∉ ({spinField b σ} : Set (X → ℝ)) := fun hc => hτ (spinField_injective hb hc)
    rw [Set.indicator_of_notMem hn, mul_zero]
  · exact fun hc => absurd (Finset.mem_univ σ) hc

variable (b)

/-- The law gives no mass to the fields that do not come from a configuration. -/
theorem ae_exists_spinField : ∀ᵐ φ ∂ferroLaw ⊤ b J h, ∃ σ, φ = spinField b σ := by
  have := isProbabilityMeasure_ferroLaw_top b J h
  have hfin : (Set.range (spinField b : (X → Bool) → X → ℝ)).Finite := Set.finite_range _
  have h0 : (ferroLaw ⊤ b J h).real (Set.range (spinField b : (X → Bool) → X → ℝ))ᶜ = 0 := by
    rw [law_real b J h _ hfin.measurableSet.compl]
    refine Finset.sum_eq_zero fun σ _ => ?_
    have hn : spinField b σ ∉ (Set.range (spinField b : (X → Bool) → X → ℝ))ᶜ := not_not.2 ⟨σ, rfl⟩
    rw [Set.indicator_of_notMem hn, mul_zero]
  have h1 := (measureReal_eq_zero_iff).1 h0
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with φ hφ
  obtain ⟨σ, hσ⟩ := not_not.1 hφ
  exact ⟨σ, hσ.symm⟩

variable {b}

/-- A property that holds almost surely holds at every configuration. -/
theorem of_ae_law (hb : 0 < b) {p : (X → ℝ) → Prop} (hp : ∀ᵐ φ ∂ferroLaw ⊤ b J h, p φ) (σ : X → Bool) : p (spinField b σ) := by
  by_contra hc
  have h0 : ferroLaw ⊤ b J h {spinField b σ} = 0 := measure_mono_null (Set.singleton_subset_iff.2 hc) (ae_iff.1 hp)
  have h1 := gibbs_pos b J h σ
  rw [← law_real_singleton J h hb σ, measureReal_def, h0, ENNReal.toReal_zero] at h1
  exact lt_irrefl _ h1

theorem ae_law_iff (hb : 0 < b) {p : (X → ℝ) → Prop} : (∀ᵐ φ ∂ferroLaw ⊤ b J h, p φ) ↔ ∀ σ, p (spinField b σ) := by
  refine ⟨of_ae_law J h hb, fun hp => ?_⟩
  filter_upwards [ae_exists_spinField b J h] with φ hφ
  obtain ⟨σ, rfl⟩ := hφ
  exact hp σ

/-! ### Sums over one spin -/

/-- The sum over the configurations, with the spin at `x` summed first. -/
theorem sum_split (x : X) (g : (X → Bool) → ℝ) : ∑ σ, g σ = (∑ σ, (g (Function.update σ x true) + g (Function.update σ x false))) / 2 := by
  let e : (X → Bool) → X → Bool := fun σ => Function.update σ x (!σ x)
  have he : Function.Involutive e := fun σ => by simp [e]
  have h1 : ∑ σ, g (e σ) = ∑ σ, g σ := Equiv.sum_comp he.toPerm g
  have h2 (σ : X → Bool) : g σ + g (e σ) = g (Function.update σ x true) + g (Function.update σ x false) := by
    have h3 : Function.update σ x (σ x) = σ := Function.update_eq_self x σ
    cases hσ : σ x <;> rw [hσ] at h3 <;> simp only [e, hσ, Bool.not_true, Bool.not_false, h3]
    exact add_comm _ _
  have h4 : ∑ σ, (g σ + g (e σ)) = 2 * ∑ σ, g σ := by rw [Finset.sum_add_distrib, h1]; ring
  rw [← Finset.sum_congr rfl fun σ _ => h2 σ, h4]
  ring

/-! ### The conditional law -/

omit [DecidableEq X] in
private theorem ferroExponent_eq (φ : X → ℝ) : ferroExponent J h φ = (φ ⬝ᵥ (J *ᵥ φ)) / 2 + h ⬝ᵥ φ := by
  simp only [ferroExponent, dotProduct, Matrix.mulVec, Finset.mul_sum]
  congr 2
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

variable {J}

/-- The exponent as a function of one spin (line 9342). -/
private theorem ferroExponent_update (hJ : J.IsSymm) (φ : X → ℝ) (x : X) (s : ℝ) :
    ferroExponent J h (Function.update φ x s) = ferroExponent J h (Function.update φ x 0) + s ^ 2 * J x x / 2 + s * ((bondMatrix J *ᵥ φ) x + h x) := by
  set u := Function.update φ x 0 with hu
  have h1 : Function.update φ x s = u + Pi.single x s := by
    funext y
    rcases eq_or_ne y x with rfl | hy
    · simp [hu]
    · simp [hu, hy]
  have h2 : (bondMatrix J *ᵥ φ) x = (J *ᵥ u) x := by
    refine Finset.sum_congr rfl fun y _ => ?_
    rcases eq_or_ne y x with rfl | hy
    · simp [hu, bondMatrix_self]
    · simp [hu, hy, bondMatrix_of_ne J hy.symm]
  have h3 : u ⬝ᵥ (J *ᵥ Pi.single x s) = s * (J *ᵥ u) x := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hJ.eq, dotProduct_single, mul_comm]
  have h4 : (Pi.single x s : X → ℝ) ⬝ᵥ (J *ᵥ Pi.single x s) = s ^ 2 * J x x := by
    rw [single_dotProduct, Matrix.mulVec_single]
    simp
    ring
  rw [h1, ferroExponent_eq, ferroExponent_eq, h2, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, h3, h4, single_dotProduct, dotProduct_add,
    dotProduct_single]
  ring

/-- **The conditional law of one spin**: `plusProb` is the conditional probability of `φ(x) = √b` given the other spins. -/
theorem gibbs_update_true (hJ : J.IsSymm) (x : X) (σ : X → Bool) :
    gibbs b J h (Function.update σ x true) = plusProb b J h x σ * (gibbs b J h (Function.update σ x true) + gibbs b J h (Function.update σ x false)) := by
  set Z := ∑ τ : X → Bool, Real.exp (ferroExponent J h (spinField b τ)) with hZ
  set a := √b * ((bondMatrix J *ᵥ spinField b σ) x + h x) with ha
  set c := Real.exp (ferroExponent J h (Function.update (spinField b σ) x 0) + √b ^ 2 * J x x / 2) with hc
  have h1 : gibbs b J h (Function.update σ x true) = c * Real.exp a / Z := by
    rw [gibbs, ← hZ, spinField_update, ferroExponent_update h hJ, hc, ← Real.exp_add]
    simp only [spinValue, ite_true, ha]
  have h2 : gibbs b J h (Function.update σ x false) = c * Real.exp (-a) / Z := by
    rw [gibbs, ← hZ, spinField_update, ferroExponent_update h hJ, hc, ← Real.exp_add]
    simp only [spinValue, Bool.false_eq_true, ite_false, ha, neg_sq, neg_mul]
  rw [h1, h2, plusProb, ← ha]
  linear_combination -(c / Z) * half_one_add_tanh a

theorem gibbs_update_false (hJ : J.IsSymm) (x : X) (σ : X → Bool) :
    gibbs b J h (Function.update σ x false) = (1 - plusProb b J h x σ) * (gibbs b J h (Function.update σ x true) + gibbs b J h (Function.update σ x false)) := by
  linear_combination -(gibbs_update_true (b := b) h hJ x σ)

/-- The resampling is an orthogonal projection: `E[(R f) g] = E[(R f) (R g)]`. -/
theorem sum_gibbs_resample_mul (hJ : J.IsSymm) (x : X) (f g : (X → Bool) → ℝ) :
    ∑ σ, gibbs b J h σ * (resample b J h x f σ * g σ) = ∑ σ, gibbs b J h σ * (resample b J h x f σ * resample b J h x g σ) := by
  rw [sum_split x, sum_split x fun σ => gibbs b J h σ * (resample b J h x f σ * resample b J h x g σ)]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [resample_update]
  have h1 := gibbs_update_true (b := b) h hJ x σ
  have h2 := gibbs_update_false (b := b) h hJ x σ
  rw [show resample b J h x g σ = plusProb b J h x σ * g (Function.update σ x true) + (1 - plusProb b J h x σ) * g (Function.update σ x false) from rfl]
  linear_combination (resample b J h x f σ * g (Function.update σ x true)) * h1 + (resample b J h x f σ * g (Function.update σ x false)) * h2

/-- The resampling is symmetric. -/
theorem sum_gibbs_resample_symm (hJ : J.IsSymm) (x : X) (f g : (X → Bool) → ℝ) :
    ∑ σ, gibbs b J h σ * (resample b J h x f σ * g σ) = ∑ σ, gibbs b J h σ * (f σ * resample b J h x g σ) := by
  rw [sum_gibbs_resample_mul h hJ]
  have := sum_gibbs_resample_mul (b := b) h hJ x g f
  simp only [mul_comm (resample b J h x g _)] at this
  exact this.symm

end Phi44Eps.Proofs.HeatBath
