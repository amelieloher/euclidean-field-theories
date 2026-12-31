module

public import Phi44Eps.Defs.Core.FreeState
public import Phi44Eps.Proofs.S5.Signs.SignSum
import Phi44Eps.Proofs.S5.Field.Monotone
import Mathlib.Combinatorics.SetFamily.FourFunctions

/-!
# Means of signs as finite sums, and the inequality FKG for them

For the inequality of Ding, Song and Sun (`paper/phi44eps.tex`, lines 918 and 925). `signMean J g o` is the mean of the sign at `o` in the
field `g`, written as a quotient of finite sums.

* `fieldMean_ferroLaw_top`: it is the mean of `ferroLaw ⊤ 1 J g`;
* `sign_sum_mul_le`: two signs are nonnegatively correlated in every field;
* `signMean_mono`: the mean is nondecreasing in the field;
* `signMean_neg`: it is odd in the field.
-/

@[expose] public noncomputable section

namespace Phi44Eps.Proofs.DSS

open Signs

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The sum of the weights of all sign vectors. -/
def signZ (J : Matrix X X ℝ) (g : X → ℝ) : ℝ := ∑ s : X → ℤˣ, signWeight 1 J g s

/-- The weighted sum of the sign at `o`. -/
def signN (J : Matrix X X ℝ) (g : X → ℝ) (o : X) : ℝ := ∑ s : X → ℤˣ, signWeight 1 J g s * signField 1 s o

/-- The mean of the sign at `o` in the field `g`. -/
def signMean (J : Matrix X X ℝ) (g : X → ℝ) (o : X) : ℝ := signN J g o / signZ J g

theorem signZ_pos (J : Matrix X X ℝ) (g : X → ℝ) : 0 < signZ J g := sum_signWeight_pos 1 J g

theorem fieldMean_ferroLaw_top (J : Matrix X X ℝ) (g : X → ℝ) (o : X) : fieldMean (ferroLaw ⊤ 1 J g) o = signMean J g o :=
  ferroExpect_top 1 J g fun φ => φ o

omit [Fintype X] [DecidableEq X] in
theorem signField_one_cases (s : X → ℤˣ) (x : X) : signField 1 s x = 1 ∨ signField 1 s x = -1 := by
  rw [signField_one_apply]
  rcases Int.units_eq_one_or (s x) with h | h <;> simp [h]

private theorem monotone_sign : Monotone fun u : ℤˣ => ((u : ℤ) : ℝ) := fun _ _ h => Int.cast_le.mpr (Units.val_le_val.mpr h)

omit [Fintype X] [DecidableEq X] in
private theorem monotone_signField : Monotone (signField 1 : (X → ℤˣ) → X → ℝ) := by
  intro s t hst x
  rw [signField_one_apply, signField_one_apply]
  exact Int.cast_le.mpr (Units.val_le_val.mpr (hst x))

omit [Fintype X] [DecidableEq X] in
private theorem signField_inf (s t : X → ℤˣ) : signField 1 (s ⊓ t) = signField 1 s ⊓ signField 1 t := by
  funext x
  rw [Pi.inf_apply]
  simp only [signField_one_apply, Pi.inf_apply]
  exact monotone_sign.map_inf (s x) (t x)

omit [Fintype X] [DecidableEq X] in
private theorem signField_sup (s t : X → ℤˣ) : signField 1 (s ⊔ t) = signField 1 s ⊔ signField 1 t := by
  funext x
  rw [Pi.sup_apply]
  simp only [signField_one_apply, Pi.sup_apply]
  exact monotone_sign.map_sup (s x) (t x)

/-- The inequality FKG for signs and nonnegative functions. -/
private theorem fkg_sign {J : Matrix X X ℝ} (hJ : IsFerromagnetic J) (g : X → ℝ) {F G : (X → ℤˣ) → ℝ} (hF₀ : 0 ≤ F) (hG₀ : 0 ≤ G)
    (hF : Monotone F) (hG : Monotone G) :
    (∑ s, signWeight 1 J g s * F s) * ∑ s, signWeight 1 J g s * G s ≤ signZ J g * ∑ s, signWeight 1 J g s * (F s * G s) := by
  refine fkg F G (signWeight 1 J g) (fun s => (signWeight_pos 1 J g s).le) hF₀ hG₀ hF hG fun s t => ?_
  simp only [signWeight]
  rw [← Real.exp_add, ← Real.exp_add, signField_inf, signField_sup]
  exact Real.exp_le_exp.mpr (ferroExponent_supermodular hJ g _ _)

private theorem sum_mul_add_one (J : Matrix X X ℝ) (g : X → ℝ) (F : (X → ℤˣ) → ℝ) :
    ∑ s, signWeight 1 J g s * (F s + 1) = (∑ s, signWeight 1 J g s * F s) + signZ J g := by
  simp only [mul_add, mul_one, Finset.sum_add_distrib, signZ]

omit [Fintype X] [DecidableEq X] in
private theorem monotone_sign_add_one (x : X) : Monotone fun s : X → ℤˣ => signField 1 s x + 1 :=
  fun _ _ h => by simpa using monotone_signField h x

omit [Fintype X] [DecidableEq X] in
private theorem sign_add_one_nonneg (x : X) : (0 : (X → ℤˣ) → ℝ) ≤ fun s => signField 1 s x + 1 := by
  intro s
  rcases signField_one_cases s x with h | h <;> simp [h]

/-- Two signs are nonnegatively correlated in every field. -/
theorem sign_sum_mul_le {J : Matrix X X ℝ} (hJ : IsFerromagnetic J) (g : X → ℝ) (x y : X) :
    signN J g x * signN J g y ≤ signZ J g * ∑ s, signWeight 1 J g s * (signField 1 s x * signField 1 s y) := by
  have key := fkg_sign hJ g (sign_add_one_nonneg x) (sign_add_one_nonneg y) (monotone_sign_add_one x) (monotone_sign_add_one y)
  have h : ∑ s, signWeight 1 J g s * ((signField 1 s x + 1) * (signField 1 s y + 1)) =
      (∑ s, signWeight 1 J g s * (signField 1 s x * signField 1 s y)) + signN J g x + signN J g y + signZ J g := by
    simp only [signN, signZ, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [h, sum_mul_add_one, sum_mul_add_one] at key
  change (signN J g x + _) * (signN J g y + _) ≤ _ at key
  linarith only [key]

omit [DecidableEq X] in
/-- The weight in the field `g + k`. -/
theorem signWeight_add (J : Matrix X X ℝ) (g k : X → ℝ) (s : X → ℤˣ) :
    signWeight 1 J (g + k) s = signWeight 1 J g s * Real.exp (∑ x, k x * signField 1 s x) := by
  rw [signWeight, signWeight, ← Real.exp_add]
  congr 1
  simp only [ferroExponent, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

/-- The mean of a sign is nondecreasing in the field. -/
theorem signMean_mono {J : Matrix X X ℝ} (hJ : IsFerromagnetic J) {g g' : X → ℝ} (h : g ≤ g') (o : X) : signMean J g o ≤ signMean J g' o := by
  obtain ⟨k, hk, rfl⟩ : ∃ k : X → ℝ, 0 ≤ k ∧ g' = g + k := ⟨g' - g, sub_nonneg.mpr h, by simp⟩
  have key := fkg_sign hJ g (G := fun s => Real.exp (∑ x, k x * signField 1 s x)) (sign_add_one_nonneg o) (fun s => (Real.exp_pos _).le)
    (monotone_sign_add_one o) fun s t hst => Real.exp_le_exp.mpr
      (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (monotone_signField hst x) (hk x))
  have hZ : ∑ s, signWeight 1 J g s * Real.exp (∑ x, k x * signField 1 s x) = signZ J (g + k) := by
    simp only [signZ, signWeight_add]
  have hN : ∑ s, signWeight 1 J g s * ((signField 1 s o + 1) * Real.exp (∑ x, k x * signField 1 s x)) = signN J (g + k) o + signZ J (g + k) := by
    simp only [signN, signZ, signWeight_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [hZ, hN, sum_mul_add_one] at key
  change (signN J g o + _) * _ ≤ _ at key
  rw [signMean, signMean, div_le_div_iff₀ (signZ_pos J g) (signZ_pos J _)]
  linarith only [key]

omit [Fintype X] [DecidableEq X] in
private theorem signField_neg (s : X → ℤˣ) : signField 1 (-s) = -signField 1 s := by
  funext x
  simp [signField_one_apply]

omit [DecidableEq X] in
private theorem signWeight_neg (J : Matrix X X ℝ) (g : X → ℝ) (s : X → ℤˣ) : signWeight 1 J (-g) (-s) = signWeight 1 J g s := by
  rw [signWeight, signWeight, signField_neg]
  simp [ferroExponent]

/-- The mean of a sign is odd in the field. -/
theorem signMean_neg (J : Matrix X X ℝ) (g : X → ℝ) (o : X) : signMean J (-g) o = -signMean J g o := by
  have hZ : signZ J (-g) = signZ J g := by
    rw [signZ, ← Equiv.sum_comp (Equiv.neg (X → ℤˣ))]
    exact Finset.sum_congr rfl fun s _ => signWeight_neg J g s
  have hN : signN J (-g) o = -signN J g o := by
    rw [signN, ← Equiv.sum_comp (Equiv.neg (X → ℤˣ)), signN, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Equiv.neg_apply, signWeight_neg, signField_neg, Pi.neg_apply, mul_neg]
  rw [signMean, signMean, hZ, hN, neg_div]

theorem signMean_zero (J : Matrix X X ℝ) (o : X) : signMean J 0 o = 0 := by
  have h := signMean_neg J 0 o
  rw [neg_zero] at h
  linarith only [h]

end Phi44Eps.Proofs.DSS
