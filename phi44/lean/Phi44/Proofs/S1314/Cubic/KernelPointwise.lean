module

public import Phi44.Proofs.S1314.Cubic.KernelLocalization
import Phi44.Proofs.S7.Ref.TorusDistance

/-!
# From a weighted kernel norm to the pointwise envelope

The kernel is constant along each simultaneous-translation orbit.
Its squared norm counts each relative position `N⁴` times, giving
the factor `N⁻²` in the pointwise bound at line 4800.
-/

open Matrix Finset
open scoped Matrix

namespace Phi44.Proofs

public theorem cubic_torusDist_add_right {N : ℕ} [NeZero N] (x y a : TorusSite N) :
    torusDist (x + a) (y + a) = torusDist x y := by
  simp only [torusDist, Pi.add_apply, cdist, add_sub_add_right_eq_sub]

private theorem cubic_relativeWeight_translate {N : ℕ} [NeZero N] (x y z a : TorusSite N) :
    cubicRelativeWeight (x + a, y + a, z + a) = cubicRelativeWeight (x, y, z) := by
  simp only [cubicRelativeWeight, cubic_torusDist_add_right]

private theorem cubic_weighted_source_norm {N : ℕ} [NeZero N] {D a t : ℝ} (hD : 0 ≤ D) (hta : t < a)
    (Z : TorusSite N × TorusSite N × TorusSite N → ℝ)
    (hZ : ∀ p, |Z p| ≤ D / (N : ℝ) ^ 2 * Real.exp (-a * cubicRelativeWeight p)) :
    Real.sqrt (∑ p, (Real.exp (t * cubicRelativeWeight p) * Z p) ^ 2) ≤
      D * coerciveExpMass (2 * (a - t)) := by
  let r := 2 * (a - t)
  let B := coerciveExpMass r
  have hr : 0 < r := by dsimp [r]; linarith
  have hB : 0 ≤ B := (coerciveExpMass_pos hr).le
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos _)
  have hc : Fintype.card (TorusSite N) = N ^ 4 := by simp [TorusSite]
  have hpr (p : TorusSite N × TorusSite N × TorusSite N) :
      (Real.exp (t * cubicRelativeWeight p) * Z p) ^ 2 ≤
        (D / (N : ℝ) ^ 2) ^ 2 * Real.exp (-r * cubicRelativeWeight p) := by
    rw [← sq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
    calc
      _ ≤ (Real.exp (t * cubicRelativeWeight p) *
          (D / (N : ℝ) ^ 2 * Real.exp (-a * cubicRelativeWeight p))) ^ 2 :=
        pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_left (hZ p) (Real.exp_nonneg _)) 2
      _ = _ := by
        rw [mul_left_comm, ← Real.exp_add, mul_pow, ← Real.exp_nat_mul]
        rw [show ((2 : ℕ) : ℝ) * (t * cubicRelativeWeight p + -a * cubicRelativeWeight p) =
          -r * cubicRelativeWeight p by dsimp [r]; ring]
  have hmass (x : TorusSite N) : (∑ j, Real.exp (-r * torusDist x j)) ≤ B :=
    coercive_sum_exp r hr x
  have hmass₀ (x : TorusSite N) : 0 ≤ ∑ j, Real.exp (-r * torusDist x j) :=
    sum_nonneg fun _ _ => Real.exp_nonneg _
  have hsum : (∑ p : TorusSite N × TorusSite N × TorusSite N, Real.exp (-r * cubicRelativeWeight p)) ≤
      (N : ℝ) ^ 4 * B ^ 2 := by
    simp only [Fintype.sum_prod_type, cubicRelativeWeight, mul_add, Real.exp_add, ← mul_sum, ← sum_mul]
    simp_rw [← pow_two]
    have hh (i : TorusSite N) :
        (∑ j, Real.exp (-r * torusDist i j)) ^ 2 ≤ B ^ 2 :=
      pow_le_pow_left₀ (hmass₀ i) (hmass i) 2
    simpa only [sum_const, card_univ, hc, nsmul_eq_mul, Nat.cast_pow] using sum_le_sum (s := univ) (fun i _ => hh i)
  apply (Real.sqrt_le_iff).mpr
  refine ⟨mul_nonneg hD hB, ?_⟩
  refine (sum_le_sum fun p _ => hpr p).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left hsum (sq_nonneg _)).trans_eq ?_
  change (D / (N : ℝ) ^ 2) ^ 2 * ((N : ℝ) ^ 4 * B ^ 2) = (D * B) ^ 2
  field_simp [hN.ne']

private theorem cubic_weighted_kernel_coordinate {N : ℕ} [NeZero N] (t : ℝ)
    (F : TorusSite N × TorusSite N × TorusSite N → ℝ)
    (hF : ∀ x y z a, F (x + a, y + a, z + a) = F (x, y, z))
    (p : TorusSite N × TorusSite N × TorusSite N) :
    (N : ℝ) ^ 2 * (Real.exp (t * cubicRelativeWeight p) * |F p|) ≤
      Real.sqrt (∑ q, (Real.exp (t * cubicRelativeWeight q) * F q) ^ 2) := by
  classical
  let E (q : TorusSite N × TorusSite N × TorusSite N) := Real.exp (t * cubicRelativeWeight q) * F q
  let f (x : TorusSite N) : TorusSite N × TorusSite N × TorusSite N := (p.1 + x, p.2.1 + x, p.2.2 + x)
  have hinj : Function.Injective f := by intro x y he; exact add_left_cancel (congrArg Prod.fst he)
  have hf (x : TorusSite N) : E (f x) = E p := by
    dsimp [E, f]
    rw [hF, cubic_relativeWeight_translate]
  have hc : Fintype.card (TorusSite N) = N ^ 4 := by simp [TorusSite]
  have hs : (N : ℝ) ^ 4 * (E p) ^ 2 ≤ ∑ q, (E q) ^ 2 := by
    calc
      _ = ∑ x : TorusSite N, (E (f x)) ^ 2 := by
        simp only [hf, sum_const, card_univ, hc, nsmul_eq_mul, Nat.cast_pow]
      _ = ∑ q ∈ univ.image f, (E q) ^ 2 := (sum_image (s := univ) (f := fun q => (E q) ^ 2) (fun _ _ _ _ h => hinj h)).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun q _ _ => sq_nonneg (E q)
  have he : (N : ℝ)^2 * (Real.exp (t * cubicRelativeWeight p) * |F p|) =
      Real.sqrt ((N : ℝ)^4 * (E p) ^ 2) := by
    rw [Real.sqrt_mul (by positivity), show (N : ℝ) ^ 4 = ((N : ℝ) ^ 2) ^ 2 by ring,
      Real.sqrt_sq (by positivity), Real.sqrt_sq_eq_abs]
    simp only [E, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
  rw [he]
  exact Real.sqrt_le_sqrt hs

/-- The exponentially localized source gives a localized cubic
resolvent kernel, with constants uniform in the torus size. -/
public theorem cubic_kernel_pointwise {N : ℕ} [NeZero N]
    (A : Matrix (TorusSite N) (TorusSite N) ℝ) (hA : A.PosSemidef)
    {c K u t D a : ℝ} (hc : 0 < c) (hK : 0 ≤ K) (hu : 0 < u)
    (hdec : ∀ i j, |A i j| ≤ K * Real.exp (-c * torusDist i j))
    (ht : 0 ≤ t) (htc : t ≤ c / 4) (hD : 0 ≤ D) (hta : t < a)
    (hsmall : t ^ 2 * (6 * K * ((32 / c ^ 2) * coerciveExpMass (c / 4))) ≤ u)
    (Z : TorusSite N × TorusSite N × TorusSite N → ℝ)
    (hZ : ∀ p, |Z p| ≤ D / (N : ℝ) ^ 2 * Real.exp (-a * cubicRelativeWeight p))
    (hF : ∀ x y z a, ((cubicTensorMatrix A u)⁻¹ *ᵥ Z) (x + a, y + a, z + a) =
      ((cubicTensorMatrix A u)⁻¹ *ᵥ Z) (x, y, z))
    (p : TorusSite N × TorusSite N × TorusSite N) :
    |((cubicTensorMatrix A u)⁻¹ *ᵥ Z) p| ≤
      ((2 / u) * (D * coerciveExpMass (2 * (a - t)))) / (N : ℝ) ^ 2 *
        Real.exp (-t * cubicRelativeWeight p) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos _)
  have hn := cubic_tensor_weighted_inverse A hA hc hK hu hdec ht htc hsmall Z
  have hpt := cubic_weighted_kernel_coordinate t _ hF p
  let W := Real.sqrt (∑ q, (Real.exp (t * cubicRelativeWeight q) * ((cubicTensorMatrix A u)⁻¹ *ᵥ Z) q) ^ 2)
  calc
    _ = (((N : ℝ) ^ 2 * (Real.exp (t * cubicRelativeWeight p) *
        |((cubicTensorMatrix A u)⁻¹ *ᵥ Z) p|)) / (N : ℝ) ^ 2) *
        Real.exp (-t * cubicRelativeWeight p) := by
      rw [show -t * cubicRelativeWeight p = -(t * cubicRelativeWeight p) by ring, Real.exp_neg]
      field_simp
    _ ≤ (W / (N : ℝ) ^ 2) * Real.exp (-t * cubicRelativeWeight p) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hpt (by positivity)) (Real.exp_nonneg _)
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hn.trans ?_) (by positivity))
        (Real.exp_nonneg _)
      exact mul_le_mul_of_nonneg_left (cubic_weighted_source_norm hD hta Z hZ) (by positivity)

end Phi44.Proofs
