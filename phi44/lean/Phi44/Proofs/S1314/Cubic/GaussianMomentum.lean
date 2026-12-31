module

public import Phi44.Proofs.S1314.Cubic.FourierVariance
public import Phi44.Proofs.S1314.Cubic.SourceFourier
public import Phi44.Proofs.S1314.Cubic.ReferenceDispersion

/-!
# The finite Gaussian cubic integral

The exact Gaussian norm is the two-momentum sum in line 4853.
The profile and precision bounds allow the dyadic estimates in
line 4857 to be applied to this sum.
-/

open Matrix MeasureTheory Finset Complex
open scoped Matrix ComplexConjugate

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N]

@[expose] public noncomputable def cubicReferenceIntegrand (b : ℕ) [NeZero b] (m N : ℕ) [NeZero N]
    (ν t u : ℝ) (p q : TorusSite N) : ℝ :=
  ‖cubicReferenceMultiplier b m N ν t (p, q, -p - q)‖ ^ 2 *
    cubicGridWeight (fun k => (cubicReferenceSymbol (b := b) m ν t k)⁻¹) u p q

private theorem sum_zero_total {F : TorusSite N × TorusSite N × TorusSite N → ℝ}
    (hF : ∀ p : TorusSite N × TorusSite N × TorusSite N, p.1 + p.2.1 + p.2.2 ≠ 0 → F p = 0) :
    (∑ p, F p) = ∑ p, ∑ q, F (p, q, -p - q) := by
  simp only [Fintype.sum_prod_type]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  have h (r : TorusSite N) : F (p, q, r) = if r = -p - q then F (p, q, -p - q) else 0 := by
    split_ifs with hr
    · rw [hr]
    · apply hF
      refine fun he => hr ?_
      change p + q + r = 0 at he
      calc
        r = -(p + q) := eq_neg_of_add_eq_zero_right he
        _ = -p - q := by abel
  calc
    _ = ∑ r : TorusSite N, if r = -p - q then F (p, q, -p - q) else 0 :=
      sum_congr rfl fun r _ => h r
    _ = _ := by simp only [Finset.sum_ite_eq', mem_univ, ite_true]

/-- The factor six and the factor of the inverse eighth power of
the side in the Gaussian norm follow from the tensor covariance. -/
public theorem cubic_gaussian_momentum_norm (ha : GaussianReference.alias.Stmt)
    {b : ℕ} [NeZero b] (hb : 3 ≤ b) (hbodd : Odd b) (hN : Even N) (m : ℕ)
    {ν t u : ℝ} (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : t ∈ Set.Ioc (0 : ℝ) 1) (hu : 0 < u)
    (hC : (refCov b m N ν t).PosDef) (hmass : 1 ≤ t * (N : ℝ) ^ 2) :
    (sqNorm (refLaw b m N ν t) (fun φ => (cubicReferenceSolution b m N ν t u φ : ℂ))).toReal =
      6 * (∑ p, ∑ q, cubicReferenceIntegrand b m N ν t u p q) / (N : ℝ) ^ 8 := by
  let C := refCov b m N ν t
  let K := cubicReferenceKernel b m N ν t u
  let c (p : TorusSite N) := cubicReferenceSymbol (b := b) m ν t p
  let S (p : TorusSite N) := (c p)⁻¹
  let Z := cubicReferenceSource b m N ν t
  let E (p : TorusSite N × TorusSite N × TorusSite N) :=
    c p.1 * c p.2.1 * c p.2.2 * ‖cubicTensorTransform (fun x => (K x : ℂ)) p‖ ^ 2
  obtain ⟨h₁, h₂⟩ := cubic_referenceKernel_symmetric m hC hu
  have he (p x : TorusSite N) : ∑ y, (C x y : ℂ) * formWave p y = (c p : ℂ) * formWave p x :=
    ha b hb hbodd N hN m ν hν t ht.1 p x
  have hnt : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hs (p : TorusSite N) : 0 < S p := by
    refine lt_of_lt_of_le ?_ (cubic_reference_precision_lower hb hbodd m hν ht hmass p)
    have hp : (0 : ℝ) < cubicLegRadius p := by exact_mod_cast Nat.succ_pos (cubicGridRadius p)
    positivity
  have hw (p : TorusSite N × TorusSite N × TorusSite N) (hp : p.1 + p.2.1 + p.2.2 ≠ 0) :
      E p = 0 := by
    have hcos := cubic_tensorTransform_zero_off_sector (fun x => (K x : ℂ))
      (fun i j k a => congrArg Complex.ofReal (cubic_referenceKernel_translate ha hb hbodd hN m hν ht hC hu a i j k))
      p hp
    simp [E, hcos]
  rw [cubic_refLaw_eq_gibbs hC]
  change (sqNorm (gibbsLaw (cubicQuadratic C⁻¹)) (fun φ => (cubicWickTensor C K φ : ℂ))).toReal = _
  rw [cubic_wickTensor_fourier_norm C hC c he K h₁ h₂]
  change (6 / (N : ℝ) ^ 12) * ∑ p, E p = _
  rw [sum_zero_total hw]
  have hh (p q : TorusSite N) :
      E (p, q, -p - q) = (N : ℝ) ^ 4 * cubicReferenceIntegrand b m N ν t u p q := by
    let r := -p - q
    let d := u + S p + S q + S r
    have hd : 0 < d := by dsimp [d]; linarith only [hu, hs p, hs q, hs r]
    have hk := cubic_referenceKernel_fourier ha hb hbodd hN m hν ht hu hC (p, q, r)
    have hK : cubicTensorTransform (fun x => (K x : ℂ)) (p, q, r) =
        cubicTensorTransform (fun x => (Z x : ℂ)) (p, q, r) / (d : ℂ) := hk
    have hmul : ‖cubicReferenceMultiplier b m N ν t (p, q, r)‖ ^ 2 =
        ((N : ℝ) ^ 4)⁻¹ * ‖cubicTensorTransform (fun x => (Z x : ℂ)) (p, q, r)‖ ^ 2 := by
      simp only [cubicReferenceMultiplier, norm_mul, norm_inv, norm_pow, Complex.norm_natCast, mul_pow, inv_pow]
      rw [← pow_mul]
    change c p * c q * c r * ‖cubicTensorTransform (fun x => (K x : ℂ)) (p, q, r)‖ ^ 2 =
      (N : ℝ) ^ 4 * (‖cubicReferenceMultiplier b m N ν t (p, q, r)‖ ^ 2 *
        ((S p)⁻¹ * (S q)⁻¹ * (S r)⁻¹ / d ^ 2))
    rw [hK, hmul, norm_div, Complex.norm_real, Real.norm_of_nonneg hd.le, div_pow]
    simp only [S, inv_inv]
    field_simp [hnt, hd.ne']
  simp_rw [hh, ← mul_sum]
  field_simp

/-- The actual Gaussian squared norm times the rate is bounded
uniformly in the block scale and in the massive torus. -/
public theorem cubic_gaussian_momentum_uniform (hR : GaussianReference.Stmt) (ha : GaussianReference.alias.Stmt) :
    ∃ B > (0 : ℝ), ∀ (b : ℕ) [NeZero b], 3 ≤ b → Odd b →
      ∀ (N : ℕ) [NeZero N], Even N → ∀ m : ℕ, ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2,
      ∀ t ∈ Set.Ioc (0 : ℝ) 1, 1 ≤ t * (N : ℝ) ^ 2 → ∀ u > (0 : ℝ),
      u * (sqNorm (refLaw b m N ν t) (fun φ => (cubicReferenceSolution b m N ν t u φ : ℂ))).toReal ≤ B := by
  obtain ⟨c, hc, K, hK, hR⟩ := hR
  let P := (K * Real.exp (2 * c) * coerciveExpMass (c / 2)) ^ 3
  let a : ℝ := 1 / 72
  refine ⟨6 * P ^ 2 * (256000000 / a ^ 4), ?_, ?_⟩
  · have hM : 0 < coerciveExpMass (c / 2) := coerciveExpMass_pos (half_pos hc)
    have hP : 0 < P := pow_pos (mul_pos (mul_pos hK (Real.exp_pos _)) hM) _
    dsimp [a]
    positivity
  intro b _ hb ho N _ hN m ν hν t ht hm u hu
  obtain ⟨hC, _, _, _, _, _, hprof, _, hrow, _, _⟩ := (hR b hb ho).1 N hN m ν hν t ht
  have hp (x : TorusSite (b ^ m * N)) (y : TorusSite N) :
      |condMean b 0 m N ν t x y| ≤
        K / ((b : ℝ) ^ m) * Real.exp (-c * torusDist x (scaleSite (b ^ m) y) / (b : ℝ) ^ m) := by
    have h := hprof 0 (Nat.zero_le m) x y
    simp only [Nat.sub_zero, div_eq_mul_inv, mul_assoc] at h ⊢
    exact (le_add_of_nonneg_right (by positivity)).trans ((le_add_of_nonneg_right (by positivity)).trans h)
  let S (p : TorusSite N) := (cubicReferenceSymbol (b := b) m ν t p)⁻¹
  have hS (p : TorusSite N) : a * (cubicLegRadius p : ℝ) ^ 2 / (N : ℝ) ^ 2 ≤ S p :=
    cubic_reference_precision_lower hb ho m hν ht hm p
  have hS₀ (p : TorusSite N) : 0 ≤ S p := (by dsimp [a]; positivity : 0 ≤ a * (cubicLegRadius p : ℝ) ^ 2 / (N : ℝ) ^ 2).trans (hS p)
  have hf (p q : TorusSite N) :
      cubicReferenceIntegrand b m N ν t u p q ≤ P ^ 2 * cubicGridWeight S u p q := by
    have h := cubic_referenceMultiplier_bound m hc hK.le ht.1.le hrow hp (p, q, -p - q)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h 2)
      (by unfold cubicGridWeight; exact div_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr (hS₀ p))
        (inv_nonneg.mpr (hS₀ q))) (inv_nonneg.mpr (hS₀ _))) (sq_nonneg _))
  have hg := cubic_momentum_uniform (show 0 < a by norm_num [a]) hu S hS (cubicGridWeight S u) (fun _ _ => le_rfl)
  rw [cubic_gaussian_momentum_norm ha hb ho hN m hν ht hu hC hm]
  have hsum : ∑ p, ∑ q, cubicReferenceIntegrand b m N ν t u p q ≤
      P ^ 2 * ∑ p, ∑ q, cubicGridWeight S u p q := by
    simpa only [Finset.mul_sum] using sum_le_sum (fun p _ => sum_le_sum fun q _ => hf p q)
  calc
    _ ≤ u * (6 * (P ^ 2 * ∑ p, ∑ q, cubicGridWeight S u p q) / (N : ℝ) ^ 8) := by
      gcongr
    _ = 6 * P ^ 2 * (u * ((∑ p, ∑ q, cubicGridWeight S u p q) / (N : ℝ) ^ 8)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hg (by positivity)

end Phi44.Proofs
