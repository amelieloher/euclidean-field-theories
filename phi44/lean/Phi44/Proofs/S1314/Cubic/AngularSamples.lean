module

public import Phi44.Proofs.S1314.Cubic.AngularSymbols

/-!
# Sampling the periodic integrand

The centered representatives and the unwrapped third argument
give the same symbols as the torus momentum indices.
-/

open Matrix Complex Set
open scoped Matrix ComplexConjugate

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N]

private theorem angular_lift (p : TorusSite N) (d : Site)
    (hd : ∀ i, (d i : ZMod N) = p i) :
    ∃ n : Site, ∀ i, 2 * Real.pi * (d i : ℝ) / N =
      torusMomentum p i + (n i : ℝ) * (2 * Real.pi) := by
  let n (i : Fin 4) := d i / (N : ℤ)
  refine ⟨n, fun i => ?_⟩
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have he : ((p i).val : ℤ) + (N : ℤ) * n i = d i := by
    rw [← hd, ZMod.val_intCast]
    exact Int.emod_add_mul_ediv _ _
  have he' : ((p i).val : ℝ) + (N : ℝ) * (n i : ℝ) = (d i : ℝ) := by exact_mod_cast he
  rw [← he', torusMomentum]
  field_simp [hn]

private theorem angular_centered_shift (p : TorusSite N) :
    ∃ n : Site, ∀ i, cubicCenteredMomentum p i =
      torusMomentum p i + (n i : ℝ) * (2 * Real.pi) :=
  angular_lift p (fun i => (p i).valMinAbs) (fun i => ZMod.coe_valMinAbs (p i))

private theorem angular_third_shift (p q : TorusSite N) :
    ∃ n : Site, ∀ i, (-cubicCenteredMomentum p - cubicCenteredMomentum q) i =
      torusMomentum (-p - q) i + (n i : ℝ) * (2 * Real.pi) := by
  let d (i : Fin 4) : ℤ := -(p i).valMinAbs - (q i).valMinAbs
  obtain ⟨n, hn⟩ := angular_lift (-p - q) d (by
    intro i
    simp [d, Int.cast_sub, ZMod.coe_valMinAbs])
  refine ⟨n, fun i => ?_⟩
  rw [← hn]
  simp only [Pi.neg_apply, Pi.sub_apply, cubicCenteredMomentum, d, Int.cast_neg, Int.cast_sub]
  ring

private theorem precision_shift {s : ℕ} [NeZero s] (τ ν t : ℝ) {p q : Fin 4 → ℝ} (n : Site)
    (h : ∀ i, p i = q i + (n i : ℝ) * (2 * Real.pi)) :
    cubicAngularPrecision s τ ν t p = cubicAngularPrecision s τ ν t q := by
  unfold cubicAngularPrecision
  have he (i : Fin 4) : (p i : ℂ) = (q i : ℂ) + (n i : ℂ) * (2 * Real.pi) := by
    rw [h]
    push_cast
    rfl
  simp_rw [he, periodicRefPrecision_translate]

private theorem profile_shift {s : ℕ} [NeZero s] (τ ν t : ℝ) {p q : Fin 4 → ℝ} (n : Site)
    (h : ∀ i, p i = q i + (n i : ℝ) * (2 * Real.pi)) (d : Site) :
    periodicRefProfile s τ ν t (fun i => (p i : ℂ)) d none =
      periodicRefProfile s τ ν t (fun i => (q i : ℂ)) d none := by
  have he (i : Fin 4) : (p i : ℂ) = (q i : ℂ) + (n i : ℂ) * (2 * Real.pi) := by
    rw [h]
    push_cast
    rfl
  simp_rw [he, periodicRefProfile_translate]

@[expose] public noncomputable def cubicAngularWeight (s : ℕ) [NeZero s]
    (τ ν t u : ℝ) (z : CubicAngularPair) : ℝ :=
  let p := z.1
  let q := z.2
  let r := -p - q
  let a := cubicAngularPrecision s τ ν t p
  let b := cubicAngularPrecision s τ ν t q
  let c := cubicAngularPrecision s τ ν t r
  ‖cubicProfileMultiplier s τ ν t (fun i => (p i : ℂ)) (fun i => (q i : ℂ)) (fun i => (r i : ℂ))‖ ^ 2 *
    (a⁻¹ * b⁻¹ * c⁻¹ / (u + a + b + c) ^ 2)

/-- The three actual finite-volume inverse covariances and the
normalized source multiplier sample the periodic angular formula. -/
public theorem cubic_angular_samples {b : ℕ} [NeZero b] (hb : 3 ≤ b) (ho : Odd b) (hN : Even N)
    (m : ℕ) {ν t : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 2) (ht : t ∈ Ioc (0 : ℝ) 1)
    (ha : GaussianReference.alias.Stmt)
    (hrow : (condMean b 0 m N ν t *ᵥ fun _ => 1) =
      fun _ => ((b : ℝ) ^ m)⁻¹ * (1 + tau b m * t)⁻¹)
    (u : ℝ) (p q : TorusSite N) :
    let a := cubicCenteredMomentum p
    let d := cubicCenteredMomentum q
    cubicAngularPrecision (b ^ m) (tau b m) ν t a = (cubicReferenceSymbol (b := b) m ν t p)⁻¹ ∧
    cubicAngularPrecision (b ^ m) (tau b m) ν t d = (cubicReferenceSymbol (b := b) m ν t q)⁻¹ ∧
    cubicAngularPrecision (b ^ m) (tau b m) ν t (-a - d) = (cubicReferenceSymbol (b := b) m ν t (-p - q))⁻¹ ∧
    cubicAngularWeight (b ^ m) (tau b m) ν t u (a, d) = cubicReferenceIntegrand b m N ν t u p q := by
  intro a d
  let s := b ^ m
  have : NeZero s := ⟨pow_ne_zero _ (NeZero.ne b)⟩
  let τ := tau b m
  obtain ⟨np, hp⟩ := angular_centered_shift p
  obtain ⟨nq, hq⟩ := angular_centered_shift q
  obtain ⟨nr, hr⟩ := angular_third_shift p q
  have hν₀ : 0 ≤ ν := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hν.1
  have H (k : TorusSite N) : cubicAngularPrecision s τ ν t (torusMomentum k) =
      (cubicReferenceSymbol (b := b) m ν t k)⁻¹ := by
    rw [cubicAngularPrecision, periodicRefPrecision_ofReal ho.pow _ ν t hν₀ ht.1, Complex.ofReal_re]
    rfl
  have h₁ := (precision_shift τ ν t np hp).trans (H p)
  have h₂ := (precision_shift τ ν t nq hq).trans (H q)
  have h₃ := (precision_shift τ ν t nr hr).trans (H (-p - q))
  refine ⟨h₁, h₂, h₃, ?_⟩
  have hM : cubicProfileMultiplier s τ ν t (fun i => (a i : ℂ)) (fun i => (d i : ℂ))
      (fun i => ((-a - d) i : ℂ)) = cubicReferenceMultiplier b m N ν t (p, q, -p - q) := by
    rw [cubic_referenceMultiplier_periodic hb ho hN m hν ht ha hrow p q (-p - q) (by abel)]
    unfold cubicProfileMultiplier
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    have hp' : ∀ i, a i = torusMomentum p i + (np i : ℝ) * (2 * Real.pi) := hp
    have hq' : ∀ i, d i = torusMomentum q i + (nq i : ℝ) * (2 * Real.pi) := hq
    have hr' : ∀ i, (-a - d) i = torusMomentum (-p - q) i + (nr i : ℝ) * (2 * Real.pi) := hr
    rw [profile_shift τ ν t np hp' (liftSite x), profile_shift τ ν t nq hq' (liftSite x),
      profile_shift τ ν t nr hr' (liftSite x)]
  change ‖cubicProfileMultiplier s τ ν t (fun i => (a i : ℂ)) (fun i => (d i : ℂ))
      (fun i => ((-a - d) i : ℂ))‖ ^ 2 *
      ((cubicAngularPrecision s τ ν t a)⁻¹ * (cubicAngularPrecision s τ ν t d)⁻¹ *
        (cubicAngularPrecision s τ ν t (-a - d))⁻¹ /
          (u + cubicAngularPrecision s τ ν t a + cubicAngularPrecision s τ ν t d +
            cubicAngularPrecision s τ ν t (-a - d)) ^ 2) = _
  rw [hM, h₁, h₂, h₃]
  rfl

end Phi44.Proofs
