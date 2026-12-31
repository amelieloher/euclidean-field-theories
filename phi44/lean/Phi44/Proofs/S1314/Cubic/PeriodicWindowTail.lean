module

public import Phi44.Proofs.S1314.Cubic.PeriodicCutoff
import Phi44.Proofs.S1314.Cubic.GridCutoffs

/-!
# Uniform small-leg error for the periodic sum

At rates bounded away from zero the lattice estimate controls
the ball about zero and the thin tail outside that ball.
-/

open Matrix Finset Set
open scoped Matrix

namespace Phi44.Proofs

private theorem angular_window_discrete_cover {N : ℕ} [NeZero N] {ρ e : ℝ} (hρ : 0 < ρ)
    (he : e = ρ ^ 2 / 144) {S : ℕ} (hS : ρ * (N : ℝ) ≤ S)
    {s : ℕ} [NeZero s] (τ ν t : ℝ) (p q : TorusSite N)
    (G : TorusSite N → ℝ)
    (hG : ∀ k : TorusSite N, (1 / 72 : ℝ) * (cubicLegRadius k : ℝ) ^ 2 / (N : ℝ) ^ 2 ≤ G k)
    (h₁ : cubicAngularPrecision s τ ν t (cubicCenteredMomentum p) = G p)
    (h₂ : cubicAngularPrecision s τ ν t (cubicCenteredMomentum q) = G q)
    (h₃ : cubicAngularPrecision s τ ν t (-cubicCenteredMomentum p - cubicCenteredMomentum q) = G (-p - q))
    (hχ : cubicAngularWindow s τ ν t e (cubicCenteredMomentum p, cubicCenteredMomentum q) ≠ 1) :
    cubicGridRadius p ≤ S ∨ cubicGridRadius q ≤ S ∨ cubicGridRadius (-p - q) ≤ S := by
  have he₀ : 0 < e := by rw [he]; positivity
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos _)
  have H (k : TorusSite N) (hk : G k < 2 * e) : cubicGridRadius k ≤ S := by
    have hh := (hG k).trans hk.le
    rw [he] at hh
    have hs : (cubicLegRadius k : ℝ) ≤ ρ * N := by
      apply le_of_sq_le_sq _ (by positivity)
      have hj := (div_le_iff₀ (show 0 < (N : ℝ) ^ 2 by positivity)).mp hh
      rw [mul_pow]
      nlinarith only [hj]
    have hcast : (cubicGridRadius k : ℝ) ≤ (cubicLegRadius k : ℝ) := Nat.cast_le.mpr (Nat.le_succ _)
    exact (Nat.cast_le (α := ℝ)).mp (hcast.trans (hs.trans hS))
  by_contra! h
  obtain ⟨hp, hq, hr⟩ := h
  have hP : 2 * e ≤ G p := le_of_not_gt (fun h => (not_le_of_gt hp) (H p h))
  have hQ : 2 * e ≤ G q := le_of_not_gt (fun h => (not_le_of_gt hq) (H q h))
  have hR : 2 * e ≤ G (-p - q) := le_of_not_gt (fun h => (not_le_of_gt hr) (H (-p - q) h))
  exact hχ (by
    change cubicLegCutoff e (cubicAngularPrecision s τ ν t (cubicCenteredMomentum p)) *
      cubicLegCutoff e (cubicAngularPrecision s τ ν t (cubicCenteredMomentum q)) *
      cubicLegCutoff e (cubicAngularPrecision s τ ν t (-cubicCenteredMomentum p - cubicCenteredMomentum q)) = 1
    rw [h₁, h₂, h₃, cubic_leg_cutoff_one he₀ hP, cubic_leg_cutoff_one he₀ hQ,
      cubic_leg_cutoff_one he₀ hR, one_mul, one_mul])

private theorem small_leg_dominated {N : ℕ} [NeZero N] {A S : ℕ} (F χ : TorusSite N → TorusSite N → ℝ)
    (hF : ∀ p q, 0 ≤ F p q) (hχ : ∀ p q, χ p q ∈ Set.Icc (0 : ℝ) 1)
    (hχS : ∀ p q, χ p q ≠ 1 →
      cubicGridRadius p ≤ S ∨ cubicGridRadius q ≤ S ∨ cubicGridRadius (-p - q) ≤ S) :
    (∑ p, ∑ q, (1 - χ p q) * F p q) / (N : ℝ) ^ 8 ≤
      (∑ p, ∑ q, if cubicPairRadius p q ≤ A then F p q else 0) / (N : ℝ) ^ 8 +
      (∑ p, ∑ q, if A ≤ cubicPairRadius p q ∧
        (cubicGridRadius p ≤ S ∨ cubicGridRadius q ≤ S ∨ cubicGridRadius (-p - q) ≤ S)
        then F p q else 0) / (N : ℝ) ^ 8 := by
  rw [← add_div, ← Finset.sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun p _ => ?_
  rw [← Finset.sum_add_distrib]
  refine sum_le_sum fun q _ => ?_
  have h₀ (P : Prop) [Decidable P] : 0 ≤ if P then F p q else 0 := by split_ifs <;> first | exact hF p q | exact le_rfl
  by_cases h : χ p q = 1
  · rw [h, sub_self, zero_mul]
    exact add_nonneg (h₀ _) (h₀ _)
  have hb : (1 - χ p q) * F p q ≤ F p q :=
    mul_le_of_le_one_left (hF p q) (sub_le_self _ (hχ p q).1)
  by_cases hA : cubicPairRadius p q ≤ A
  · rw [ite_eq_left hA]
    exact hb.trans (le_add_of_nonneg_right (h₀ _))
  · have hh : A ≤ cubicPairRadius p q ∧
        (cubicGridRadius p ≤ S ∨ cubicGridRadius q ≤ S ∨ cubicGridRadius (-p - q) ≤ S) :=
      ⟨le_of_lt (lt_of_not_ge hA), hχS p q h⟩
    rw [ite_eq_left hh]
    exact hb.trans (le_add_of_nonneg_left (h₀ _))

/-- The window removes arbitrarily little of the normalized sum,
uniformly at rates above a fixed positive lower endpoint. -/
public theorem cubic_periodic_window_error (hG : GaussianReference.Stmt) (ha : GaussianReference.alias.Stmt)
    {umin ε : ℝ} (hu : 0 < umin) (hε : 0 < ε) :
    ∃ e₀ > (0 : ℝ), ∃ N₀ : ℕ, ∀ e ∈ Set.Ioc 0 e₀,
      ∀ (b : ℕ) [NeZero b], 3 ≤ b → Odd b → ∀ N ≥ N₀, ∀ [NeZero N], Even N →
      ∀ m : ℕ, ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ t ∈ Set.Ioc (0 : ℝ) 1, 1 ≤ t * (N : ℝ) ^ 2 →
      ∀ u ≥ umin,
      let F := cubicReferenceIntegrand b m N ν t u
      (∑ p, ∑ q, (1 - cubicAngularWindow (b ^ m) (tau b m) ν t e
        (cubicCenteredMomentum p, cubicCenteredMomentum q)) * F p q) / (N : ℝ) ^ 8 ≤ ε := by
  obtain ⟨B, hB, hTail⟩ := cubic_reference_tail_bounds hG
  let κ := Real.sqrt (ε * umin ^ 2 / (2 * B))
  have hκ : 0 < κ := Real.sqrt_pos.mpr (by positivity)
  have hBall : B * κ ^ 2 / umin ^ 2 ≤ ε / 2 := by
    dsimp only [κ]
    rw [Real.sq_sqrt (by positivity)]
    field_simp [hu.ne', hB.ne']
    norm_num
  let ρ := min (κ / 16) (Real.sqrt (ε * ((κ / 2) ^ 4 * umin ^ 2) / (2 * 4 * B)))
  have hρ : 0 < ρ := lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity))
  have hsep : 4 * ρ < κ / 2 := by linarith only [show ρ ≤ κ / 16 from min_le_left .., hκ]
  have hThin : B * (2 * ρ) ^ 2 / ((κ / 2) ^ 4 * umin ^ 2) ≤ ε / 2 := by
    have hh := pow_le_pow_left₀ hρ.le
      (show ρ ≤ Real.sqrt (ε * ((κ / 2) ^ 4 * umin ^ 2) / (2 * 4 * B)) from min_le_right ..) 2
    rw [Real.sq_sqrt (by positivity)] at hh
    apply (div_le_iff₀ (show 0 < (κ / 2) ^ 4 * umin ^ 2 by positivity)).mpr
    have hh' := mul_le_mul_of_nonneg_left hh (show 0 ≤ 4 * B by positivity)
    convert hh' using 1
    · ring
    · field_simp [hB.ne']
  let ρ' := ρ / Real.pi
  have hρ' : 0 < ρ' := div_pos hρ Real.pi_pos
  let e₀ := ρ' ^ 2 / 144
  have he₀ : 0 < e₀ := by dsimp [e₀]; positivity
  obtain ⟨N₀, hN₀⟩ := cubic_grid_cutoff_indices (R := 1) zero_lt_one hκ hρ hsep
  refine ⟨e₀, he₀, N₀, ?_⟩
  intro e he b _ hb ho N hN _ hEven m ν hν t ht hm u hu' F
  have hu₀ := hu.trans_le hu'
  obtain ⟨_, A, S, _, hSep, _, _, hA₁, hA₂, hSm, hS₂⟩ := hN₀ N hN
  have hSc : ρ' * (N : ℝ) ≤ S := by
    refine le_trans ?_ hSm
    dsimp [ρ']
    ring_nf
    rfl
  obtain ⟨hF, _, hBnd, _, hTnd⟩ := hTail b hb ho N hEven m ν hν t ht hm u hu₀
  obtain ⟨_, _, _, _, hRef⟩ := hG
  have hrow := ((hRef b hb ho).1 N hEven m ν hν t ht).2.2.2.2.2.2.2.2.1
  let χ (d : ℝ) (p q : TorusSite N) := cubicAngularWindow (b ^ m) (tau b m) ν t d
    (cubicCenteredMomentum p, cubicCenteredMomentum q)
  have hA (p q : TorusSite N) (h : χ e₀ p q ≠ 1) :
      cubicGridRadius p ≤ S ∨ cubicGridRadius q ≤ S ∨ cubicGridRadius (-p - q) ≤ S := by
    obtain ⟨h₁, h₂, h₃, _⟩ := cubic_angular_samples hb ho hEven m hν ht ha hrow u p q
    exact angular_window_discrete_cover hρ' rfl hSc (tau b m) ν t p q
      (fun k => (cubicReferenceSymbol (b := b) m ν t k)⁻¹)
      (cubic_reference_precision_lower hb ho m hν ht hm) h₁ h₂ h₃ h
  have hχ (p q : TorusSite N) : χ e₀ p q ≤ χ e p q :=
    cubic_angular_window_antitone ho.pow (tau_mem_Icc hb m) hν ⟨ht.1.le, ht.2⟩ he.1 he.2 _
  have hdom := small_leg_dominated (A := A) F (χ e₀) hF (fun p q => cubic_angular_window_range ..) hA
  have hP : 0 ≤ (N : ℝ) ^ 8 := by positivity
  refine (div_le_div_of_nonneg_right (sum_le_sum fun p _ => sum_le_sum fun q _ =>
    mul_le_mul_of_nonneg_right (sub_le_sub_left (hχ p q) _) (hF p q)) hP).trans (hdom.trans ?_)
  have hUn : umin ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hu.le hu' 2
  have hB' := ((hBnd A).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hA₂ 2) hB.le) (sq_nonneg _))).trans
      ((div_le_div_of_nonneg_left (by positivity) (by positivity) hUn).trans hBall)
  have hT := ((hTnd S A hSep).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hS₂ 2) hB.le) (by positivity))).trans
    ((div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul (pow_le_pow_left₀ (by positivity) hA₁ 4) hUn (by positivity) (by positivity))).trans hThin)
  exact (add_le_add hB' hT).trans_eq (add_halves ε)

end Phi44.Proofs
