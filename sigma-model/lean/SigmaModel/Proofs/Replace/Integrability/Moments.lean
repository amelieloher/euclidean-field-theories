module

public import SigmaModel.Proofs.Replace.Integrability.PlaneLift
public import Mathlib.Analysis.MeanInequalities

/-! Counting norm induction and finite-sum restriction, P2:L1353–1364. -/

public section

namespace SigmaModel.Replace.Integrability

noncomputable section

private theorem moment_induction (B : ℝ) (hB : 0 < B) (k : ℕ) (hk : 1 ≤ k) :
    ∃ A : ℝ, 0 < A ∧
    ∀ (M : ℕ → ℝ) (D L T : ℝ), (∀ j, 0 ≤ M j) →
      0 ≤ D → 0 ≤ L → 0 ≤ T → M 1 ≤ L*T → D ≤ T →
      (∀ j : ℕ, 1 ≤ j → M (j+1) ≤ (B*(j+1))^2 * M j * D) →
      M k ≤ A*L*T^k := by
  induction k, hk using Nat.le_induction with
  | base =>
    refine ⟨1, one_pos, ?_⟩
    intro M D L T _ _ _ _ hM _ _
    simpa using hM
  | succ j hj ih =>
    obtain ⟨A, hA, h⟩ := ih
    refine ⟨(B*(j+1))^2*A, by positivity, ?_⟩
    intro M D L T hM hD hL hT h₁ hDT hrec
    calc
      M (j+1) ≤ (B*(j+1))^2 * M j * D := hrec j hj
      _ ≤ (B*(j+1))^2 * (A*L*T^j) * T := by
        gcongr
        exact h M D L T hM hD hL hT h₁ hDT hrec
      _ = (B*(j+1))^2*A*L*T^(j+1) := by rw [pow_succ]; ring

private theorem square_sobolev {a b d s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : 0 ≤ d)
    (h : a^(1/2:ℝ) ≤ s*b^(1/2:ℝ)*d^(1/2:ℝ)) :
    a ≤ s^2*b*d := by
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at h
  have h' : Real.sqrt a ^ 2 ≤ (s * Real.sqrt b * Real.sqrt d)^2 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  rw [Real.sq_sqrt ha, mul_pow, mul_pow, Real.sq_sqrt hb, Real.sq_sqrt hd] at h'
  exact h'

/-- Scaled counting Sobolev moments of a field supported in a small torus square. -/
theorem torus_moment (hsob : CompactDiscreteSobolev.Stmt) (k : ℕ) (hk : 1 ≤ k) :
    ∃ A : ℝ, 0 < A ∧
    ∀ {R : ℕ} [NeZero R] (x : Site R R) (φ : Site R R → Amb 3)
      (r : ℕ), 2 * (r+1) < R →
      (∀ y, φ y ≠ 0 →
        (y.1-x.1).valMinAbs.natAbs ≤ r ∧ (y.2-x.2).valMinAbs.natAbs ≤ r) →
      ∀ L T : ℝ, 0 ≤ L → 0 ≤ T →
      (∑ y, ‖φ y‖^2) ≤ L*T →
      (∑ e : Bond R, ‖φ e.tip - φ e.1‖^2) ≤ T →
      (∑ y, ‖φ y‖^(2*k)) ≤ A*L*T^k := by
  obtain ⟨B,hB,hSob⟩ := hsob
  obtain ⟨A,hA,hind⟩ := moment_induction B hB k hk
  refine ⟨A,hA,?_⟩
  intro R inst x φ r hR hSupp L T hL hT h₁ hD
  obtain ⟨ψ,hψ,hm,hd⟩ := exists_plane_extension x φ r hR hSupp
  let M : ℕ → ℝ := fun j => ∑ y, ‖φ y‖^(2*j)
  let D : ℝ := ∑ e : Bond R, ‖φ e.tip - φ e.1‖^2
  apply hind M D L T (fun j => Finset.sum_nonneg fun _ _ => by positivity)
    (Finset.sum_nonneg fun _ _ => by positivity) hL hT h₁ hD
  intro j hj
  have h := hSob (j+1) (by omega) ψ hψ
  rw [hm _ (by omega), hm _ (by omega), hd] at h
  have he : 2*(j+1)-2 = 2*j := by omega
  rw [he] at h
  push_cast at h
  exact square_sobolev (by dsimp [M]; positivity) (by dsimp [M]; positivity)
    (by dsimp [D]; positivity) h


/-- Restriction of a counting moment to a finite set by Hölder. -/
theorem sum_le_card_moment {I : Type*} (s : Finset I) (f : I → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (k : ℕ) (hk : 1 ≤ k)
    (N H : ℝ) (hN : (s.card : ℝ) ≤ N) (hH : ∑ i ∈ s, f i ^ k ≤ H) :
    ∑ i ∈ s, f i ≤ N ^ (1-1/(k:ℝ)) * H ^ (1/(k:ℝ)) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (k:ℝ) ≠ 0 := by positivity
  have hN0 : 0 ≤ N := (Nat.cast_nonneg _).trans hN
  have hH0 : 0 ≤ H := (Finset.sum_nonneg fun i hi => pow_nonneg (hf i hi) _).trans hH
  have hsum : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg hf
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg s hk' hf
  simp only [Real.rpow_natCast] at h
  have hb : (∑ i ∈ s, f i)^k ≤ N^((k:ℝ)-1) * H :=
    h.trans (mul_le_mul
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hN (by linarith))
      hH (Finset.sum_nonneg fun i hi => pow_nonneg (hf i hi) _) (by positivity))
  have hr := Real.rpow_le_rpow (pow_nonneg hsum k) hb (by positivity : 0 ≤ 1/(k:ℝ))
  rw [← Real.rpow_natCast, ← Real.rpow_mul hsum,
    show (k:ℝ)*(1/(k:ℝ)) = 1 by field_simp, Real.rpow_one,
    Real.mul_rpow (by positivity : 0 ≤ N^((k:ℝ)-1)) hH0,
    ← Real.rpow_mul hN0,
    show ((k:ℝ)-1)*(1/(k:ℝ)) = 1-1/(k:ℝ) by ring_nf; field_simp] at hr
  exact hr
