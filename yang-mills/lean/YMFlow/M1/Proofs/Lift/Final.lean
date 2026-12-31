module

public import YMFlow.M1.Proofs.Lift.Point
public import YMFlow.M1.Proofs.Lift.Sup
public import YMFlow.M1.Proofs.Lift.Ind
import YMFlow.Lib.Graphs.Graphs03

/-!
# Lift (ii): the constants of the two sup bounds (helper of Lift)
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Lift

open YMFlow MeasureTheory

/-- The constant of (ii). -/
def C2 (r : ℕ) (C : ℝ) : ℝ := 16 * M0 r C / (2 * Real.pi) ^ 4

theorem C2_nonneg (r : ℕ) {C : ℝ} (hC : 0 ≤ C) : 0 ≤ C2 r C := by
  unfold C2; have := M0_nonneg r hC; positivity

theorem body_ii {p : BlockParams} (hb : 1 ≤ p.b) (hr : 3 ≤ p.r) {C : ℝ} (hC : 0 ≤ C)
    (hT : ∀ (m : ℕ) (k : Dir → ℝ), hsq k ≠ 0 → ∃ G : Matrix Dir Dir ℂ,
      (Kseq p m).transInv k = piK k * G * piK k ∧
      mnorm (G - ((hsq k : ℂ)⁻¹) • (1 : Matrix Dir Dir ℂ)) ≤ C)
    (hK : ∀ (m : ℕ) (k : Dir → ℝ), k ≠ 0 → mnorm ((Kseq p m).symbolK k - symbolK0 k) ≤ C * kEuc k ^ 4)
    (hA : ∀ j, Symbols.Alias p.b p.r j) (m j : ℕ) (B : Link ℤ →₀ ℝ) (A : Field ℤ ℝ)
    (hLint : ∀ i : Dir, IntegrableOn (fun k => _root_.YMFlow.Lift.longlift p m j (⇑B) k i) kbox)
    (hA5 : ∀ e : Link ℤ, A e = ((2 * Real.pi) ^ 4)⁻¹ *
      (∫ k in kbox, ewave k e.1 * _root_.YMFlow.Lift.longlift p m j (⇑B) k e.2).re) :
    (∀ e : Link ℤ, |A e| ≤ C2 p.r C * ((p.b : ℝ)⁻¹) ^ j * ∑ f ∈ B.support, |B f|) ∧
    ∀ (x : Pt ℤ) (i i' : Dir),
      |A (x + unit i', i) - A (x, i)| ≤ C2 p.r C * ((p.b : ℝ)⁻¹) ^ (2 * j) * ∑ f ∈ B.support, |B f| := by
  have hpi := Real.pi_pos
  have hℓ1 : (1 : ℝ) ≤ (p.b : ℝ) ^ j := one_le_pow₀ (by exact_mod_cast hb)
  have hℓ0 : (0 : ℝ) < (p.b : ℝ) ^ j := by linarith
  set ℓ : ℝ := (p.b : ℝ) ^ j with hℓ
  set S : ℝ := ∑ f ∈ B.support, |B f| with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hM0 := M0_nonneg p.r hC
  have hN : 0 ≤ M0 p.r C * ℓ ^ 3 * S := by positivity
  have hL : ∀ᵐ k ∂(volume.restrict kbox), ∀ i,
      ‖_root_.YMFlow.Lift.longlift p m j (⇑B) k i‖ ≤ (M0 p.r C * ℓ ^ 3 * S) * ∏ α, wt ℓ 3 (k α) := by
    refine (ae_restrict_iff' measurableSet_Icc).2 ?_
    filter_upwards [Lib.Graphs.ae_hvec_ne ℓ hℓ0.ne'] with k hk hkb i
    have := longlift_bound hb hr hC hT hK hA m j B k hkb hk i
    simpa only [mul_assoc] using this
  have hinv : ((p.b : ℝ)⁻¹) ^ j = ℓ⁻¹ := inv_pow _ _
  have hinv2 : ((p.b : ℝ)⁻¹) ^ (2 * j) = ℓ⁻¹ ^ 2 := by rw [pow_mul', hinv]
  refine ⟨fun e => ?_, fun x i i' => ?_⟩
  · refine (sup_bound hℓ1 hN _ A hA5 hL e).trans (le_of_eq ?_)
    rw [hinv]; unfold C2
    field_simp
    ring
  · refine (diff_bound hℓ1 hN _ A hA5 hLint hL x i i').trans (le_of_eq ?_)
    rw [hinv2]; unfold C2
    field_simp
    ring

end YMFlow.M1.Lift

end
