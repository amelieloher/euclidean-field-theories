module

public import SigmaModel.Proofs.Lift.FlatScore.JetBounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Smooth scalar jet operations for the flat score

The square roots and reciprocals in L3892–L3900 are used on fixed compact
intervals away from zero.
-/

public section

open Set

namespace SigmaModel.LiftFlatScore

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem compact_scalar_jets (r : ℕ) {g : ℝ → ℝ}
    (hg : ∀ x ∈ Icc (1 / 2 : ℝ) 4, ContDiffAt ℝ r g x) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {f : E → ℝ} {p : E} {A : ℝ}, JetAt r f p A → f p ∈ Icc (1 / 2 : ℝ) 4 →
      JetAt r (fun q => g (f q)) p (r.factorial * C * (max 1 A) ^ r) := by
  obtain ⟨C, hC, h⟩ := JetAt.compact isCompact_Icc hg
  exact ⟨C, hC, fun hf hh => hf.comp (h _ hh)⟩

theorem sqrt_jet_bound (r : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {f : E → ℝ} {p : E} {A : ℝ}, JetAt r f p A → f p ∈ Icc (1 / 2 : ℝ) 4 →
      JetAt r (fun q => Real.sqrt (f q)) p (r.factorial * C * (max 1 A) ^ r) :=
  compact_scalar_jets r fun x hx =>
    contDiffAt_id.sqrt (ne_of_gt (lt_of_lt_of_le (by norm_num) hx.1))

theorem inv_jet_bound (r : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {f : E → ℝ} {p : E} {A : ℝ}, JetAt r f p A → f p ∈ Icc (1 / 2 : ℝ) 4 →
      JetAt r (fun q => (f q)⁻¹) p (r.factorial * C * (max 1 A) ^ r) :=
  compact_scalar_jets r fun x hx =>
    contDiffAt_id.inv (ne_of_gt (lt_of_lt_of_le (by norm_num) hx.1))

/-- The log-area factor retains its small coefficient after differentiation. -/
theorem log_one_sub_jets (A : ℝ) (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {f : E → ℝ} {p : E} {c : ℝ}, JetAt 5 f p A →
      0 ≤ c → c ≤ 1 → 0 ≤ c * f p → c * f p ≤ 1 / 2 →
      JetAt 5 (fun q => Real.log (1 - c * f q)) p (C * c) := by
  obtain ⟨B, hB, hi⟩ := inv_jet_bound 4
  let K := (4 : ℕ).factorial * B * (1 + A) ^ 4
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let C := 2 * A + 2 ^ (4 : ℕ) * K * A
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro E _ _ f p c hf hc hc₁ hf₀ hf₁
  let g := fun q => 1 - c * f q
  have hg : JetAt 5 g p (1 + A) := by
    have hcf := (hf.smul c).mono (mul_le_of_le_one_left hf.nonneg (by rwa [Real.norm_of_nonneg hc]))
    simpa [g, smul_eq_mul] using (JetAt.const 5 (1 : ℝ) p).sub hcf
  have hgp : 0 < g p := by dsimp [g]; linarith
  have hlog := hg.smooth.log hgp.ne'
  refine ⟨hlog, fun j hj => ?_⟩
  cases j with
  | zero =>
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_nonpos (Real.log_nonpos
      hgp.le (by dsimp [g]; linarith))]
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hgp)
    rw [Real.log_inv] at h
    have hgp' : 1 / 2 ≤ g p := by dsimp [g]; linarith
    have hnorm := hf.norm_le 0 (by decide)
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hnorm
    calc
      _ ≤ (g p)⁻¹ - 1 := h
      _ = (c * f p) / g p := by
        have hne : 1 - c * f p ≠ 0 := hgp.ne'
        dsimp [g]
        field_simp [hne]
        ring
      _ ≤ 2 * (c * f p) := by
        apply (div_le_iff₀ hgp).2
        nlinarith [mul_nonneg hf₀ (sub_nonneg.mpr hgp')]
      _ ≤ C * c := by
        have hfA := (le_abs_self (f p)).trans hnorm
        have hh : 2 * f p ≤ C := by dsimp [C]; linarith [show 0 ≤ 2 ^ (4 : ℕ) * K * A by positivity]
        simpa only [mul_assoc, mul_comm c (f p)] using mul_le_mul_of_nonneg_right hh hc
  | succ j =>
    have hj₄ : j ≤ 4 := by omega
    have hdiff : JetAt 4 (fderiv ℝ f) p A := by
      refine ⟨ContDiffAt.fderiv_right_succ hf.smooth, fun k hk => ?_⟩
      rw [norm_iteratedFDeriv_fderiv]
      exact hf.norm_le (k + 1) (by omega)
    have hi' := hi (show JetAt 4 g p (1 + A) from
      ⟨hg.smooth.of_le (by norm_num), fun j hj => hg.norm_le j (by omega)⟩)
      (show g p ∈ Icc (1 / 2 : ℝ) 4 by dsimp [g]; constructor <;> linarith)
    rw [max_eq_right (by linarith : 1 ≤ 1 + A)] at hi'
    have hform : fderiv ℝ (Real.log ∘ g) =ᶠ[nhds p]
        fun q => (g q)⁻¹ • ((-c) • fderiv ℝ f q) := by
      filter_upwards [hf.smooth.eventually (by norm_num),
        hg.smooth.continuousAt.eventually_ne hgp.ne'] with q hq hq'
      have hd := (hq.differentiableAt (by norm_num)).hasFDerivAt.const_smul c
      have hdg : HasFDerivAt g ((-c) • fderiv ℝ f q) q := by
        simpa [g, smul_eq_mul] using hd.const_sub (1 : ℝ)
      exact (hdg.log hq').fderiv
    change ‖iteratedFDeriv ℝ (j + 1) (Real.log ∘ g) p‖ ≤ _
    rw [← norm_iteratedFDeriv_fderiv, (hform.iteratedFDeriv ℝ j).eq_of_nhds]
    have hjet := hi'.smul_fun (hdiff.smul (-c))
    refine (hjet.norm_le j hj₄).trans ?_
    rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg hc]
    have h : 2 ^ (4 : ℕ) * K * A ≤ C := by dsimp [C]; linarith
    calc
      _ = (2 ^ (4 : ℕ) * K * A) * c := by dsimp [K]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h hc

end SigmaModel.LiftFlatScore
