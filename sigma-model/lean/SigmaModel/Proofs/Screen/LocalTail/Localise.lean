module

public import SigmaModel.Proofs.Screen.LocalTail.LabelEnergy
public import SigmaModel.Proofs.Screen.LocalTail.Layers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The localization step for ScreenLocalTail
The quadratic error estimate and cutoff comparison of L5786–L5795.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.ScreenLocalTail

open FormCalc Bg

variable {ι : Type} [Fintype ι] {n p : ℕ}

private theorem inner_sq_multiplier {ν : Measure (Config ι n)} {V V₁ V₂ : FormSp ℝ ν p}
    (Φ : (Fin p → ι) → ℝ) (h₁ : IsLabelMul Φ V V₁) (h₂ : IsLabelMul (fun l => Φ l ^ 2) V V₂) :
    ⟪V₂, V⟫_ℝ = ‖V₁‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  change ⟪V₂.val, V.val⟫_ℝ = ⟪V₁.val, V₁.val⟫_ℝ
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h₁, h₂] with q hq₁ hq₂
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, star_trivial]
  apply Finset.sum_congr rfl
  intro I _
  change V.val q I * V₂.val q I = V₁.val q I * V₁.val q I
  rw [show V₂.val q I = Φ (labels I) ^ 2 * V.val q I from hq₂ I,
    show V₁.val q I = Φ (labels I) * V.val q I from hq₁ I]
  ring

theorem localised_norm_le (hLoc : LocalisationPair.Stmt)
    (hn : 2 ≤ n) (β : ℝ) (c : ι → ι → ℝ) (g : ι → Amb n) (K : (ι → Amb n) → ℝ)
    (P : Set ι) (hc : ∀ x y, c x y = c y x) (hK : ContDiff ℝ (↑(⊤ : ℕ∞)) K)
    (hP : ∀ u v, Set.EqOn u v P → K u = K v)
    (w : ι → ℝ) (hw : ∀ x, w x ≠ 0)
    (Φ : (Fin (p + 1) → ι) → ℝ) (hΦ : ∀ (σ : Equiv.Perm (Fin (p + 1))) l, Φ (l ∘ σ) = Φ l)
    (hconst : ∀ x ∈ P, ∀ y ∈ P, ∀ l, cutoffDiff Φ x y l = 0) :
    let ν := expLaw fun u => pairPotential β c g u + K u
    ∀ (V : FormSp ℝ ν (p + 1)) (f : FormSp ℝ ν p) (T : FormSp ℝ ν (p + 1 + 1)),
      GraphAdjoint (extGraph ℝ ν w p) V f → WithLp.toLp 2 (V, T) ∈ extGraph ℝ ν w (p + 1) →
      (∀ V' f' T', IsLabelMul (fun l => Φ l ^ 2) V V' →
        GraphAdjoint (extGraph ℝ ν w p) V' f' → WithLp.toLp 2 (V', T') ∈ extGraph ℝ ν w (p + 1) →
        ⟪V', V⟫_ℝ + (⟪f', f⟫_ℝ + ⟪T', T⟫_ℝ) = 0) →
      ∃ V₁ : FormSp ℝ ν (p + 1), IsLabelMul Φ V V₁ ∧ ‖V₁‖ ^ 2 ≤ cutoffError β c w Φ V := by
  intro ν V f T hf hT hzero
  obtain ⟨V₁, h₁⟩ := exists_labelMul Φ hΦ V
  obtain ⟨V₂, h₂⟩ := exists_labelMul (fun l => Φ l ^ 2) (fun σ l => by rw [hΦ σ l]) V
  obtain ⟨f₁, f₂, T₁, T₂, -, -, hf₂, hT₂, hid⟩ :=
    hLoc ℝ ι n p hn β c g K P hc hK hP w hw Φ hΦ hconst V V₁ V₂ f T hf hT h₁ h₂
  have hz := hzero V₂ f₂ T₂ h₂ hf₂ hT₂
  rw [inner_sq_multiplier Φ h₁ h₂] at hz
  change ⟪f₂, f⟫_ℝ + ⟪T₂, T⟫_ℝ = _ at hid
  refine ⟨V₁, h₁, ?_⟩
  linarith [sq_nonneg ‖f₁‖, sq_nonneg ‖T₁‖]

/-- Cutoffs for the first and second member of the minimum pair. -/
@[expose] noncomputable def cutoffOne (φ : ι → ℝ) (l : Fin 1 → ι) : ℝ := φ (l 0)

@[expose] noncomputable def cutoffTwo (φ : ι → ℝ) (l : Fin 2 → ι) : ℝ := max (φ (l 0)) (φ (l 1))

omit [Fintype ι] in
theorem cutoffOne_symm (φ : ι → ℝ) (σ : Equiv.Perm (Fin 1)) (l : Fin 1 → ι) :
    cutoffOne φ (l ∘ σ) = cutoffOne φ l := by
  simp [cutoffOne, Subsingleton.elim (σ 0) 0]

omit [Fintype ι] in
theorem cutoffTwo_symm (φ : ι → ℝ) (σ : Equiv.Perm (Fin 2)) (l : Fin 2 → ι) :
    cutoffTwo φ (l ∘ σ) = cutoffTwo φ l := by
  have hne := σ.injective.ne (by decide : (0 : Fin 2) ≠ 1)
  have hcases : ∀ k : Fin 2, k = 0 ∨ k = 1 :=
    Fin.forall_fin_two.mpr ⟨Or.inl rfl, Or.inr rfl⟩
  rcases hcases (σ 0) with h0 | h0 <;> rcases hcases (σ 1) with h1 | h1 <;>
    simp_all [cutoffTwo, max_comm]

omit [Fintype ι] in
theorem cutoffOne_diff (φ : ι → ℝ) (x y : ι) (l : Fin 0 → ι) :
    cutoffDiff (cutoffOne φ) x y l = φ x - φ y := by
  simp [cutoffDiff, cutoffOne]

omit [Fintype ι] in
theorem cutoffTwo_diff (φ : ι → ℝ) (x y : ι) (l : Fin 1 → ι) :
    cutoffDiff (cutoffTwo φ) x y l = max (φ x) (φ (l 0)) - max (φ y) (φ (l 0)) := by
  simp only [cutoffDiff, cutoffTwo, show (1 : Fin 2) = (0 : Fin 1).succ from rfl,
    Fin.cons_succ, Fin.cons_zero]

omit [Fintype ι] in
theorem cutoffTwo_diff_le (φ : ι → ℝ) (x y : ι) (l : Fin 1 → ι) :
    |cutoffDiff (cutoffTwo φ) x y l| ≤ |φ x - φ y| := by
  rw [cutoffTwo_diff, abs_sub_le_iff]
  constructor
  · exact (max_sub_max_le_max _ _ _ _).trans
      (max_le (le_abs_self _) (by simpa only [sub_self] using abs_nonneg (φ x - φ y)))
  · exact (max_sub_max_le_max _ _ _ _).trans
      (max_le (neg_sub (φ x) (φ y) ▸ neg_le_abs (φ x - φ y))
        (by simpa only [sub_self] using abs_nonneg (φ x - φ y)))

theorem cutoff_tail_bound {ν : Measure (Config ι n)} (ρ : ι → ℝ)
    (a h : ℝ) (hh : 1 ≤ h) (V V' : FormSp ℝ ν (p + 1))
    (Φ : (Fin (p + 1) → ι) → ℝ)
    (hΦ : ∀ x l, layerCutoff a h (ρ x) ≤ Φ (Fin.cons x l))
    (hm : IsLabelMul Φ V V') :
    (∑ x, if a + 5 * h ≤ ρ x then siteEnergy V x else 0) ≤ ‖V'‖ ^ 2 := by
  classical
  rw [← sum_siteEnergy V']
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hx : a + 5 * h ≤ ρ x
  · rw [ite_eq_left hx]
    have h (l) : (1 : ℝ) ≤ Φ (Fin.cons x l) ^ 2 := by
      have h := hΦ x l
      rw [layerCutoff_one hh hx] at h
      nlinarith
    simpa only [one_mul] using cutoff_siteEnergy_le V V' 1 Φ hm x h
  · rw [ite_eq_right hx]
    exact siteEnergy_nonneg V' x

end SigmaModel.ScreenLocalTail
