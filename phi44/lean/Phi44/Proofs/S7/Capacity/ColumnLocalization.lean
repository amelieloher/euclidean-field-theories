module

public import Phi44.Proofs.S7.Capacity.AssembledTrial
public import Phi44.Proofs.S7.Capacity.RenewalEntries
import Phi44.Proofs.S7.Capacity.Compensated
import Phi44.Proofs.S7.Capacity.Matrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted comparison of the column with a trial field

Paper lines 1165–1179. Apply the weighted equation to the trial
built from the capacity minimizers. The coefficient is independent
of the envelope size at the threshold for the block side.
-/

open Filter Matrix Finset

namespace Phi44.Proofs

/-- At the assembly thresholds, the local trial controls the column
energy and weighted square cost for every allowed multiplier. -/
public theorem capacity_column_localization_of (hT : GaussianReference.planeWave.Stmt)
    (hΔ : BoundsAtEveryField.deltaw.Stmt) {r a γ M c B K : ℝ}
    (hr : 0 < r) (ha : 0 < a) (hγ : 0 < γ) (hM : 0 < M) (hc : 0 < c) (hB : 0 < B) (hK : 0 < K) :
    ∃ C > (0 : ℝ), ∀ A ≥ (0 : ℝ), ∀ᶠ (b : ℕ) in atTop,
    ∀ (N : ℕ) [NeZero b] [NeZero N] (_hb : Odd b), 2 * a / (b : ℝ) ≤ r / 16 →
    ∀ (δ Λ ϱ : ℝ) (S D : Matrix (TorusSite (b * N)) (TorusSite (b * N)) ℝ) (w : TorusField (b * N)),
    D.IsSymm → IsWeight w → CurvatureBounds γ δ Λ ϱ D w → CapacityAttained b ϱ δ D w →
    let Θ := S + (blockAvg b N)ᵀ * blockAvg b N
    let P := D - δ • weightedLaplacian ϱ w
    let W := capacityWeight b ϱ δ D w
    Θ.PosDef → (Θ + D).PosDef →
    (∀ x y, |P x y| ≤ A * env r w ![x, y]) →
    (∀ y, 0 ≤ W y) →
    (∀ y, ((b : ℝ) ^ 4)⁻¹ * ∑ x ∈ univ.filter (inBlock b y), w x ≤ M * W y) →
    ∀ y : TorusSite N,
    let f (x : TorusSite (b * N)) := capacityExtensionMatrix S x y
    let v (x : TorusSite (b * N)) := columnMatrix b S D x y
    (∀ (z : TorusSite N) (s : Site), capacityOffsetSize s ≤ 8 * b →
      let H (d : Site) := (b : ℝ) * f (capacityOffsetSite b z d)
      |H s| ≤ K * Real.exp (-a * torusDist z y) ∧
      ∀ d, capacityOffsetSize d ≤ b →
        |H (s + d) - H s| ≤ K * (capacityOffsetSize d / b) * Real.exp (-a * torusDist z y)) →
    ∀ (η : ℝ), 0 ≤ η → η ≤ 1 → 2 * η ≤ a / 2 →
    ∀ ψ : TorusField (b * N), (∀ x x', |ψ x - ψ x'| ≤ (η / (b : ℝ)) * torusDist x x') →
    (∀ z, c * coerciveEnergy b z + (1 / 2) * (z ⬝ᵥ (P *ᵥ z)) ≤ capacityConjugated ψ (Θ + D) z z) →
    (∀ u v, |capacityConjugated ψ Θ u v| ≤ B * (Real.sqrt (coerciveEnergy b u) * Real.sqrt (coerciveEnergy b v))) →
    (∀ u v, |capacityConjugated ψ D u v| ≤
      Real.sqrt (u ⬝ᵥ (P *ᵥ u)) * Real.sqrt (v ⬝ᵥ (P *ᵥ v)) +
        B * (Real.sqrt (capacityR (r / 2) w u) * Real.sqrt (capacityR (r / 2) w v))) →
    let ρ (u : TorusField (b * N)) := fun x => Real.exp (ψ x) * u x
    (ρ v ⬝ᵥ (P *ᵥ ρ v)) + coerciveEnergy b (ρ (v - f)) + capacityR (r / 2) w (ρ v) ≤
      C * Real.exp (ψ (scaleSite b y)) ^ 2 * env (a / 2) W ![y] := by
  obtain ⟨L, hL, hassemble⟩ := capacity_assembled_trial_of hT hΔ hr ha hγ hM
  obtain ⟨E, hE, hmult⟩ := capacity_weighted_extension_of hT hK
  obtain ⟨R, hR, hcost⟩ := capacity_compensated_R_cost_of hΔ (half_pos hr) γ hγ
  obtain ⟨D₀, hD₀, htrial⟩ := capacity_weighted_trial hc hB hR
  refine ⟨D₀ * L * E ^ 2, by positivity, ?_⟩
  intro A hA
  filter_upwards [hassemble A hA] with b hAssem
  intro N _ _ hb hbr δ Λ ϱ S D w hD hw hCurv hAtt Θ P W hΘ hΘD hPe hW hmean y f v hExt η hη hη₁ hηa ψ hψ hCo hΘb hDb ρ
  have hw₀ : ∀ x, 0 ≤ w x := fun x => (hw x).1
  have hP : FormLE 0 P := by
    intro u
    rw [zero_mulVec, dotProduct_zero]
    exact (mul_nonneg hγ.le (sum_nonneg fun x _ => mul_nonneg (hw₀ x) (sq_nonneg _))).trans
      (capacity_compensated_form_lower hCurv u)
  have hcR (u : TorusField (b * N)) :
      capacityR (r / 2) w u ≤ R * (coerciveEnergy b u + (u ⬝ᵥ (P *ᵥ u))) := by
    have hh := hcost (b * N) b δ Λ ϱ w u 0 D hw hCurv
    have he : capacityP (r / 2) w (0 : TorusField (b * N)) = 0 := by
      simp [capacityP]
    rw [he, add_zero, capacityTrialEnergy, sub_zero, add_comm] at hh
    exact hh
  have heq : (Θ + D) *ᵥ v = Θ *ᵥ f := capacity_column_equation S D hΘ hΘD y
  obtain ⟨_, F, hFsum, hFsupp, hFval, hFlip⟩ := hmult b N hb a η ha hη hη₁ hηa y f ψ hψ hExt
  let T := E * Real.exp (ψ (scaleSite b y))
  obtain ⟨q, hq⟩ := hAssem N hb hbr δ Λ ϱ D w hD hw hCurv hAtt hPe hW hmean y T F hFsupp hFval hFlip
  let u (x : TorusSite (b * N)) := Real.exp (-ψ x) * q x
  have hu : ρ u = q := by
    funext x
    dsimp only [ρ, u]
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have huf : ρ (u - f) = q - (fun x => ∑ z, F z x * blockCutoff b z x) := by
    funext x
    change ρ (u - f) x = q x - ∑ z, F z x * blockCutoff b z x
    rw [hFsum]
    change Real.exp (ψ x) * (u x - f x) = q x - Real.exp (ψ x) * f x
    rw [mul_sub]
    change ρ u x - _ = _
    rw [hu]
  have hh := htrial (b * N) b (r / 2) Θ D P w ψ f v u hw₀ hP heq hCo hΘb hDb hcR
  change _ ≤ D₀ * ((ρ u ⬝ᵥ (P *ᵥ ρ u)) + coerciveEnergy b (ρ (u - f)) + capacityR (r / 2) w (ρ u)) at hh
  rw [huf, hu] at hh
  exact hh.trans ((mul_le_mul_of_nonneg_left hq hD₀.le).trans_eq (by dsimp only [T]; ring))

end Phi44.Proofs
