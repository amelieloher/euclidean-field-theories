module

public import SigmaModel.Proofs.Step.Long.GoodNoise
public import SigmaModel.Statements.Exp.AssemblyWeights

/-! Common input thresholds and the small-noise event for MovedLong (L1820, L1873–L1878). -/

public section

namespace SigmaModel.MovedLongAux

/-- Retain the original witnesses of a disk-step estimate when several estimates
are imposed at their common thresholds. -/
theorem retain {n : ℕ} {Cl : StepClass}
    {Q : ∀ {𝕜 : Type} [RCLike 𝕜] {G G' : Type} [AddCommGroup G] [AddCommGroup G'],
      ℕ → ℝ → ℕ → ℝ → ℝ → StepOn 𝕜 n G G' → Prop}
    (hn : 2 ≤ n) (h : ForDiskSteps n Cl Q) :
    ForDiskSteps n Cl fun m K r δ κ X =>
      ∃ m₀ ≤ m, ∃ K₀ : ℝ, 1 ≤ K₀ ∧ K₀ ≤ K ∧ Q m₀ K₀ r δ κ X := by
  apply Uniformly.mono hn h
  intro m K X₀ hK _ hQ 𝕜 _ G G' _ _ X r δ κ hX hreg
  exact ⟨m, le_rfl, K, hK, le_rfl, hQ 𝕜 G G' X r δ κ hX hreg⟩

theorem retain_mono {n : ℕ}
    {Q : ∀ {𝕜 : Type} [RCLike 𝕜] {G G' : Type} [AddCommGroup G] [AddCommGroup G'],
      ℕ → ℝ → ℕ → ℝ → ℝ → StepOn 𝕜 n G G' → Prop} :
    IsMonotoneForDiskSteps n fun m K r δ κ X =>
      ∃ m₀ ≤ m, ∃ K₀ : ℝ, 1 ≤ K₀ ∧ K₀ ≤ K ∧ Q m₀ K₀ r δ κ X := by
  intro 𝕜 _ G G' _ _ X m m' K K' r δ κ _ _ hm _ hK h
  obtain ⟨m₀, hm₀, K₀, hK₀, hK₁, h⟩ := h
  exact ⟨m₀, hm₀.trans hm, K₀, hK₀, hK₁.trans hK, h⟩

open OrbitDomination
open scoped Matrix

variable {𝕜 G G' : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G'] {n : ℕ}
  (X : StepOn 𝕜 n G G') (x : G) (Q : Finset G)

/-- A coordinate maximum bound at the common constant enforces the local margin
hypothesis at every angle window, on the plane and on a torus. -/
theorem margin_on_region (V : Config G' n) (K K₀ : ℝ)
    (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hM : (X.g.side : ℝ) ≤ X.M) (hK₀ : 1 ≤ K₀) (hK : K₀ ≤ K) (hp : 0 ≤ X.p)
    (hV : ∀ e ∈ X.T'.bondsIn (X.regionOf x Q), ‖X.T'.diff V e‖ < 4 * X.u')
    (h : ∀ (B : Finset G') (m : Finset (Mark G G')) (V : Config G' n)
      (η : Config (X.fixed B m) n) (Z : X.free B m × Fin n → ℝ) (o : G') (t : ℝ),
      let U := wide X.g X.T' X.M 1 {o}
      U ⊆ B → X.IsGood ⟨B, m, V, fun x => X.parent V x⟩ U →
      ¬ X.Near m 4 (X.g.blockPlace (X.T'.lift o)) → 0 ≤ t → t ≤ 1 →
      (∀ x : X.free B m, X.T.blockOf X.g X.T' x ∈ U →
        ‖tang (X.parent V x : Amb n) (WithLp.toLp 2 fun i => Z (x, i))‖ ≤ K₀⁻¹ * X.p) →
        let q := X.sample B m V η (t • Z)
        (∀ e : EdgeOf G, endWeight X.g X.T X.T' e o ≠ 0 → ‖X.T.diff q e‖ < X.u / 8) ∧
          ‖(V o : Amb n) - X.chosen (fun _ => none) q o‖ < X.W * X.u / 2 ∧
          ∀ x ∈ X.sites {o}, X.turnSq V q x < (X.Kc * X.u / 2) ^ 2) :
    ∀ Z : X.free (X.regionOf x Q) ∅ × Fin n → ℝ, ‖Z‖ ≤ X.p / (K * (n + 1 : ℕ)) →
      ∀ Y ∈ wide X.g X.T' X.M 10 (X.placeOf x Q),
        (∀ e : EdgeOf G, endWeight X.g X.T X.T' e Y ≠ 0 →
          ‖X.T.diff (movedSample X x Q V Z) e‖ < X.u / 8) ∧
        ∀ y ∈ X.sites {Y}, X.turnSq V (movedSample X x Q V Z) y <
          (X.Kc * X.u / 2) ^ 2 := by
  classical
  intro Z hZ Y hY
  let B := X.regionOf x Q
  have hwin := window_in_region X x Q hg hc hM hY
  have hgood : X.IsGood ⟨B, ∅, V, fun y => X.parent V y⟩
      (wide X.g X.T' X.M 1 {Y}) := by
    intro e he _
    apply hV
    simp only [Periods.bondsIn, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      and_true] at he ⊢
    exact ⟨hwin he.1, hwin he.2⟩
  have hK' : 0 < K := zero_lt_one.trans_le (hK₀.trans hK)
  have hK₀' : 0 < K₀ := zero_lt_one.trans_le hK₀
  have hn : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  have hZ' : ((n + 1 : ℕ) : ℝ) * ‖Z‖ ≤ K⁻¹ * X.p := by
    have hh := (le_div_iff₀ (mul_pos hK' hn)).mp hZ
    rw [← div_eq_inv_mul]
    apply (le_div_iff₀ hK').mpr
    nlinarith only [hh]
  have ht (y : X.free B ∅) (_ : X.T.blockOf X.g X.T' y ∈ wide X.g X.T' X.M 1 {Y}) :
      ‖tang (X.parent V y : Amb n) (WithLp.toLp 2 fun i => Z (y, i))‖ ≤ K₀⁻¹ * X.p := by
    refine (DensityTransferBound.tang_norm_le (X.parent V y) _).trans ?_
    refine (site_noise_norm Z y).trans (hZ'.trans ?_)
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hK₀' hK) hp
  have hh := h B ∅ V (fun y => X.parent V y) Z Y 1 hwin hgood
    (near_empty X _ _) zero_le_one le_rfl ht
  dsimp only at hh
  rw [one_smul] at hh
  constructor
  · exact hh.1
  · exact hh.2.2

end SigmaModel.MovedLongAux
