module

public import SigmaModel.Proofs.Exp.ResidualTerms.Count

/-!
# From raw support coefficients to the weighted site norm (L1621–L1628)

The exponential load price is absorbed in the coefficient price per visited block.
The remaining geometrically decaying weights sum over the connected raw block sets.
-/

@[expose] public section

namespace SigmaModel.ResidualWalks

open Classical

variable {G : Type} [AddCommGroup G] (T : Periods G)
  (H : SimpleGraph G) [H.LocallyFinite]

/-- The per-block coefficient price pays the load and connected-set count. -/
noncomputable def coefficientPrice (t c : ℝ) (Δ : ℕ) : ℝ :=
  Real.exp (t * c) * (4 * (Δ : ℝ) ^ 2)

/-- The envelope vanishes unless the raw visited set is connected and contains the root. -/
noncomputable def rootEnvelope (t c B : ℝ) (Δ : ℕ) (p : G × Finset G) : ℝ :=
  if p.1 ∈ p.2 ∧ (H.induce (p.2 : Set G)).Connected
  then B * (coefficientPrice t c Δ)⁻¹ ^ p.2.card else 0

omit [AddCommGroup G] [H.LocallyFinite] in
theorem rootEnvelope_nonneg (t c B : ℝ) (Δ : ℕ) (hB : 0 ≤ B) (p : G × Finset G) :
    0 ≤ rootEnvelope H t c B Δ p := by
  unfold rootEnvelope coefficientPrice
  split <;> positivity

theorem rootEnvelope_siteLe (M Δ : ℕ) (hΔ : 1 ≤ Δ) (hdeg : ∀ x, H.degree x ≤ Δ)
    (t c B D : ℝ) (ht : 0 ≤ t) (hB : 0 ≤ B)
    (supp : G × Finset G → Finset G)
    (hload : ∀ p, p.1 ∈ p.2 → (H.induce (p.2 : Set G)).Connected →
      (T.load M (supp p) : ℝ) ≤ c * p.2.card)
    (hnear : ∀ y, ∃ R : Finset G, (R.card : ℝ) ≤ D ∧
      ∀ p, p.1 ∈ p.2 → y ∈ supp p → ¬ Disjoint p.2 R) :
    SiteLe T M t supp (rootEnvelope H t c B Δ) (2 * B * D) := by
  intro y Y hY
  obtain ⟨R, hR, hnear⟩ := hnear y
  let Z := Y.filter (fun p => p.1 ∈ p.2 ∧ (H.induce (p.2 : Set G)).Connected)
  have hsum : (∑ p ∈ Y, Real.exp (t * T.load M (supp p)) * rootEnvelope H t c B Δ p) =
      ∑ p ∈ Z, Real.exp (t * T.load M (supp p)) * rootEnvelope H t c B Δ p := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : p.1 ∈ p.2 ∧ (H.induce (p.2 : Set G)).Connected <;>
      simp [rootEnvelope, hp]
  rw [hsum]
  have hZ (p : G × Finset G) (hp : p ∈ Z) :
      p.1 ∈ p.2 ∧ ¬ Disjoint p.2 R ∧ (H.induce (p.2 : Set G)).Connected := by
    obtain ⟨hy, ho, hc⟩ := Finset.mem_filter.mp hp
    exact ⟨ho, hnear p ho (hY p hy), hc⟩
  have hprice : 0 < coefficientPrice t c Δ := by
    unfold coefficientPrice
    have : 0 < (Δ : ℝ) := by exact_mod_cast (by omega : 0 < Δ)
    positivity
  have hw (p : G × Finset G) (hp : p ∈ Z) :
      Real.exp (t * T.load M (supp p)) * rootEnvelope H t c B Δ p ≤
        B * (4 * (Δ : ℝ) ^ 2)⁻¹ ^ p.2.card := by
    obtain ⟨ho, _, hc⟩ := hZ p hp
    simp only [rootEnvelope, ho, hc, and_self, ite_true]
    refine (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hload p ho hc) ht))
      (by positivity)).trans_eq ?_
    rw [show t * (c * (p.2.card : ℝ)) = (p.2.card : ℝ) * (t * c) by ring,
      Real.exp_nat_mul]
    unfold coefficientPrice
    rw [mul_inv, mul_pow]
    have hne : (Real.exp (t * c)) ^ p.2.card ≠ 0 := by positivity
    rw [inv_pow]
    field_simp
  exact (rooted_weight_sum H Δ hΔ hdeg R Z _ B hB hZ hw).trans
    (mul_le_mul_of_nonneg_left hR (by positivity))

end SigmaModel.ResidualWalks
