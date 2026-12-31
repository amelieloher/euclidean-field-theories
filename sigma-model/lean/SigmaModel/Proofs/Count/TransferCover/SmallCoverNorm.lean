module

public import SigmaModel.Defs.Count.Remainder
public import SigmaModel.Proofs.Exp.ResidualTerms.Geometry
public import SigmaModel.Proofs.Loc.SiteSums.Geometry
public import SigmaModel.Proofs.Obs.Loads.Walk

/-! Turning coefficient estimates on bounded supports into a weighted site
norm estimate (L7062–L7071). -/

public section

open scoped ENNReal

namespace SigmaModel

/-- Uniform finiteness of the small-load cover keys meeting one site, with
an explicit bound independent of the period and of the site. -/
theorem CountRemainder.coverNorm_small_le {G : Type} [AddCommGroup G] {n : ℕ}
    (T : Periods G) (M A : ℕ) (p η : ℝ) (hM : 1 ≤ M) (hp : 0 ≤ p) (hη : 0 ≤ η)
    (K : WeightFamily ℂ n G)
    (hs : ∀ P J q, K P J q ≠ 0 → T.sites J ⊆ P)
    (hv : ∀ P J q, T.load M P ≤ A → ‖K P J q‖ ≤ η) :
    CountRemainder.coverNorm T M p
      (fun P J q => if T.load M P ≤ A then K P J q else 0) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (3 * (2 * (3 * (M * A)) + 1) ^ 2) *
        Real.exp (p * A) * η) := by
  classical
  unfold CountRemainder.coverNorm
  apply iSup_le
  intro x
  let r := 3 * (M * A)
  let B := ResidualWalks.graphBall T r x
  let E : Finset (EdgeOf G) := B ×ˢ (Finset.univ : Finset (Fin 2))
  let S := B.powerset ×ˢ E.powerset
  let F : Finset G × Finset (EdgeOf G) → ℝ≥0∞ := fun k =>
    if x ∈ k.1 then
      ENNReal.ofReal (Real.exp (p * T.load M k.1)) *
        (⨆ q, ‖if T.load M k.1 ≤ A then K k.1 k.2 q else 0‖ₑ)
    else 0
  have hzero (k : Finset G × Finset (EdgeOf G)) (hk : k ∉ S) : F k = 0 := by
    by_cases hx : x ∈ k.1
    · by_cases ha : T.load M k.1 ≤ A
      · have hP : k.1 ⊆ B := by
          intro y hy
          apply (ResidualWalks.graphBall_mem T).mpr
          exact (LocSiteSums.graphDist_le_of_load T (ObsLoads.load_eligible (T := T) hM k.1).1
            rfl hx hy).trans (by dsimp [r]; gcongr)
        have hK (q : Config G n) : K k.1 k.2 q = 0 := by
          by_contra hn
          have hE : k.2 ⊆ E := by
            intro j hj
            exact Finset.mem_product.mpr ⟨hP (hs _ _ _ hn
              (Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst hj))), Finset.mem_univ _⟩
          exact hk (Finset.mem_product.mpr
            ⟨Finset.mem_powerset.mpr hP, Finset.mem_powerset.mpr hE⟩)
        simp [F, hx, ha, hK]
      · simp [F, hx, ha]
    · simp [F, hx]
  have hterm (k : Finset G × Finset (EdgeOf G)) :
      F k ≤ ENNReal.ofReal (Real.exp (p * A) * η) := by
    by_cases hx : x ∈ k.1
    · by_cases ha : T.load M k.1 ≤ A
      · simp only [F, hx, ha, ite_true]
        rw [ENNReal.ofReal_mul (Real.exp_nonneg _)]
        apply mul_le_mul'
        · exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left (by exact_mod_cast ha) hp))
        · apply iSup_le
          intro q
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (hv _ _ _ ha)
      · simp [F, hx, ha]
    · simp [F, hx]
  have hcard : S.card ≤ 2 ^ (3 * (2 * r + 1) ^ 2) := by
    have hB : B.card ≤ (2 * r + 1) ^ 2 := ResidualWalks.graphBall_card T r x
    have hE : E.card = B.card * 2 := by simp [E]
    simp only [S, Finset.card_product, Finset.card_powerset, hE, ← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    omega
  change (∑' k, F k) ≤ _
  rw [tsum_eq_sum hzero]
  calc
    _ ≤ ∑ _k ∈ S, ENNReal.ofReal (Real.exp (p * A) * η) :=
      Finset.sum_le_sum fun k _ => hterm k
    _ = ENNReal.ofReal ((S.card : ℝ) * (Real.exp (p * A) * η)) := by
      rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg (Real.exp_nonneg _) hη)
      exact_mod_cast hcard

end SigmaModel
