module

public import SigmaModel.Proofs.Exp.Energy.Regional
public import SigmaModel.Proofs.Exp.Energy.BallBudget

/-! Counting coarse bonds in the assigned region (EnergyLowerAt, L1289). -/

public section

namespace SigmaModel.EnergyLowerAt

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G') (s : StepState n G G')

open Classical in
theorem assigned_exp_budget {R C : ℝ}
    (h : ∀ (G : Type) [AddCommGroup G] (T : Periods G)
      (S : Finset (EdgeOf G)) (f : EdgeOf G),
      ∑ e ∈ S, Real.exp (-(1 / R) * T.placeDist (T.bondPlace e) (T.bondPlace f)) ≤ C)
    (f : X.edges s.B) :
    ∑ e ∈ fineAssigned X s,
      Real.exp (-X.T.placeDist (X.T.bondPlace e) (X.T.bondPlace f) / R) ≤ C := by
  have he (e : EdgeOf G) : -X.T.placeDist (X.T.bondPlace e) (X.T.bondPlace f) / R =
      -(1 / R) * X.T.placeDist (X.T.bondPlace e) (X.T.bondPlace f) := by ring
  simp only [he]
  calc
    _ = ∑ e ∈ (fineAssigned X s).image Subtype.val,
        Real.exp (-(1 / R) * X.T.placeDist (X.T.bondPlace e) (X.T.bondPlace f)) := by
      rw [Finset.sum_image Subtype.val_injective.injOn]
    _ ≤ _ := h G X.T _ f

private theorem coarseAssigned_near_anchor (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hM : (X.g.side : ℝ) ≤ X.M) (f : X.T'.bondsIn s.B) (hf : f ∈ coarseAssigned X s) :
    ∃ k ∈ s.m, X.T'.dist f.val.1 (markAnchor X.T X.T' (g := X.g) k) ≤ 8 * X.M := by
  classical
  obtain ⟨k, hk, hd⟩ := (Finset.mem_filter.mp hf).2
  refine ⟨k, hk, ?_⟩
  let Y := markAnchor X.T X.T' (g := X.g) k
  have h₁ := near_coarse_base X.T X.T' hg f.val (markPlace X.g X.T X.T' k)
  have h₂ := mark_anchor_close X.T X.T' hg hc k
  have h₃ := place_triangle X.T (X.g.blockPlace (X.T'.lift f.val.1))
    (markPlace X.g X.T X.T' k) (X.g.blockPlace (X.T'.lift Y))
  rw [coarse_place_eq X.T X.T' hg hc, place_symm X.T (markPlace X.g X.T X.T' k)] at h₃
  have hside : (1 : ℝ) ≤ X.g.side := by exact_mod_cast hg.side_pos
  have h₄ : (X.g.side : ℝ) * X.T'.dist f.val.1 Y ≤ 8 * X.M := by
    change _ ≤ (5 : ℝ) * X.M at hd
    linarith
  have h₅ := mul_le_mul_of_nonneg_right hside (ObsEnergy.dist_nonneg X.T' f.val.1 Y)
  linarith

private theorem coarse_ball_count {K : ℝ}
    (hK : 0 ≤ K) (hT : IsSiteDist X.T'.dist K) (Y : G')
    (S : Finset (X.T'.bondsIn s.B)) (hS : ∀ f ∈ S, X.T'.dist f.val.1 Y ≤ 8 * X.M)
    (hM : 1 ≤ (X.M : ℝ)) :
    (S.card : ℝ) ≤ 162 * K * (X.M : ℝ) ^ 2 := by
  classical
  let Q := S.image fun f => f.val.1
  have hcard : S.card ≤ (Q ×ˢ (Finset.univ : Finset (Fin 2))).card := by
    apply Finset.card_le_card_of_injOn (fun f : X.T'.bondsIn s.B => f.val)
    · intro f hf
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hf, Finset.mem_univ _⟩
    · exact Subtype.val_injective.injOn
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at hcard
  have hq : (Q.card : ℝ) ≤ K * (1 + 8 * X.M) ^ 2 := by
    apply hT.growth Y (8 * X.M) Q (by positivity)
    intro Z hZ
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hZ
    exact hS f hf
  have hs : (S.card : ℝ) ≤ 2 * Q.card := by exact_mod_cast (hcard.trans_eq (Nat.mul_comm _ _))
  have hpow : (1 + 8 * (X.M : ℝ)) ^ 2 ≤ (9 * X.M) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  nlinarith only [hs, hq, mul_le_mul_of_nonneg_left hpow hK]

theorem assigned_count :
    ∃ C : ℝ, 0 < C ∧ ∀ (G G' : Type) [AddCommGroup G] [AddCommGroup G']
      (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (X : StepOn 𝕜 n G G') (s : StepState n G G'),
      X.g.IsLawful → X.T.IsCoarse X.g X.T' → (X.g.side : ℝ) ≤ X.M →
      ((coarseAssigned X s).card : ℝ) ≤ C * (X.M : ℝ) ^ 2 * s.m.card := by
  classical
  obtain ⟨K, hK, hb⟩ := TorusSiteDist.proof
  refine ⟨162 * K, by positivity, ?_⟩
  intro G G' _ _ 𝕜 _ n X s hg hc hM
  let S := coarseAssigned X s
  let F (k : Mark G G') := S.filter fun f =>
    X.T'.dist f.val.1 (markAnchor X.T X.T' (g := X.g) k) ≤ 8 * X.M
  have hsub : S ⊆ s.m.biUnion F := by
    intro f hf
    obtain ⟨k, hk, h⟩ := coarseAssigned_near_anchor X s hg hc hM f hf
    exact Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_filter.mpr ⟨hf, h⟩⟩
  have hcard : S.card ≤ ∑ k ∈ s.m, (F k).card :=
    (Finset.card_le_card hsub).trans (Finset.card_biUnion_le)
  have hM' : (1 : ℝ) ≤ X.M := (show (1 : ℝ) ≤ X.g.side by exact_mod_cast hg.side_pos).trans hM
  calc
    _ ≤ ∑ k ∈ s.m, ((F k).card : ℝ) := by exact_mod_cast hcard
    _ ≤ ∑ k ∈ s.m, 162 * K * (X.M : ℝ) ^ 2 := by
      apply Finset.sum_le_sum
      intro k _
      exact coarse_ball_count X s hK.le (hb G' X.T') _ _ (fun f hf => (Finset.mem_filter.mp hf).2)
        hM'
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring

end SigmaModel.EnergyLowerAt
