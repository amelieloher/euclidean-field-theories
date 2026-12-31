module

public import SigmaModel.Proofs.Bg.Sphere.Moderate.AmbientJets

/-!
# ModerateComposition

The chain rule for chart substitution and freezing at L4016–L4018 and L4407–L4416.


-/

public section

namespace SigmaModel.Bg

/-- The outer derivative bounds are only needed at the values of the inner family. -/
theorem ModerateProof.compOfBounds {T O : Type*} {V W Y : T → Type*}
    [∀ t, NormedAddCommGroup (V t)] [∀ t, NormedSpace ℝ (V t)]
    [∀ t, NormedAddCommGroup (W t)] [∀ t, NormedSpace ℝ (W t)]
    [∀ t, NormedAddCommGroup (Y t)] [∀ t, NormedSpace ℝ (Y t)]
    {b : T → ℝ} {U : ∀ t, Set (V t)} {U' : ∀ t, Set (W t)}
    {F : O → ∀ t, V t → W t} {G : O → ∀ t, W t → Y t}
    (hb : ∀ t, 1 ≤ b t) (hU : ∀ t, IsOpen (U t)) (hU' : ∀ t, IsOpen (U' t))
    (hF : ModerateAmbient b U F)
    (hG : ∀ o t, ContDiffOn ℝ ((⊤ : ENat) : WithTop ENat) (G o t) (U' t))
    (hmap : ∀ o t, Set.MapsTo (F o t) (U t) (U' t))
    (houter : ∀ r : ℕ, ∃ d : ℕ, ∀ o, ∃ K : ℝ, 0 < K ∧ ∀ t, ∀ v ∈ U t, ∀ i ≤ r,
      ‖iteratedFDerivWithin ℝ i (G o t) (U' t) (F o t v)‖ ≤ K * b t ^ d) :
    ModerateAmbient b U (fun o t v => G o t (F o t v)) := by
  refine ⟨fun o t => (hG o t).comp (hF.1 o t) (hmap o t), fun r => ?_⟩
  obtain ⟨e, he⟩ := ModerateProof.ambientUpTo hb hF r
  obtain ⟨d, hd⟩ := houter r
  refine ⟨d + e * r, fun o => ?_⟩
  obtain ⟨C, hC, hCb⟩ := he o
  obtain ⟨K, hK, hKb⟩ := hd o
  refine ⟨r.factorial * K * C ^ r, ?_, fun t v hv => ?_⟩
  · exact mul_pos (mul_pos (by exact_mod_cast Nat.factorial_pos r) hK)
      (pow_pos (zero_lt_one.trans_le hC) _)
  · have hbase : 1 ≤ C * b t ^ e :=
      one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (hb t))
    refine (norm_iteratedFDerivWithin_comp_le (hG o t) (hF.1 o t) (n := r) (by simp)
      (hU' t).uniqueDiffOn (hU t).uniqueDiffOn (hmap o t) hv (hKb t v hv)
      fun i hi hir => (hCb t v hv i hir).trans
        (le_self_pow₀ hbase (Nat.ne_of_gt hi))).trans_eq ?_
    rw [mul_pow, pow_add, pow_mul]
    ring

theorem ModerateComposition.proof : ModerateComposition.Stmt := by
  intro T O V W Y _ _ _ _ _ _ b U U' hb hU hU' F G hF hG hmap
  refine ModerateProof.compOfBounds hb hU hU' hF hG.1 hmap fun r => ?_
  obtain ⟨d, hd⟩ := ModerateProof.ambientUpTo hb hG r
  refine ⟨d, fun o => ?_⟩
  obtain ⟨K, hK, hKb⟩ := hd o
  exact ⟨K, zero_lt_one.trans_le hK, fun t v hv => hKb t _ (hmap o t hv)⟩

end SigmaModel.Bg
