module

public import SigmaModel.Proofs.Mass.Witness.Geometry

/-! Placement of the two angle tests in axial half-planes, L6629–L6631. -/

public section

open MeasureTheory ProbabilityTheory

namespace SigmaModel.MassPlaneWitness

private theorem shift_iterate {n : ℕ} (k : ℕ) (q : Config (Site 0 0) n) (x : Site 0 0) :
    (shiftOne^[k] q) x = q (x.1 + (k : ZMod 0), x.2) := by
  induction k generalizing q with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, shiftOne]
    congr 1
    ext
    · push_cast; ring
    · rfl

theorem place_tests {n ℓ : ℕ} {y : (MobOffset ℓ → Amb n) → Amb n} {α : ℝ} {m : ℕ}
    {μ : Measure (Config (Site 0 0) n)}
    (hU : Continuous (rawTest (R := 0) y α m 0))
    (hV : Continuous (rawTest (R := 0) y α m (2 * ℓ)))
    (hi : IsOInvariant (rawTest y α m 0))
    (hmp : MeasurePreserving (fun (q : Config (Site 0 0) n) (x : Site 0 0) =>
      q (x.2 - (ℓ : ZMod 0), x.1)) μ μ) :
    ∃ F G : Config (Site 0 0) n → ℝ,
      IsHalfLocal F ∧ IsHalfLocal G ∧ IsOInvariant F ∧ IsOInvariant G ∧
      covariance (F ∘ reflect) (G ∘ shiftOne^[ℓ]) μ =
        covariance (rawTest y α m 0) (rawTest y α m (2 * ℓ)) μ ∧
      variance (F ∘ reflect) μ = variance (rawTest y α m 0) μ ∧
      variance (G ∘ shiftOne^[ℓ]) μ = variance (rawTest y α m (2 * ℓ)) μ := by
  let U := rawTest (R := 0) y α m 0
  let V := rawTest (R := 0) y α m (2 * ℓ)
  let σ (x : Site 0 0) : Site 0 0 := ((ℓ : ZMod 0) - x.2, x.1)
  let τ (x : Site 0 0) : Site 0 0 := (x.2, x.1)
  let Ψ (q : Config (Site 0 0) n) (x : Site 0 0) := q (x.2 - (ℓ : ZMod 0), x.1)
  let F (q : Config (Site 0 0) n) := U (q ∘ σ)
  let G (q : Config (Site 0 0) n) := U (q ∘ τ)
  have hf : IsHalfLocal F := by
    refine rawTest_halfLocal hU σ fun d => ?_
    change (0 : ℤ) ≤ (ℓ : ℤ) - d.2.val ∧ (0 : ℤ) ≤ (ℓ : ℤ) - d.2.val
    have := d.2.isLt
    omega
  have hg : IsHalfLocal G := by
    refine rawTest_halfLocal hU τ fun d => ?_
    change (0 : ℤ) ≤ (d.2.val : ℤ) ∧ (0 : ℤ) ≤ (d.2.val : ℤ)
    omega
  have hF : F ∘ reflect = U ∘ Ψ := by
    funext q
    change U (reflect q ∘ σ) = U (Ψ q)
    congr 1
    funext x
    simp [reflect, σ, Ψ, neg_sub]
  have hG : G ∘ shiftOne^[ℓ] = V ∘ Ψ := by
    funext q
    change rawTest y α m 0 (shiftOne^[ℓ] q ∘ τ) = rawTest y α m (2 * ℓ) (Ψ q)
    simp only [rawTest, Nat.zero_add, Function.comp_apply, τ, shift_iterate, Ψ,
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    have e (d : MobOffset ℓ) : (d.2.val : ZMod 0) + ℓ =
        2 * (ℓ : ZMod 0) + d.2.val - ℓ := by ring
    simp only [← e]
  refine ⟨F, G, hf, hg, fun g q => hi g (q ∘ σ), fun g q => hi g (q ∘ τ), ?_, ?_, ?_⟩
  · rw [hF, hG, ← covariance_map hU.aestronglyMeasurable hV.aestronglyMeasurable
      hmp.aemeasurable, hmp.map_eq]
  · rw [hF, ← variance_map hU.measurable.aemeasurable hmp.aemeasurable, hmp.map_eq]
  · rw [hG, ← variance_map hV.measurable.aemeasurable hmp.aemeasurable, hmp.map_eq]

end SigmaModel.MassPlaneWitness
