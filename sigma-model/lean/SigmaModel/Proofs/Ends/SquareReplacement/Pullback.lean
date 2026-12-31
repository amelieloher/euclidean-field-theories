module

public import SigmaModel.Proofs.Moves.InitialSelectors.MixtureSitewise

/-! Dimension-independent pullback of spin jets for the square rule (P2:L1760). -/

public section

open SigmaModel.Compact Set

namespace SigmaModel.CompactSquareReplacement

/-- Pulling back by a selection of spin coordinates with isometries preserves the jet bound.
Coordinates may be repeated, since the configuration norm is the supremum norm. -/
theorem smoothBound_coordinatePullback {X Z E : Type*} [Fintype X] [Fintype Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n m : ℕ} {C : ℝ}
    {f : Config Z n → E} (hf : smoothBound f m C) (p : Z → X)
    (a : Z → Amb n ≃ₗᵢ[ℝ] Amb n) :
    smoothBound (fun q : Config X n => f (fun z => rotSpin (a z) (q (p z)))) m C := by
  let L : (X → Amb n) →L[ℝ] (Z → Amb n) := ContinuousLinearMap.pi fun z =>
    (a z).toContinuousLinearEquiv.toContinuousLinearMap.comp (ContinuousLinearMap.proj (p z))
  have hL : ‖L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg v)]
    exact fun z => ((a z).norm_map (v (p z))).le.trans (norm_le_pi_norm v (p z))
  let F : Config X n → E := fun q => f (fun z => rotSpin (a z) (q (p z)))
  have hc : MapsTo L (ambientChart (univ : Set (Config X n))) (ambientChart univ) :=
    fun v hv => ⟨fun z hz => hv.1 (p z) ((a z).injective (hz.trans (map_zero _).symm)), trivial⟩
  have he : EqOn (normalizedExtension F) (normalizedExtension f ∘ L) (ambientChart univ) := by
    intro v hv
    rw [normalizedExtension, dite_eq_left hv.1]
    change _ = normalizedExtension f (L v)
    rw [normalizedExtension, dite_eq_left (hc hv).1]
    apply congrArg f
    funext z
    apply Subtype.ext
    change a z (‖v (p z)‖⁻¹ • v (p z)) = ‖a z (v (p z))‖⁻¹ • a z (v (p z))
    rw [map_smul, (a z).norm_map]
  refine ⟨(hf.1.comp L.contDiff.contDiffOn hc).congr he, fun q k hk => ?_⟩
  let v : X → Amb n := fun x => q x
  have hv : v ∈ ambientChart (univ : Set (Config X n)) := MovesMixture.coe_mem_ambientChart q
  have ho := MovesMixture.isOpen_ambientChart_univ' (X := X) (n := n)
  have ho' := MovesMixture.isOpen_ambientChart_univ' (X := Z) (n := n)
  have hEq : normalizedExtension F =ᶠ[nhds v] normalizedExtension f ∘ L :=
    Filter.eventually_of_mem (ho.mem_nhds hv) he
  have hp := ho'.preimage L.continuous
  rw [(hEq.iteratedFDeriv ℝ k).eq_of_nhds, ← iteratedFDerivWithin_of_isOpen k hp (hc hv),
    L.iteratedFDerivWithin_comp_right hf.1 ho'.uniqueDiffOn hp.uniqueDiffOn (hc hv)
      (by exact_mod_cast le_top),
    iteratedFDerivWithin_of_isOpen k ho' (hc hv)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans
    (hf.2 (fun z => rotSpin (a z) (q (p z))) k hk)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact pow_le_one₀ (norm_nonneg _) hL

end SigmaModel.CompactSquareReplacement
