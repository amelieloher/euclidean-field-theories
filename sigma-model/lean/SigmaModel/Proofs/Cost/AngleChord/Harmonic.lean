module

public import SigmaModel.Defs.Spin.Prediction

/-! The degree-one harmonic in L5007 is the spin under an isometric reindexing. -/

public section

namespace SigmaModel.CostAngleChord

/-- Reindex the single tensor index of the degree-one harmonic. -/
noncomputable def degreeOneIso (n : ℕ) : Amb n ≃ₗᵢ[ℝ] Tensor n 1 :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.funUnique (Fin 1) (Fin n)).symm

private theorem symTraceless_one (n : ℕ) : symTraceless n 1 = ⊤ := by
  apply top_unique
  intro T _
  constructor
  · intro σ I
    have h : I ∘ σ = I := by
      funext a
      exact congrArg I (Subsingleton.elim (σ a) a)
    rw [h]
  · intro a b hab
    exact (hab (Subsingleton.elim _ _)).elim

theorem harmonic_one_eq (n : ℕ) (q : Sph n) :
    harmonic 1 (q : Amb n) = degreeOneIso n (q : Amb n) := by
  have ht : tensorPow 1 (q : Amb n) = degreeOneIso n (q : Amb n) := by
    ext I
    change (∏ a : Fin 1, (q : Amb n) (I a)) = (q : Amb n) (I default)
    exact Fin.prod_univ_one _
  have hp : (symTraceless n 1).starProjection (tensorPow 1 (q : Amb n)) =
      tensorPow 1 (q : Amb n) :=
    Submodule.starProjection_eq_self_iff.mpr (by rw [symTraceless_one]; trivial)
  unfold harmonic
  rw [hp, ht, LinearIsometryEquiv.norm_map]
  have hq : ‖(q : Amb n)‖ = 1 := by simp
  rw [hq, inv_one, one_smul]

end SigmaModel.CostAngleChord
