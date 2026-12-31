module

public import SigmaModel.Defs.Step.Restore
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Independence of the frame in aligned and affine tests (L1079, L2116–L2120). -/

public section

namespace SigmaModel.StepRestoration

/-- Any orthonormal pair in the ambient space can be sent to another by a linear isometry. -/
theorem frame_equiv {n : ℕ} (hn : 2 ≤ n) {e v e' v' : Amb n}
    (h : IsFrame e v) (h' : IsFrame e' v') :
    ∃ g : Amb n ≃ₗᵢ[ℝ] Amb n, g e = e' ∧ g v = v' := by
  classical
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let s : Set (Fin n) := {i | i.val < 2}
  have extension (a b : Amb n) (ha : IsFrame a b) :
      ∃ B : OrthonormalBasis (Fin n) ℝ (Amb n), B i₀ = a ∧ B i₁ = b := by
    let f : Fin n → Amb n := fun i => if i.val = 0 then a else b
    have hf : Orthonormal ℝ (s.domRestrict f) := by
      rw [orthonormal_iff_ite]
      intro i j
      have hi : i.val.val < 2 := i.property
      have hj : j.val.val < 2 := j.property
      have haa : inner ℝ a a = 1 := by rw [real_inner_self_eq_norm_sq, ha.norm_e, one_pow]
      have hbb : inner ℝ b b = 1 := by rw [real_inner_self_eq_norm_sq, ha.norm_v, one_pow]
      have hba : inner ℝ b a = 0 := (real_inner_comm _ _).trans ha.orth
      by_cases h₀ : i.val.val = 0 <;> by_cases h₁ : j.val.val = 0
      · have he : i = j := Subtype.ext (Fin.ext (by omega))
        simp only [he, Set.domRestrict, f, h₁, ite_true, haa]
      · have he : i ≠ j := fun he => h₁ (he ▸ h₀)
        simp [Set.domRestrict, f, h₀, h₁, he, ha.orth]
      · have he : i ≠ j := fun he => h₀ (he ▸ h₁)
        simp [Set.domRestrict, f, h₀, h₁, he, hba]
      · have he : i = j := Subtype.ext (Fin.ext (by omega))
        simp only [he, Set.domRestrict, f, h₁, ite_false, ite_true, hbb]
    obtain ⟨B, hB⟩ := hf.exists_orthonormalBasis_extension_of_card_eq finrank_euclideanSpace
    exact ⟨B, by simpa [f, i₀] using hB i₀ (by change 0 < 2; omega),
      by simpa [f, i₁] using hB i₁ (by change 1 < 2; omega)⟩
  obtain ⟨B, hB₀, hB₁⟩ := extension e v h
  obtain ⟨C, hC₀, hC₁⟩ := extension e' v' h'
  let g := B.repr.trans C.repr.symm
  have hg (i : Fin n) : g (B i) = C i := by
    apply C.repr.injective
    simp [g, OrthonormalBasis.repr_self]
  exact ⟨g, hB₀ ▸ hC₀ ▸ hg i₀, hB₁ ▸ hC₁ ▸ hg i₁⟩

/-- A linear isometry carrying the frame carries the entire tilted spin curve. -/
theorem rotSpin_tilt {n : ℕ} {e v e' v' : Amb n}
    {h : IsFrame e v} {h' : IsFrame e' v'}
    (g : Amb n ≃ₗᵢ[ℝ] Amb n) (he : g e = e') (hv : g v = v') (t : ℝ) :
    rotSpin g (tilt h t) = tilt h' t := by
  apply Subtype.ext
  simp [rotSpin, tilt, map_add, map_smul, he, hv]

end SigmaModel.StepRestoration
