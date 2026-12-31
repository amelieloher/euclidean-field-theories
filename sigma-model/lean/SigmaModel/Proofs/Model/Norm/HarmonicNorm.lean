module

public import SigmaModel.Statements.Model.HarmonicNorm
public import SigmaModel.Proofs.Bg.Sphere.Harmonics.Existence

/-!
# HarmonicNorm

The projected tensor has positive norm and its normalization has norm one
at L458–L459, as used in the spin correlation at L462.
-/

public section

namespace SigmaModel

theorem HarmonicNorm.proof : HarmonicNorm.Stmt := by
  intro n l hn _ q
  obtain ⟨P, c, h⟩ := Bg.Harmonics.proof n l hn
  have hunit : ‖harmonic l (q : Amb n)‖ = 1 := by
    rw [← (Bg.HarmonicDefs.proof n l P c h).2 q]
    exact h.2.2 q
  refine ⟨norm_pos_iff.mpr ?_, hunit⟩
  intro hzero
  simp [harmonic, hzero] at hunit

end SigmaModel
