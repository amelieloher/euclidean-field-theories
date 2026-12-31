module

public import YMFlow.M1.Statements.Kernels
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Proofs.Quadratic.Maxwell
public import YMFlow.M1.Proofs.Quadratic.Weak

/-!
# Quadratic (Statement 4.6, note:719-734)

The Maxwell coefficient is `π = -α/2` with `α = ∑_z F((0,0),(z,0)) d_1²` (the second moment about the
midpoints of the links). The symmetries and the vanishing on gradients make the second moment tensor
`α (|k|² δ - k kᵀ)` (`Tensor`), the Taylor expansion of `cos(k·d)` gives the quartic bound (`Estimate`),
the cubic bound of `HasMaxwell` and the uniqueness of `π` follow (`Maxwell`); the last claim is
`(1+t)^4 ≤ C(ν) e^{νt}` (`Weak`).
-/

public section

namespace YMFlow.M1.Quadratic

open YMFlow

theorem proof : (_root_.YMFlow.Facts.Fourier.Stmt ∧ _root_.YMFlow.Facts.Fourier.L1Stmt ∧
    _root_.YMFlow.Facts.LaplacianStmt) → _root_.YMFlow.Quadratic.Stmt := by
  intro _
  refine ⟨⟨200000, by norm_num, fun F _ hT hS hV hF => ⟨⟨piOf F, hasMaxwell_piOf hF hS hT hV⟩, ?_⟩⟩,
    norm4_le_wnorm⟩
  intro π hπ
  have e := eq_piOf hF hS hT hV hπ
  subst e
  exact ⟨by simpa using abs_piOf_le hF |>.trans (by
      have : 0 ≤ F.norm4.toReal := ENNReal.toReal_nonneg
      nlinarith), fun k => mnorm_sub_le hF hS hT hV k⟩

end YMFlow.M1.Quadratic
