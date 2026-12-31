module

public import YMFlow.M3.Statements.Joint

/-!
# l.ends, helper: the pairs at the two ends and the convergence of `ℱ_R` (B:302, B:549)

At `ϑ = 0` and `ϑ = 1` the pair `(𝒢_ϑ,𝒩_ϑ)` is `(𝒢₋,𝒩₋)` and `(𝒢₊,𝒩₊)`. Both are pairs on the joint space (x.joint (8)), so
all sums of `ℱ_R` and of the tadpoles converge absolutely (l.ward). This is the first half of `CalVAbsConv` at the two
ends; the second half is the sum of `⟨𝔭_ϑ,𝒢∘𝔭_ϑ⟩` per coarse cell.
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Ends

open YMFlow YMFlow.M3

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem pairTheta_zero (J : JointData N) (X : Lie N) (R : ℝ) :
    J.pairTheta K X R 0 = J.pairMinus K X R := by
  unfold JointData.pairTheta
  simp only [sub_zero, one_smul, zero_smul, add_zero]

theorem pairTheta_one (J : JointData N) (X : Lie N) (R : ℝ) : J.pairTheta K X R 1 = J.pairPlus K X R := by
  unfold JointData.pairTheta
  simp only [sub_self, one_smul, zero_smul, zero_add]

/-- **The sums of `ℱ_R` and of the tadpoles converge absolutely at both ends.** -/
theorem absConv_ends (hW : Ward.Stmt N ε K) (hJ : Joint.Stmt N ε K) {q : ℕ} (hq : 2 ≤ q) (Fd : M2.PertFlow K q)
    {χ : ℝ → ℝ} (hχ : IsCutoff χ) (J : JointData N) {X : Lie N} (hX : ‖X‖ = 1) (hV : J.Valid K (Fd.Winf 0) X)
    (H : HaarChart N) {R : ℝ} (hR : 2 ≤ R) :
    (jointSpace K (Fd.Winf 0) X (Fd.Winf 1) H).AbsConv (J.pairTheta K X R 0).1.lab (J.pairTheta K X R 0).2.lab (chiR χ R) ∧
    (jointSpace K (Fd.Winf 0) X (Fd.Winf 1) H).AbsConv (J.pairTheta K X R 1).1.lab (J.pairTheta K X R 1).2.lab (chiR χ R) := by
  obtain ⟨cg, -, h⟩ := hJ q hq Fd
  have h8 := (h X hX).2.2.2.2.2.2.2 J hV R hR
  have hm := h8.2.2.2.2.2.2.2.2.1
  have hp := h8.2.2.2.2.2.2.2.2.2
  have hA := ((hW q hq Fd X hX H).2.1 χ hχ R hR).2
  rw [pairTheta_zero, pairTheta_one]
  exact ⟨hA _ _ hm, hA _ _ hp⟩

end YMFlow.M3.Proofs.Ends
