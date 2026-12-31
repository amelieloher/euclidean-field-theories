module

public import SigmaModel.Statements.Count.NearParts

/-! Common geometry and decaying parameter differences at L7060–L7061 and L7073. -/

public section

namespace SigmaModel.CountRawKept

/-- The common positive-depth observation data differ only in kernels, roots and polynomials. -/
theorem stepData_near {n L : ℕ} {Cl : StepClass} {φ : ℝ → ℝ}
    {T V : CountTower} (hT : T.IsRegular .plus φ n L Cl)
    (hV : V.IsRegular .minus φ n L Cl)
    {σ : ℕ → ℕ → ℝ} {a C ρ : ℝ} (hC : 0 ≤ C) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (hdiff : ∀ i, 0 < i → T.DiffLe V (ordinaryGrid φ L) i a (C * ρ ^ i) ∧
      CoefBound (T.formal.poly i - V.formal.poly i) σ (C * ρ ^ i))
    (s : StepScales n) (i : ℕ) (hi : 0 < i) (b W Kc : ℝ) :
    (T.stepData Cl s i b W Kc).IsNear (V.stepData Cl s i b W Kc) a σ
      (C * ρ ^ i) := by
  have hgT : T.formal.grid i = ordinaryGrid φ L := by
    rw [hT.2.1]
    cases i with
    | zero => omega
    | succ i => rfl
  have hgV : V.formal.grid i = ordinaryGrid φ L := by
    rw [hV.2.1]
    cases i with
    | zero => omega
    | succ i => rfl
  refine ⟨?_, ?_, ?_, (hdiff i hi).2⟩
  · simp only [CountTower.stepData, FormalTower.stepData]
    rw [hgT, hgV, hT.2.2.1, hV.2.2.1]
    rfl
  · change (T.formal.ops i).DistLe (V.formal.ops i) (T.formal.grid i) a (C * ρ ^ i)
    rw [hgT]
    exact (hdiff i hi).1.ops
  · refine ⟨T.root, V.root, Cl.c₀, Cl.d, Cl.R, ?_, ?_, ?_⟩
    · change StepGeometry.ofRoots T.formal.c₀ Cl.d Cl.R T.root = _
      rw [hT.2.2.2.c₀_eq]
    · change StepGeometry.ofRoots V.formal.c₀ Cl.d Cl.R V.root = _
      rw [hV.2.2.2.c₀_eq]
    · intro k hk
      change k ∈ ({i, i + 1} : Set ℕ) at hk
      have hki : i ≤ k := by simp at hk; omega
      have hroot := (hdiff k (hi.trans_le hki)).1.root
      intro A
      apply (hroot A).trans
      apply mul_le_mul_of_nonneg_left _ hC
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk
      rcases hk with rfl | rfl
      · rfl
      · rw [pow_succ]
        exact mul_le_of_le_one_right (pow_nonneg hρ _) hρ'

end SigmaModel.CountRawKept
