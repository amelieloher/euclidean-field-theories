module

public import SigmaModel.Proofs.Spin.Contraction.WindowRows
public import SigmaModel.Proofs.Spin.Contraction.InteriorLift

/-!
# Placement of fine-window ancestors in the auxiliary square

L3332 and L3443. The fine window lies well inside the auxiliary block
square. The ordinary-grid index computation follows the local
SigmaModel/Proofs/Spin/Auxiliary/Windows.lean development.
-/

public section

namespace SigmaModel.SpinContraction

open scoped Matrix

private theorem ordinary_coords (φ : ℝ → ℝ) {L : ℕ} (hL : 0 < L) (x : Lattice)
    (μ : Fin 2) :
    ((ordinaryGrid φ L).mat *ᵥ x) μ = (L : ℤ) * x μ ∧
    (ordinaryGrid φ L).index x μ = x μ / (L : ℤ) := by
  constructor
  · fin_cases μ <;>
      simp [StepGrid.mat, ordinaryGrid, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hL' : (0 : ℤ) < L := by exact_mod_cast hL
  have hs (i : Fin 2) : (ordinaryGrid φ L).slope x i + (L : ℤ) ^ 2 =
      L * (2 * x i + 1) := by
    obtain ⟨a, b⟩ := StepGrid.slope_apply (ordinaryGrid φ L) x
    fin_cases i
    · change (ordinaryGrid φ L).slope x 0 + (L : ℤ) ^ 2 = _
      rw [a]
      simp [ordinaryGrid]
      ring
    · change (ordinaryGrid φ L).slope x 1 + (L : ℤ) ^ 2 = _
      rw [b]
      simp [ordinaryGrid]
      ring
  change ((ordinaryGrid φ L).slope x μ + (L : ℤ) ^ 2) / (2 * (L : ℤ) ^ 2) = _
  rw [hs, show 2 * (L : ℤ) ^ 2 = L * (2 * L) by ring,
    Int.mul_ediv_mul_of_pos _ _ hL', ← Int.ediv_ediv_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)]
  congr 1
  omega

private theorem ediv_difference {L r : ℕ} (hL : 0 < L) (x y : ℤ)
    (hxy : |(x : ℝ) - y| ≤ r) :
    |((x / (L : ℤ) : ℤ) : ℝ) - ((y / (L : ℤ) : ℤ) : ℝ)| ≤
      (r : ℝ) / L + 1 := by
  have hL' : (0 : ℤ) < L := by exact_mod_cast hL
  have hLr : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hx₁ := Int.emod_nonneg x hL'.ne'
  have hx₂ := Int.emod_lt_of_pos x hL'
  have hy₁ := Int.emod_nonneg y hL'.ne'
  have hy₂ := Int.emod_lt_of_pos y hL'
  have h₁ : (x : ℝ) = (L : ℝ) * ((x / (L : ℤ) : ℤ) : ℝ) + (x % (L : ℤ) : ℤ) := by
    exact_mod_cast (Int.emod_add_mul_ediv x (L : ℤ)).symm.trans (add_comm _ _)
  have h₂ : (y : ℝ) = (L : ℝ) * ((y / (L : ℤ) : ℤ) : ℝ) + (y % (L : ℤ) : ℤ) := by
    exact_mod_cast (Int.emod_add_mul_ediv y (L : ℤ)).symm.trans (add_comm _ _)
  have hx₁' : 0 ≤ ((x % (L : ℤ) : ℤ) : ℝ) := by exact_mod_cast hx₁
  have hx₂' : ((x % (L : ℤ) : ℤ) : ℝ) < L := by exact_mod_cast hx₂
  have hy₁' : 0 ≤ ((y % (L : ℤ) : ℤ) : ℝ) := by exact_mod_cast hy₁
  have hy₂' : ((y % (L : ℤ) : ℤ) : ℝ) < L := by exact_mod_cast hy₂
  obtain ⟨hlo, hhi⟩ := abs_le.mp hxy
  apply abs_le.mpr
  constructor
  · have H : -(r : ℝ) - L ≤ ((x / (L : ℤ) : ℤ) : ℝ) * L -
        ((y / (L : ℤ) : ℤ) : ℝ) * L := by
      linarith only [h₁, h₂, hlo, hx₂', hy₁']
    have he : -(r / (L : ℝ) + 1) * L = -(r : ℝ) - L := by field_simp; ring
    apply (le_of_mul_le_mul_right _ hLr)
    rw [he, sub_mul]
    exact H
  · apply (le_of_mul_le_mul_right _ hLr)
    rw [sub_mul, add_mul, div_mul_cancel₀ _ hLr.ne', one_mul]
    linarith only [h₁, h₂, hhi, hx₁', hy₂']

/-- A lifted fine-window site has its ancestor in the inner quarter of the auxiliary torus. -/
theorem input_block_interior {L r : ℕ} [NeZero L] (hr : L ≤ r) (φ : ℝ → ℝ)
    (hg : (ordinaryGrid φ L).IsLawful) (o : Lattice) (x : spinWindow o r) :
    let X := spinAux L r
    let g := ordinaryGrid φ L
    let a := (X.per 0).blockOf g (X.per 1) (inputLabel (r := r) g o x.1)
    ∀ μ : Fin 2, |(((X.per 1).lift a) μ : ℝ)| ≤ (spinAuxSide L r : ℝ) / 4 := by
  intro X g a μ
  have hL : 0 < L := NeZero.pos L
  have hLr : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hx := x.2
  simp only [spinWindow, Fintype.mem_piFinset, Finset.mem_Icc] at hx
  have hch : |(x.1 μ : ℝ) - o μ| ≤ r := by
    obtain ⟨hlo, hhi⟩ := hx μ
    have hlo' : (o μ : ℝ) - r ≤ x.1 μ := by exact_mod_cast hlo
    have hhi' : (x.1 μ : ℝ) ≤ o μ + r := by exact_mod_cast hhi
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hidx : |((g.index x.1 - g.index o) μ : ℝ)| ≤ (r : ℝ) / L + 1 := by
    rw [Pi.sub_apply, Int.cast_sub, (ordinary_coords φ hL x.1 μ).2,
      (ordinary_coords φ hL o μ).2]
    exact ediv_difference hL (x.1 μ) (o μ) hch
  have he : a = (X.per 1).proj (g.index x.1 - g.index o) := by
    dsimp only [a, inputLabel]
    rw [DriftHighPrediction.blockOf_project hg (auxiliary_coarse φ L r)]
    have h := hg.index_add (x.1 - g.mat *ᵥ g.index o) (g.index o)
    rw [sub_add_cancel] at h
    have h' : g.index (x.1 - g.mat *ᵥ g.index o) = g.index x.1 - g.index o :=
      eq_sub_of_add_eq h.symm
    change (X.per 1).proj (g.index (x.1 - g.mat *ᵥ g.index o)) = _
    rw [h']
  rw [he]
  let m := towerSide L (spinAuxSide L r) 1 1
  have hbound : |(((X.per 1).lift ((X.per 1).proj (g.index x.1 - g.index o))) μ : ℝ)| ≤
      |((g.index x.1 - g.index o) μ : ℝ)| := by
    let t := g.index x.1 - g.index o
    dsimp only [X, spinAux, TorusChain.per]
    change |(((Periods.square m m).lift ((Periods.square m m).proj t)) μ : ℝ)| ≤ |(t μ : ℝ)|
    fin_cases μ
    · exact abs_valMinAbs_intCast_le m (t 0)
    · exact abs_valMinAbs_intCast_le m (t 1)
  refine (hbound.trans hidx).trans ?_
  have hR : (1 : ℝ) ≤ (r : ℝ) / L := (le_div_iff₀ hLr).2
    (by simpa only [one_mul] using (show (L : ℝ) ≤ r by exact_mod_cast hr))
  have hceil : 4 * (r : ℝ) / L ≤ (⌈4 * (r : ℝ) / L⌉₊ : ℝ) := Nat.le_ceil _
  unfold spinAuxSide
  push_cast
  linarith only [hR, hceil, show 4 * (r : ℝ) / L = 4 * ((r : ℝ) / L) by ring]

end SigmaModel.SpinContraction
