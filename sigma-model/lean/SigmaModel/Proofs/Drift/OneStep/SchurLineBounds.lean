module

public import SigmaModel.Proofs.Drift.Ward.Fold
public import SigmaModel.Proofs.Drift.OneStep.QuarticDifferenceInput
import SigmaModel.Proofs.Drift.OneStep.SquareCorrections
public import SigmaModel.Proofs.Drift.OneStep.SchurLineEntry
public import SigmaModel.Proofs.Drift.OneStep.FoldPrediction
public import SigmaModel.Proofs.Drift.MapRegularity.ScalarLineAssembly
import SigmaModel.Proofs.Drift.MapFolding.SummableSchur
import SigmaModel.Proofs.Obs.Fold.SquareAverage
import SigmaModel.Proofs.Drift.Schur.Input

/-!
# Uniform scalar Schur jets along an affine segment

L2310–2340 and L2412. The common output kernel decay on the
finite inverse line gives uniform bounds for its plane derivatives.
-/

public section

open Filter Set
open scoped ENNReal Topology Matrix

namespace SigmaModel.DriftMapOneStepBounds

open DriftMapRegularity DriftWard FreeStep

/-- Finite Schur kernel for the two compatible squares. -/
@[expose] noncomputable def squareSchur (φ : ℝ → ℝ) (L s : ℕ) [NeZero L]
    (κ : Lattice → ℝ) : Matrix (Site (s + 3) (s + 3)) (Site (s + 3) (s + 3)) ℝ :=
  let P := Periods.square (L * (s + 3)) (L * (s + 3))
  let V := squarePeriods s
  let Q := driftAverageMatrix (ordinaryGrid φ L) P V
  1 - Q * (Matrix.of (foldKernel P.lift P.proj (convKer κ)) + Qᵀ * Q)⁻¹ * Qᵀ

/-- Uniform derivatives of a scalar Schur line with the plane input budget. -/
theorem square_schur_line_bounds (φ : ℝ → ℝ) (hφ : IsBump φ) (F : FormClass) :
    ∃ c h₀ : ℝ, 0 < c ∧ 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ →
      ∃ ε : ℝ, 0 < ε ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∃ M : ℝ, 0 < M ∧
      ∀ κ κ' : Lattice → ℝ, IsDriftScalar F (h / 2) ε κ → IsDriftScalar F (h / 2) ε κ' →
        Summable (fun x => |κ x| * Real.exp (h * latticeSize x)) →
        Summable (fun x => |κ' x| * Real.exp (h * latticeSize x)) →
        ∃ r : ℝ, 0 < r ∧ ∀ s u, u ∈ Set.Ioo (-r) (1+r) →
          let V := squarePeriods s
          let S (t : ℝ) := squareSchur φ L s (scalarMix κ κ' t)
          (∀ x y, ContDiffAt ℝ 3 (fun t => S t x y) u) ∧
          ∀ j : ℕ, 0 < j → j ≤ 3 → ∀ x y,
            |iteratedDeriv j (fun t => S t x y) u| ≤
              M * Real.exp (-c * V.dist x y) * (driftStripNorm (κ' - κ) h).toReal ^ j := by
  obtain ⟨a, h₀, ha, hh₀, _, setup⟩ := scalar_parameters φ hφ F
  refine ⟨a / 4, 2 * h₀, by positivity, by positivity, fun h hh hsmall => ?_⟩
  obtain ⟨ε, R, hε, hR, L₁, setup⟩ := setup (h / 2) (half_pos hh) (by linarith)
  obtain ⟨n, hn⟩ := exists_nat_ge (8 * a / h)
  refine ⟨ε / 2, half_pos hε, max L₁ n, fun L _ hL => ?_⟩
  obtain ⟨Ag, hg, hsetup⟩ := setup L ((le_max_left _ _).trans hL)
  let g := ordinaryGrid φ L
  have hLpos : 0 < (L : ℝ) := by exact_mod_cast NeZero.pos L
  have hscale : a / (g.side : ℝ) ≤ (h / 2) / 4 := by
    change a / (L : ℝ) ≤ (h / 2) / 4
    have ht : 8 * a / h ≤ (L : ℝ) := hn.trans
      (by exact_mod_cast (le_max_right _ _).trans hL)
    rw [div_le_iff₀ hLpos]
    have ht' := (div_le_iff₀ hh).mp ht
    linarith
  obtain ⟨M, hM, hLine⟩ := scalar_line_assembly (d := 1) hg (half_pos hh) hε ha
    (show 0 ≤ R * (L : ℝ)^2 by positivity) hscale hsetup (by decide) 3
  let D := max 1 (foldFactor 1 (h / 2 / 2))
  refine ⟨M * D ^ 3, by have : 1 ≤ D := le_max_left _ _; positivity, ?_⟩
  intro κ κ' hκ hκ' hs hs'
  obtain ⟨r, hr, _, hLine⟩ := hLine κ κ' hκ hκ'
  refine ⟨r, hr, fun s u hu => ?_⟩
  let P := Periods.square (L * (s + 3)) (L * (s + 3))
  let V := squarePeriods s
  let Q := driftAverageMatrix g P V
  let A : DriftTensors 1 Lattice := ⟨convKer κ, 0, 0⟩
  let A' : DriftTensors 1 Lattice := ⟨convKer κ', 0, 0⟩
  let AΔ : DriftTensors 1 Lattice := ⟨convKer (κ' - κ), 0, 0⟩
  let E := (driftStripNorm (κ' - κ) h).toReal
  have he := even_of_turn (fun x => (hκ.2.2.1 x).1)
  have he' := even_of_turn (fun x => (hκ'.2.2.1 x).1)
  have hW := DriftSchur.weighted_sub hs' hs
  have hEven : ∀ x, (κ' - κ) (-x) = (κ' - κ) x :=
    fun x => congrArg₂ (· - ·) (he' x) (he x)
  have hE := DriftSchur.stripNorm_finite hh hW hEven
  have hK : (AΔ.fold P).entry 2 = (A'.fold P).entry 2 - (A.fold P).entry 2 := by
    have hf := fold_conv_sub P (scalar_abs_summable (by positivity) hκ')
      (scalar_abs_summable (by positivity) hκ)
    funext I w
    simp only [A, A', AΔ, DriftTensors.fold, DriftTensors.entry, hf, Pi.sub_apply, sub_mul]
  have hD : driftTensorNorm P.dist (h / 2 / 4) ((A.fold P).entry 2 - (A'.fold P).entry 2) ≤
      ENNReal.ofReal (foldFactor 1 (h / 2 / 2) * E) := by
    -- Apply the fold estimate at a smaller input width.
    have hW' : Summable (fun x => |(κ' - κ) x| * Real.exp (h / 2 * latticeSize x)) :=
      hW.of_nonneg_of_le (fun _ => by positivity) fun x => mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith)
          (Finset.sum_nonneg fun _ _ => abs_nonneg _))) (abs_nonneg _)
    have hSmall := fold_two_bound P AΔ (half_pos hh) rfl hW' hEven
    have hMono : driftStripNorm (κ' - κ) (h / 2) ≤ driftStripNorm (κ' - κ) h :=
      iSup₂_le fun p hp => le_iSup₂_of_le p (fun i => (hp i).trans_le (by linarith)) le_rfl
    rw [tensorNorm_sub_comm, ← hK, ENNReal.ofReal_mul (foldFactor_nonneg _ _),
      ENNReal.ofReal_toReal hE]
    exact hSmall.trans (mul_le_mul_of_nonneg_left hMono zero_le)
  -- The smaller fold rate determines the final constant.
  let δ' := foldFactor 1 (h / 2 / 2) * E
  have hδ' : 0 ≤ δ' := mul_nonneg (foldFactor_nonneg _ _) ENNReal.toReal_nonneg
  have hPV : P.IsCoarse g V := ObsFold.square_coarse φ L (s+3)
  obtain ⟨_, hSmooth, _, hBounds, _⟩ :=
    hLine P V hPV (A.fold P) (A'.fold P) rfl rfl δ' hδ' hD u hu
  let C (t : ℝ) := (Matrix.of ((A.fold P).mix (A'.fold P) t).K + Qᵀ * Q)⁻¹
  have hEq (t : ℝ) :
      squareSchur φ L s (scalarMix κ κ' t) = 1 - Q * C t * Qᵀ := by
    have hK' : ((A.fold P).mix (A'.fold P) t).K =
        foldKernel P.lift P.proj (convKer (scalarMix κ κ' t)) := by
      funext x y
      exact (fold_conv_mix P κ κ' (scalar_abs_summable (by positivity) hκ)
        (scalar_abs_summable (by positivity) hκ') t x y).symm
    simp only [squareSchur, C, P, V, g, Q, hK']
  simp_rw [hEq]
  constructor
  · intro x y
    rw [show (fun t => (1 - Q * C t * Qᵀ : Matrix _ _ ℝ) x y) =
      fun t => (1 : Matrix _ _ ℝ) x y - ∑ z, ∑ w, Q x w * C t w z * Q y z by
        funext t; simp [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]]
    exact contDiffAt_const.sub (ContDiffAt.sum fun z _ =>
      ContDiffAt.sum fun w _ => ((contDiffAt_const.mul (hSmooth w z)).mul contDiffAt_const))
  · intro j hj hj' x y
    have hb := schur_line_entry_bound hg P V hPV C u 3 j hj' hj (a/4) M δ' (by linarith)
      hδ' hSmooth (hBounds j hj') x y
    refine hb.trans ?_
    have hD₀ : foldFactor 1 (h / 2 / 2) ≤ D := le_max_right _ _
    have hD₁ : 1 ≤ D := le_max_left _ _
    have hD₂ : foldFactor 1 (h / 2 / 2) ^ j ≤ D ^ 3 :=
      (pow_le_pow_left₀ (foldFactor_nonneg _ _) hD₀ j).trans (pow_le_pow_right₀ hD₁ hj')
    dsimp only [δ']
    rw [mul_pow]
    calc
      _ = M * foldFactor 1 (h / 2 / 2) ^ j * Real.exp (-(a / 4) * V.dist x y) * E ^ j := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hD₂ (by linarith)) (Real.exp_nonneg _))
        (pow_nonneg ENNReal.toReal_nonneg _)

end SigmaModel.DriftMapOneStepBounds
