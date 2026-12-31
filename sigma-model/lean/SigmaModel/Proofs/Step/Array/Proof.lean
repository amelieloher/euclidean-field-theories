module

public import SigmaModel.Proofs.Step.Array.Bounds
import SigmaModel.Proofs.Obs.TorusStep.Distance
import SigmaModel.Proofs.Exp.PolynomialTerms.Load
import SigmaModel.Proofs.Lift.FlatCost.PolySupport

/-!
# PredictionArray (l.step.spatial, L1776–L1794)

On displacements at most one side use third differences. For larger
displacements use the row bounds and the power of the displacement weight.
-/

public section

namespace SigmaModel.PredictionArray

open ObsTorus

private noncomputable def nearConstant (c : ℝ) : ℝ := 3 ^ 8 * Real.exp c

private theorem nearConstant_pos (c : ℝ) : 0 < nearConstant c := by
  unfold nearConstant
  positivity

private theorem near_weight (m : ℕ) (hm : m ≤ 8) {c σ t : ℝ}
    (hσ : 0 ≤ σ) (hσc : σ ≤ c / 2) (ht : 0 ≤ t) (ht' : t ≤ 2) :
    radialWeight m σ t ≤ nearConstant c := by
  unfold nearConstant
  calc
    _ ≤ radialWeight m σ 2 := radialWeight_mono m hσ ht ht'
    _ ≤ _ := by
      unfold radialWeight
      norm_num
      exact mul_le_mul
        ((pow_le_pow_right₀ (show 1 ≤ (3 : ℝ) by norm_num) hm).trans_eq (by norm_num))
        (Real.exp_le_exp.mpr (by linarith)) (Real.exp_nonneg _) (by positivity)

private theorem small_remainder (p : Seminorm ℝ (Lattice → ℝ))
    (g : StepGrid) (P : Lattice → Lattice → ℝ) (o r : Lattice)
    {m : ℕ} (hm : 3 ≤ m) (hm' : m ≤ 8) {c σ D ℓ : ℝ}
    (hσ : 0 ≤ σ) (hσc : σ ≤ c / 2) (hD : 0 ≤ D) (hℓ : 1 ≤ ℓ)
    (hrow : ∀ ds : List (Fin 2), ds.length ≤ 3 → ∀ x,
      p (row g P o ds x) ≤ D * radialWeight m σ (euclNorm (x - o) / ℓ) / ℓ ^ ds.length)
    (hr : euclNorm r ≤ ℓ) :
    p (remainder g P o r) ≤ 8 * nearConstant c * D * radialWeight m σ (euclNorm r) / ℓ ^ 3 := by
  have hLp : 0 < ℓ := by linarith
  let N := stepNorm r
  have hN : (N : ℝ) ≤ 2 * euclNorm r := ExpPolynomialTerms.norm_le_two_eucl r
  have hthird (ds : List (Fin 2)) (hd : ds.length = 3) (x : Lattice) (hx : stepNorm x ≤ N) :
      p (latticeDiff ds (remainder g P o) x) ≤ D * nearConstant c / ℓ ^ 3 := by
    have he : latticeDiff ds (remainder g P o) x = row g P o ds (o + x) := by
      funext z
      exact remainder_third g P o x ds hd z
    have h := hrow ds (by omega) (o + x)
    rw [hd, show o + x - o = x by abel] at h
    have hdist := (ObsLoads.euclNorm_le_stepNorm x).trans
      ((show (stepNorm x : ℝ) ≤ N by exact_mod_cast hx).trans hN)
    have htwo : euclNorm x / ℓ ≤ 2 := (div_le_iff₀ hLp).mpr (by linarith)
    have hb := near_weight m hm' hσ hσc (div_nonneg (euclNorm_nonneg _) hLp.le) htwo
    rw [he]
    exact h.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb hD) (by positivity))
  have hR := cubic_remainder p (remainder g P o) N (D * nearConstant c / ℓ ^ 3)
    (remainder_zero g P o) hthird r le_rfl
  have hc : (N : ℝ) ^ 3 ≤ 8 * radialWeight m σ (euclNorm r) := calc
    _ ≤ (2 * euclNorm r) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hN _
    _ = 8 * euclNorm r ^ 3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (radialWeight_cube m hm hσ (euclNorm_nonneg _)) (by norm_num)
  calc
    _ ≤ (N : ℝ) ^ 3 * (D * nearConstant c / ℓ ^ 3) := hR
    _ ≤ (8 * radialWeight m σ (euclNorm r)) * (D * nearConstant c / ℓ ^ 3) :=
      mul_le_mul_of_nonneg_right hc (by unfold nearConstant; positivity)
    _ = _ := by ring

private theorem large_remainder (p : Seminorm ℝ (Lattice → ℝ))
    (g : StepGrid) (P : Lattice → Lattice → ℝ) (o r : Lattice)
    {m : ℕ} (hm : 3 ≤ m) (hm' : m ≤ 8) {σ D ℓ : ℝ}
    (hσ : 0 ≤ σ) (hD : 0 ≤ D) (hℓ : 1 ≤ ℓ)
    (hrow : ∀ ds : List (Fin 2), ds.length ≤ 3 → ∀ x,
      p (row g P o ds x) ≤ D * radialWeight m σ (euclNorm (x - o) / ℓ) / ℓ ^ ds.length)
    (hl : p (predLinear g P o r) ≤ 4 * D * (euclNorm r / ℓ))
    (hq : p (predQuadratic g P o r) ≤ 3 * D * (euclNorm r / ℓ) ^ 2)
    (hr : ℓ ≤ euclNorm r) :
    p (remainder g P o r) ≤ 264 * D * radialWeight m σ (euclNorm r) / ℓ ^ 3 := by
  have hLp : 0 < ℓ := by linarith
  let R := euclNorm r
  let W := radialWeight m σ R / ℓ ^ 3
  have h1 : 1 ≤ R / ℓ := (le_div_iff₀ hLp).mpr (by simpa [R] using hr)
  have hcube : (R / ℓ) ^ 3 ≤ W := by
    rw [div_pow]
    exact div_le_div_of_nonneg_right (radialWeight_cube m hm hσ (euclNorm_nonneg r)) (by positivity)
  have hone : 1 ≤ W := (one_le_pow₀ h1).trans hcube
  have hlin : R / ℓ ≤ W := (show R / ℓ ≤ (R / ℓ) ^ 3 by
    simpa only [pow_one] using pow_le_pow_right₀ h1 (by norm_num : 1 ≤ 3)).trans hcube
  have hquad : (R / ℓ) ^ 2 ≤ W :=
    (pow_le_pow_right₀ h1 (by norm_num : 2 ≤ 3)).trans hcube
  have hP₀ : p (row g P o [] o) ≤ D := by
    simpa [radialWeight, euclNorm] using hrow [] (by simp) o
  have hP₁ : p (row g P o [] (o + r)) ≤ D * (256 * W) := by
    have h := hrow [] (by simp) (o + r)
    simp only [List.length_nil, pow_zero, div_one, add_sub_cancel_left] at h
    have hlarge : radialWeight m σ (R / ℓ) ≤ 256 * W := by
      simpa [W, R, mul_div_assoc] using radialWeight_large m hm hm' hσ hℓ hr
    exact h.trans (mul_le_mul_of_nonneg_left hlarge hD)
  have he : remainder g P o r =
      row g P o [] (o + r) - row g P o [] o - predLinear g P o r - predQuadratic g P o r := by
    rfl
  rw [he]
  calc
    _ ≤ p (row g P o [] (o + r) - row g P o [] o - predLinear g P o r) +
        p (predQuadratic g P o r) := map_sub_le_add _ _ _
    _ ≤ p (row g P o [] (o + r) - row g P o [] o) + p (predLinear g P o r) +
        p (predQuadratic g P o r) := add_le_add (map_sub_le_add _ _ _) le_rfl
    _ ≤ p (row g P o [] (o + r)) + p (row g P o [] o) + p (predLinear g P o r) +
        p (predQuadratic g P o r) := add_le_add (add_le_add (map_sub_le_add _ _ _) le_rfl) le_rfl
    _ ≤ D * (256 * W) + D + 4 * D * (R / ℓ) + 3 * D * (R / ℓ) ^ 2 :=
      add_le_add (add_le_add (add_le_add hP₁ hP₀) hl) hq
    _ ≤ D * (256 * W) + D * W + 4 * D * W + 3 * D * W := by
      gcongr
      exact le_mul_of_one_le_right hD hone
    _ = _ := by dsimp [W, R]; ring

private theorem estimate (p : Seminorm ℝ (Lattice → ℝ))
    (g : StepGrid) (P : Lattice → Lattice → ℝ) (o r : Lattice)
    {m : ℕ} (hm : 3 ≤ m) (hm' : m ≤ 8) {c σ D ℓ : ℝ}
    (hσ : 0 ≤ σ) (hσc : σ ≤ c / 2) (hD : 0 ≤ D) (hℓ : 1 ≤ ℓ)
    (hrow : ∀ ds : List (Fin 2), ds.length ≤ 3 → ∀ x,
      p (row g P o ds x) ≤ D * radialWeight m σ (euclNorm (x - o) / ℓ) / ℓ ^ ds.length) :
    let K := (264 + 8 * nearConstant c) * D
    p (predLinear g P o r) ≤ K * (euclNorm r / ℓ) ∧
    p (predQuadratic g P o r) ≤ K * (euclNorm r / ℓ) ^ 2 ∧
    p (remainder g P o r) ≤ K * radialWeight m σ (euclNorm r) / ℓ ^ 3 := by
  dsimp only
  have hanchor (ds : List (Fin 2)) (hd : ds.length ≤ 3) :
      p (row g P o ds o) ≤ D / ℓ ^ ds.length := by
    simpa [radialWeight, euclNorm] using hrow ds hd o
  have hl := linear_bound p g P o r hD hℓ hanchor
  have hq := quadratic_bound p g P o r hanchor
  have he := nearConstant_pos c
  have hK (A : ℝ) (hA : A ≤ 264 + 8 * nearConstant c) :
      A * D ≤ (264 + 8 * nearConstant c) * D := mul_le_mul_of_nonneg_right hA hD
  have hLp : 0 < ℓ := by linarith
  have hR : 0 ≤ euclNorm r / ℓ := div_nonneg (euclNorm_nonneg _) hLp.le
  refine ⟨hl.trans (mul_le_mul_of_nonneg_right (hK 4 (by linarith)) hR),
    hq.trans (mul_le_mul_of_nonneg_right (hK 3 (by linarith)) (sq_nonneg _)), ?_⟩
  by_cases hr : euclNorm r ≤ ℓ
  · apply (small_remainder p g P o r hm hm' hσ hσc hD hℓ hrow hr).trans
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hK _ (by linarith))
        (radialWeight_nonneg _ _ (euclNorm_nonneg _))) (by positivity)
  · apply (large_remainder p g P o r hm hm' hσ hD hℓ hrow hl hq (le_of_not_ge hr)).trans
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hK _ (by linarith))
        (radialWeight_nonneg _ _ (euclNorm_nonneg _))) (by positivity)

end SigmaModel.PredictionArray

namespace SigmaModel

open PredictionArray ObsTorus

theorem PredictionArray.proof : PredictionArray.Stmt := by
  intro c B hc hB
  let D := rowConstant c * B
  have hD : 0 < D := mul_pos (rowConstant_pos hc) hB
  refine ⟨c / 2, (264 + 8 * nearConstant c) * D, by positivity,
    mul_pos (by linarith [nearConstant_pos c]) hD, ?_⟩
  intro g hg P hrow w hw o r S
  have hℓ : (1 : ℝ) ≤ g.side := by exact_mod_cast hg.side_pos
  obtain ⟨m, σ, hm, hm', hσ, hσc, hw'⟩ :
      ∃ (m : ℕ) (σ : ℝ), 3 ≤ m ∧ m ≤ 8 ∧ 0 ≤ σ ∧ σ ≤ c / 2 ∧
        w = fun z => radialWeight m σ (euclNorm z) := by
    rcases hw with hw | ⟨σ, hσ, hσc, hw⟩
    · exact ⟨8, 0, by norm_num, by norm_num, le_rfl, by positivity,
        by rw [hw]; funext z; simp [radialWeight]⟩
    · refine ⟨3, σ, by norm_num, by norm_num, hσ.le, hσc, ?_⟩
      rw [hw]
      funext z
      rw [polyWeight, ← LiftFlat.euclNorm_displacement, LocSiteSums.toLattice_toPlane]
      rfl
  subst w
  let w := fun z => radialWeight m σ (euclNorm z)
  let p := finiteBudget S w (fun z _ => radialWeight_nonneg _ _ (euclNorm_nonneg z))
  have hp (ds : List (Fin 2)) (hd : ds.length ≤ 3) (x : Lattice) :
      p (row g P o ds x) ≤ D * radialWeight m σ (euclNorm (x - o) / g.side) /
        (g.side : ℝ) ^ ds.length :=
    translated_row hg hc hσ hσc hm' P hrow ds hd o x S
  exact estimate p g P o r hm hm' hσ hσc hD.le hℓ hp

end SigmaModel
