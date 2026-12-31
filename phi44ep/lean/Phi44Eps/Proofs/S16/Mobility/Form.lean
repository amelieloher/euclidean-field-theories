module

public import Phi44Eps.Statements.S16.Mobility
import Phi44Eps.Proofs.S16.Mobility.Kernel
import Phi44Eps.Proofs.S16.Laws.Matrices
import Phi44Eps.Proofs.S16.Windows.Bounds

/-!
# Lemma 16.1(i): the quadratic forms of the mobility

Paper `paper/phi44eps.tex`, lines 6049 and 6062. For `2s₀ ≤ s` the whole mixture up to `t = s` gives `Σ_s ≥ (1 - (s₀/s)^α) K_s ≥ ½ K_s`, because `K_t ≥ K_s` for `t ≤ s`; the paper takes only the part
up to `2s₀`. With `D_{s,R} ≤ d_s K_s` (e.obs.elem) this is the third bound.
-/

public section

open scoped ENNReal Matrix MatrixOrder

namespace Phi44Eps.Proofs

namespace Mobility

variable {M : ObsModel}

/-- `K_s ≤ 2Σ_s` as quadratic forms, for `s ≥ 2s₀`. -/
theorem smoothMatrix_le_two_mobility (hM : M.IsAdmissible) {s : ℝ} (hs : 2 * M.s₀ ≤ s) : smoothMatrix M.N s ≤ (2 : ℝ) • M.mobility (.ofReal s) := by
  have h0 := hM.s₀_pos
  have hs0 : 0 < s := by linarith
  have hθ := ObsLaws.θ_pos hM
  have hα : 1 ≤ M.α := by
    change 1 ≤ (3 + M.ε) / 2
    linarith [hM.ε_nonneg]
  have hq : (M.s₀ / s) ^ M.α ≤ 1 / 2 := by
    have h1 : M.s₀ / s ≤ 1 / 2 := by
      rw [div_le_iff₀ hs0]
      linarith
    exact (Real.rpow_le_rpow_of_exponent_ge (div_pos h0 hs0) (h1.trans (by norm_num)) hα).trans (by rwa [Real.rpow_one])
  have h1 : (M.θ - M.d s) • smoothMatrix M.N s ≤ M.window M.s₀ (.ofReal s) := sub_smul_smoothMatrix_le_window hM.ε_nonneg hM.ε_le h0 (by linarith)
  have h2 := ((Matrix.le_iff.1 h1).smul (inv_nonneg.2 hθ.le)).smul (zero_le_two (α := ℝ))
  have h3 := h2.add ((smoothMatrix_posSemidef (N := M.N) s).smul (show (0 : ℝ) ≤ 1 - 2 * (M.s₀ / s) ^ M.α by linarith))
  rw [Matrix.le_iff]
  convert h3 using 1
  rw [d_eq h0 hs0, ObsModel.mobility]
  ext x y
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp
  ring

end Mobility

/-- **Lemma 16.1(i), quadratic forms** (`l.obs.mob`, line 6049). -/
theorem obsMobilityForm : ObsMobility.partForm.Stmt := by
  intro M hM s R hs hR
  have h0 := hM.s₀_pos
  have hs0 : 0 < s := by linarith
  have hlt : ENNReal.ofReal M.s₀ < ENNReal.ofReal s := (ENNReal.ofReal_lt_ofReal_iff hs0).2 (by linarith)
  have hK := Mobility.smoothMatrix_le_two_mobility hM hs
  have hd : 0 ≤ M.d s := Mobility.cutMass_nonneg (by linarith [hM.ε_le]) hs0
  refine ⟨hK, ?_, (obsWindowBounds M hM M.s₀ s R h0 (by linarith) hR).2.1.trans ?_⟩
  · have h := (Matrix.le_iff.1 (Mobility.mobility_mono hM hlt hR)).smul (zero_le_two (α := ℝ))
    rwa [smul_sub, ← Matrix.le_iff] at h
  · have h := (Matrix.le_iff.1 hK).smul hd
    rwa [smul_sub, smul_smul, mul_comm (M.d s), ← Matrix.le_iff] at h

end Phi44Eps.Proofs
