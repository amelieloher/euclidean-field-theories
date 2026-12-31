module

public import SigmaModel.Proofs.Exp.WeightLaw.Windows
public import SigmaModel.Proofs.Exp.WeightLaw.CompactJets
public import SigmaModel.Proofs.Bg.Gauss.Jets.Basic
public import SigmaModel.Proofs.Count.WindowJets.Jets

/-! # Uniform inverse and log-determinant jet differences on a spectral class (L7073). -/

public section

namespace SigmaModel.WeightLaw

open Matrix Bg
open scoped Matrix Matrix.Norms.Elementwise

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
private theorem spectral_posDef (A : Matrix ι ι ℝ) {γ : ℝ} (hγ : 0 < γ)
    (hA : (A - γ • 1).PosSemidef) : A.PosDef := by
  have h := (Matrix.PosDef.one (R := ℝ) (n := ι)).smul hγ
  convert h.add_posSemidef hA using 1
  abel

private theorem spectral_convex (γ B : ℝ) :
    Convex ℝ (Metric.closedBall (0 : Matrix ι ι ℝ) B ∩
      {A | (A - γ • (1 : Matrix ι ι ℝ)).PosSemidef}) := by
  let S : Set (Matrix ι ι ℝ) := {A | (A - γ • (1 : Matrix ι ι ℝ)).PosSemidef}
  have hS : Convex ℝ S := by
    intro A hA B hB a b ha hb hab
    have h₁ : (A - γ • (1 : Matrix ι ι ℝ)).PosSemidef := hA
    have h₂ : (B - γ • (1 : Matrix ι ι ℝ)).PosSemidef := hB
    have he : a • A + b • B - γ • (1 : Matrix ι ι ℝ) =
        a • (A - γ • (1 : Matrix ι ι ℝ)) + b • (B - γ • (1 : Matrix ι ι ℝ)) := by
      rw [smul_sub, smul_sub, smul_smul, smul_smul]
      have h : a*γ+b*γ = γ := by rw [← add_mul, hab, one_mul]
      calc
        _ = a • A + b • B - (a*γ+b*γ) • (1 : Matrix ι ι ℝ) := by rw [h]
        _ = _ := by rw [add_smul]; abel
    change (a • A + b • B - γ • (1 : Matrix ι ι ℝ)).PosSemidef
    rw [he]
    exact (h₁.smul ha).add (h₂.smul hb)
  exact (convex_closedBall _ _).inter hS

/-- The inverse and log determinant are uniformly continuous in the finite jets of a
smooth matrix curve, on a closed bounded class with positive coercivity. -/
theorem spectral_matrix_jet_difference (r : ℕ) (γ B J : ℝ)
    (hγ : 0 < γ) (hJ : 0 ≤ J) :
    ∃ K : ℝ, 0 < K ∧ ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (G G' : E → Matrix ι ι ℝ) (x : E) (t : ℝ), 0 ≤ t →
      ContDiffAt ℝ r G x → ContDiffAt ℝ r G' x →
      ‖G x‖ ≤ B → ‖G' x‖ ≤ B →
      (G x - γ • 1).PosSemidef → (G' x - γ • 1).PosSemidef →
      jetNorm r (fun z => G z - G x) x ≤ J →
      jetNorm r (fun z => G' z - G' x) x ≤ J →
      jetNorm r (fun z => G z - G' z) x ≤ t →
      jetNorm r (fun z => (G z)⁻¹ - (G' z)⁻¹) x ≤ K*t ∧
        jetNorm r (fun z => Real.log (G z).det - Real.log (G' z).det) x ≤ K*t := by
  let S : Set (Matrix ι ι ℝ) := Metric.closedBall 0 B ∩
    {A | (A - γ • (1 : Matrix ι ι ℝ)).PosSemidef}
  have hS : IsCompact S := (isCompact_closedBall _ _).inter_right
    (isClosed_posSemidef.preimage (continuous_id.sub continuous_const))
  have hconv : Convex ℝ S := spectral_convex γ B
  have hdet : IsOpen {A : Matrix ι ι ℝ | 0 < A.det} :=
    isOpen_lt continuous_const (continuous_id.matrix_det)
  obtain ⟨hi,hl⟩ := CountContinuityWindowJets.proof ι
  have hInv (A : Matrix ι ι ℝ) (hA : A ∈ S) : ContDiffAt ℝ (r+1 : ℕ) Inv.inv A :=
    (hi.contDiffAt (hdet.mem_nhds (spectral_posDef A hγ hA.2).det_pos)).of_le (by simp)
  have hLog (A : Matrix ι ι ℝ) (hA : A ∈ S) :
      ContDiffAt ℝ (r+1 : ℕ) (fun A : Matrix ι ι ℝ => Real.log A.det) A :=
    (hl.contDiffAt (hdet.mem_nhds (spectral_posDef A hγ hA.2).det_pos)).of_le (by simp)
  obtain ⟨K₁,hK₁,h₁⟩ := compact_comp_difference r S hS Inv.inv hInv
  obtain ⟨K₂,hK₂,h₂⟩ := compact_comp_difference r S hS _ hLog
  let K := max K₁ K₂ * (1+2*J)^r
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  intro E _ _ G G' x t ht hG hG' hBG hBG' hPG hPG' hJG hJG' hDiff
  have hG₀ : G x ∈ S := ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hBG,hPG⟩
  have hG₁ : G' x ∈ S := ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hBG',hPG'⟩
  have hseg := hconv.segment_subset hG₀ hG₁
  have hJ' : 1 + jetNorm r (fun z => G z - G x) x +
      jetNorm r (fun z => G' z - G' x) x ≤ 1+2*J := by linarith
  have hJ₀ : 0 ≤ 1 + jetNorm r (fun z => G z - G x) x +
      jetNorm r (fun z => G' z - G' x) x := by
    linarith [JetNormNonneg.proof r (fun z => G z-G x) x,
      JetNormNonneg.proof r (fun z => G' z-G' x) x]
  have hpow := pow_le_pow_left₀ hJ₀ hJ' r
  have hDiff₀ := JetNormNonneg.proof r (fun z => G z-G' z) x
  constructor
  · refine (h₁ G G' x hG hG' hseg).trans ?_
    dsimp [K]
    exact mul_le_mul (mul_le_mul (le_max_left _ _) hpow (by positivity)
      (hK₁.le.trans (le_max_left _ _))) hDiff hDiff₀ (by positivity)
  · refine (h₂ G G' x hG hG' hseg).trans ?_
    dsimp [K]
    exact mul_le_mul (mul_le_mul (le_max_right _ _) hpow (by positivity)
      (hK₂.le.trans (le_max_right _ _))) hDiff hDiff₀ (by positivity)

end SigmaModel.WeightLaw
