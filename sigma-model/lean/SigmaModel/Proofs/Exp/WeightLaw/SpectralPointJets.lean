module

public import SigmaModel.Proofs.Exp.WeightLaw.MatrixPointJets
public import SigmaModel.Proofs.Exp.WeightLaw.MatrixJets
public import SigmaModel.Proofs.Exp.TransferBound.Budget
public import SigmaModel.Proofs.Bg.Gauss.Charts.MatrixLogDet

/-! # Uniform pointwise jets for the inverse and log determinant (L7085–L7092). -/

public section

namespace SigmaModel.WeightLaw

open LiftFlatScore Matrix Bg DensityTransferBound
local notation "PointJet" => LiftFlatScore.JetAt
open scoped Matrix Matrix.Norms.Elementwise

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Entrywise bounds on two spectral matrix curves and their difference imply uniform
bounds on inverse-entry and log-determinant jets and their differences. -/
theorem spectral_entry_jets (r : ℕ) (γ B : ℝ) (hγ : 0 < γ) (hB : 0 ≤ B) :
    ∃ K : ℝ, 0 < K ∧ ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (G G' : E → Matrix ι ι ℝ) (x : E) (t : ℝ), 0 ≤ t →
      (G x-γ • 1).PosSemidef → (G' x-γ • 1).PosSemidef →
      (∀ i j, PointJet r (fun z => G z i j) x B) →
      (∀ i j, PointJet r (fun z => G' z i j) x B) →
      (∀ i j, PointJet r (fun z => G z i j-G' z i j) x t) →
      (∀ i j, PointJet r (fun z => (G z)⁻¹ i j) x K ∧
        PointJet r (fun z => (G' z)⁻¹ i j) x K ∧
        PointJet r (fun z => (G z)⁻¹ i j-(G' z)⁻¹ i j) x (K*t)) ∧
      PointJet r (fun z => Real.log (G z).det) x K ∧
      PointJet r (fun z => Real.log (G' z).det) x K ∧
      PointJet r (fun z => Real.log (G z).det-Real.log (G' z).det) x (K*t) := by
  let N := (Fintype.card ι : ℝ)*Fintype.card ι
  have hN : 0 ≤ N := by dsimp [N]; positivity
  let J := Real.exp 1 * (2*N*B)
  obtain ⟨D,hD,hDiff⟩ := spectral_matrix_jet_difference (ι := ι) r γ (N*B) J hγ
    (by dsimp [J]; positivity)
  obtain ⟨D',p,hD',hOne⟩ := JetNormMatrixLogDet.proof r
  let Q := D'*(1+(Fintype.card ι : ℝ)+(r+1:ℝ)*B+γ⁻¹)^p
  let K := 1+r.factorial*Q+r.factorial*D*(Real.exp 1*N)
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  intro E _ _ G G' x t ht hP hP' hG hG' hnear
  have hF : PointJet r G x (N*B) := matrix_pointJet hB G hG
  have hF' : PointJet r G' x (N*B) := matrix_pointJet hB G' hG'
  have hFdiff : PointJet r (fun z => G z-G' z) x (N*t) :=
    matrix_pointJet ht _ hnear
  have hval {f : E → Matrix ι ι ℝ} (hf : PointJet r f x (N*B)) : ‖f x‖ ≤ N*B := by
    simpa only [norm_iteratedFDeriv_zero] using hf.norm_le 0 (Nat.zero_le r)
  have hcent {f : E → Matrix ι ι ℝ} (hf : PointJet r f x (N*B)) :
      jetNorm r (fun z => f z-f x) x ≤ J := by
    have hh := (hf.sub (LiftFlatScore.JetAt.const r (f x) x)).mono (show N*B+‖f x‖ ≤ 2*N*B by
      linarith [hval hf])
    exact Tools.jetAt_jetNorm_le hh
  have h := hDiff G G' x (Real.exp 1*(N*t)) (by positivity) hF.smooth hF'.smooth
    (hval hF) (hval hF') hP hP' (hcent hF) (hcent hF') (Tools.jetAt_jetNorm_le hFdiff)
  have hOneG := hOne G x γ ((r+1:ℝ)*B) hγ (by positivity) hP
    (fun i j => ⟨(hG i j).smooth, factorial_jet_le (hG i j)⟩)
  have hOneG' := hOne G' x γ ((r+1:ℝ)*B) hγ (by positivity) hP'
    (fun i j => ⟨(hG' i j).smooth, factorial_jet_le (hG' i j)⟩)
  have hMono {f : E → ℝ} (hf : ContDiffAt ℝ r f x) (hJ : jetNorm r f x ≤ Q) :
      PointJet r f x K :=
    (Tools.jetAt_of_jetNorm hf).mono ((mul_le_mul_of_nonneg_left hJ
      (by positivity)).trans (by
        dsimp [K]
        linarith [show 0 ≤ (r.factorial : ℝ)*D*(Real.exp 1*N) by positivity]))
  have hMono' : r.factorial * (D * (Real.exp 1 * (N*t))) ≤ K*t := by
    dsimp [K]
    nlinarith [mul_nonneg ht (show 0 ≤ 1+(r.factorial : ℝ)*Q by positivity)]
  have hSmooth : ContDiffAt ℝ r (fun z => (G z)⁻¹) x := by
    exact contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => (hOneG.1 i j).1
  have hSmooth' : ContDiffAt ℝ r (fun z => (G' z)⁻¹) x := by
    exact contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => (hOneG'.1 i j).1
  have hInv := (Tools.jetAt_of_jetNorm (hSmooth.sub hSmooth')).mono
    ((mul_le_mul_of_nonneg_left h.1 (by positivity)).trans hMono')
  refine ⟨fun i j => ⟨hMono (hOneG.1 i j).1 (hOneG.1 i j).2,
    hMono (hOneG'.1 i j).1 (hOneG'.1 i j).2, matrix_entry_pointJet hInv i j⟩,
    hMono hOneG.2.1 hOneG.2.2, hMono hOneG'.2.1 hOneG'.2.2, ?_⟩
  exact (Tools.jetAt_of_jetNorm (hOneG.2.1.sub hOneG'.2.1)).mono
    ((mul_le_mul_of_nonneg_left h.2 (by positivity)).trans hMono')

end SigmaModel.WeightLaw

