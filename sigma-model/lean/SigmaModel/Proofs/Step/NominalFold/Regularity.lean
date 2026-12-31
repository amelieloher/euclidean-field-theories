module

public import SigmaModel.Proofs.Step.NominalFold.Budget
public import SigmaModel.Proofs.Step.NominalFold.PolyBudget
public import SigmaModel.Proofs.Step.NominalFold.Scales
public import SigmaModel.Proofs.Step.NominalFold.ScaleInput
public import SigmaModel.Proofs.Step.NominalFold.Scalar
public import SigmaModel.Statements.Step.ContractAssembly
public import SigmaModel.Proofs.Obs.Covariance.Prediction
public import SigmaModel.Proofs.Step.FormalBounds.Assembly
public import SigmaModel.Proofs.Step.NominalFold.PolyInput
public import SigmaModel.Proofs.Step.NominalFold.EnergyInput

/-! NominalRegularityParts and NominalRegularity, L2070–L2095. -/

public section

namespace SigmaModel

open scoped Classical

namespace NominalFold

private theorem parts_uniform (hBounds : FormalBounds.Stmt) (hPrediction : Prediction.Stmt)
    (hI : StepIncrementBound.Stmt)
    (hS : LargeStep.Stmt) (n : ℕ) (Cl : StepClass) (s : ℝ)
    (hn : 3 ≤ n) (hCl : Cl.IsValid) (hs : 0 ≤ s) (C : ℝ) (hC : 0 < C)
    (hE : Uniformly n Cl fun _ _ X =>
      ∀ (𝕜 : Type) [RCLike 𝕜] (e v : Amb n) (hf : IsFrame e v),
        let R := X.restoration (⟨0, 0, 0⟩ : BulkPart 𝕜 n) hf
        R.energyRaw.IsLocal Periods.plane 8 X.u' ∧
          R.energyRaw.NormLe Periods.plane 8 X.M' X.u' s (C * X.u' ^ 2))
    (hP : Uniformly n Cl fun m K X =>
      ∀ (𝕜 : Type) [RCLike 𝕜] (e v : Amb n) (hf : IsFrame e v),
        let R := X.restoration (⟨0, 0, 0⟩ : BulkPart 𝕜 n) hf
        let P := R.polyRaw ((X.b : 𝕜) + (X.increment n : 𝕜))
        P.IsLocal Periods.plane 8 X.u' ∧
          P.NormLe Periods.plane 8 X.M' X.u' s (K * X.eps ^ 2 * X.big ^ m)) :
    Uniformly n Cl fun m K X =>
      ∀ (𝕜 : Type) [RCLike 𝕜] (D : BulkPart 𝕜 n) (e v : Amb n) (hf : IsFrame e v),
        let R := X.restoration D hf
        let poly := R.polyRaw ((X.b : 𝕜) + (X.increment n : 𝕜))
        let F := R.nominal (X.drop n : 𝕜) (X.increment n : 𝕜)
        let N := K * X.eps ^ 2 * X.big ^ m / 2
        0 < X.M' ∧
        ((F - poly).IsLocal Periods.plane 8 X.u' ∧
          (F - poly).NormLe Periods.plane 8 X.M' X.u' s N) ∧
        (poly.IsLocal Periods.plane 8 X.u' ∧
          poly.NormLe Periods.plane 8 X.M' X.u' s N) := by
  have hn₂ : 2 ≤ n := by omega
  have hSc := Uniformly.and hn₂ (scalar_coefficients hBounds hPrediction n Cl hCl)
    (hI n Cl hn hCl)
    (fun _ _ _ _ _ _ _ _ hkk h => h.trans hkk)
    (fun _ _ _ _ _ _ _ _ hkk h => h.trans hkk)
  have hSE := Uniformly.and hn₂ hSc hE
    (fun _ _ _ _ _ _ _ _ hkk h => ⟨h.1.trans hkk, h.2.trans hkk⟩)
    (fun _ _ _ _ _ _ _ _ _ h => h)
  have hAll := Uniformly.and hn₂ hSE hP
    (fun _ _ _ _ _ _ _ _ hkk h => ⟨⟨h.1.1.trans hkk, h.1.2.trans hkk⟩, h.2⟩)
    (by
      intro m m' K K' X hx hm hk hkk h 𝕜 _ e v hf
      obtain ⟨hl, hb⟩ := h 𝕜 e v hf
      exact ⟨hl, hb.mono_budget (growth_budget hx hm hk hkk)⟩)
  let J := Real.exp (2 * s) + 16 * C + 1
  have hJ : 1 ≤ J := by dsimp [J]; linarith [Real.exp_pos (2 * s)]
  refine Uniformly.step hS hn hAll id (fun m => m + 2) (fun _ _ => 1)
    (fun _ K => 2 * J * K) (fun _ K hK => by
      have hJK := one_le_mul_of_one_le_of_one_le hJ hK
      linarith only [hJK]) ?_
  intro m K X hK hL h 𝕜 _ D e v hf
  have hL' : X.IsLarge m 1 := by simpa using hL
  have hM : 0 < X.M' := by exact_mod_cast (zero_lt_one.trans_le hL'.range.2)
  obtain ⟨hscalar, hincr⟩ := h.1.1
  have henergy := h.1.2 𝕜 e v hf
  obtain ⟨hl, hb⟩ := nonpoly_budget hf D hs hC.le hK hM hL'.normal.big (u'_sq_bound hL')
    (drop_bound hL'.normal hscalar) hincr
    henergy
  have hp : let P := (X.restoration D hf).polyRaw ((X.b : 𝕜) + (X.increment n : 𝕜))
      P.IsLocal Periods.plane 8 X.u' ∧
        P.NormLe Periods.plane 8 X.M' X.u' s (K * X.eps ^ 2 * X.big ^ m) := by
    dsimp only
    rw [X.restoration_polyRaw_eq hf D (⟨0, 0, 0⟩ : BulkPart 𝕜 n)]
    exact h.2 𝕜 e v hf
  obtain ⟨hpl, hpb⟩ := hp
  refine ⟨hM, ⟨hl, hb.mono_budget ?_⟩, hpl, hpb.mono_budget ?_⟩
  · calc
      _ ≤ J * K * X.eps ^ 2 * X.big ^ 2 := by
        have hJ' : Real.exp (2 * s) + 16 * C ≤ J := by dsimp [J]; linarith
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hJ' (zero_le_one.trans hK)) (sq_nonneg _))
          (sq_nonneg _)
      _ ≤ J * K * X.eps ^ 2 * X.big ^ (m + 2) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL'.normal.big (by omega))
          (by positivity)
      _ = _ := by ring
  · calc
      _ ≤ J * K * X.eps ^ 2 * X.big ^ (m + 2) :=
        growth_budget hL'.normal (by omega) hK (le_mul_of_one_le_left (by positivity) hJ)
      _ = _ := by ring

end NominalFold

theorem NominalRegularityParts.proof : NominalRegularityParts.Stmt := by
  intro hE hN hI hS n Cl s hn hCl hs
  obtain ⟨C, hC, hE⟩ := hE n Cl s hn hCl hs
  refine NominalFold.parts_uniform FormalBounds.proof Prediction.proof hI hS
    n Cl s hn hCl hs C hC (Uniformly.mono (by omega) hE ?_)
    (NominalFold.nominal_poly_uniform hN hI hS n Cl s hn hCl hs)
  intro _ _ _ _ _ h 𝕜 _ e v hf
  exact ⟨(h 𝕜 e v hf).1, (h 𝕜 e v hf).2.1⟩

theorem NominalRegularity.proof : NominalRegularity.Stmt := by
  intro n Cl s hn hCl hs
  obtain ⟨C, hC, hE⟩ := NominalFold.energy_tested_uniform n Cl s hn hCl hs
  have h := NominalFold.parts_uniform FormalBounds.proof Prediction.proof
    StepIncrementBound.proof NominalFold.largeStepInput n Cl s hn hCl hs C hC hE
    (NominalFold.poly_tested_uniform n Cl s hn hCl hs)
  exact Uniformly.mono (by omega) h fun _ _ X _ _ H 𝕜 _ D e v hf => by
    obtain ⟨hM, hF, hP⟩ := H 𝕜 D e v hf
    obtain ⟨hl, hb⟩ := TermFamily.addTestedBounds hF hP
    simp only [sub_add_cancel, add_halves] at hl hb
    exact (TermFamily.isRegular_iff _).2 ⟨hM, hl, hb⟩

end SigmaModel
