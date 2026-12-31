module

public import SigmaModel.Proofs.Step.Tail.Envelope
public import SigmaModel.Proofs.Step.Tail.TailEstimate
public import SigmaModel.Proofs.Step.Tail.RestrictedIntegral
public import SigmaModel.Proofs.Step.OrbitDomination.Field
public import SigmaModel.Proofs.Step.Tail.UniformInputs
public import SigmaModel.Proofs.Exp.TransferSmooth.Positive
public import SigmaModel.Proofs.Exp.LargeStep.Scales

/-! MovedTail (L1818–L1823). The common polynomial jet envelope is
integrated on the complement of the calm event, with half the Gaussian
exponent absorbing all window and strength powers. -/

public section

namespace SigmaModel

open MeasureTheory StepTail
open scoped Matrix



private theorem sum_budget {H B N F S T : ℝ} {m : ℕ}
    (hH : 0 ≤ H) (hB : H ≤ B) (hS : 0 ≤ S) (hST : S ≤ T)
    (hF : 0 ≤ F) (hN : 0 ≤ N) :
    S * (H ^ m * F * N) ≤ T * B ^ m * F * N := by
  have hp := pow_le_pow_left₀ hH hB m
  calc
    _ ≤ T * (B ^ m * F * N) :=
      mul_le_mul hST (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp hF) hN)
        (mul_nonneg (mul_nonneg (pow_nonneg hH m) hF) hN) (hS.trans hST)
    _ = _ := by ring

/-- The open scale input is the large-scale comparison of Section 4. -/
theorem MovedTail.proof_of (hScales : LargeScales.Stmt) : MovedTail.Stmt := by
  classical
  intro n Cl hn hCl
  have hLarge := LargeStep.proof_of hScales
  obtain ⟨Cb, Cd, hCb, hCd, henv⟩ := derivative_envelope n
  have hcommon := tail_common_inputs hLarge n Cl hn hCl
  obtain ⟨m, L₀, P₀, hsteps⟩ := hcommon
  obtain ⟨Cm, hCm, hint⟩ := polynomial_tail_integral 3136 (tailWindowPower m) 196 401456
  let s := tailWindowPower m + 4 * (3136 + 1) + 196
  obtain ⟨P₁, hlarge⟩ := hLarge n s Cl hn
  refine ⟨407730, max 2 L₀, max P₀ P₁, ?_⟩
  intro L hL σ a
  have hL₂ : 2 ≤ L := (le_max_left _ _).trans hL
  have hL₀ : L₀ ≤ L := (le_max_right _ _).trans hL
  obtain ⟨W₀, hW₀, hsteps⟩ := hsteps L hL₀ σ a
  refine ⟨W₀, hW₀, fun W hW => ?_⟩
  obtain ⟨K₀, hK₀, hsteps⟩ := hsteps W hW
  refine ⟨K₀, hK₀, fun Kc hKc => ?_⟩
  obtain ⟨K, hK, hsteps⟩ := hsteps Kc hKc
  let T := max 9 (max K (8 * (n : ℝ) * K))
  have hTK : K ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have hT₉ : 9 ≤ T := le_max_left _ _
  have hT : 1 ≤ T := (by norm_num : (1 : ℝ) ≤ 9).trans hT₉
  let A := Cb K * Cm * Cd ^ (3136 + 1) * (1 + Real.sqrt K) ^ 3136
  let J := max (5 * (L : ℝ)) (max (8 * (n : ℝ) * K * T) A)
  have hJ : 1 ≤ J := by
    have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL₂
    exact (by linarith : (1 : ℝ) ≤ 5 * L).trans (le_max_left _ _)
  refine ⟨T, hT, fun Pc hPc => ?_⟩
  obtain ⟨H₀, hsteps⟩ := hsteps Pc ((le_max_left _ _).trans hPc)
  obtain ⟨H₁, hlarge⟩ := hlarge Pc ((le_max_right _ _).trans hPc) L hL₂ J hJ
  refine ⟨max H₀ H₁, fun H hH k hk X₀ hData 𝕜 _ G G' _ _ X r δ κ hX hReg => ?_⟩
  subst X₀
  have hLrg := hlarge H ((le_max_right _ _).trans hH) σ a W Kc k hk X.toStepData hData
  obtain ⟨hmean, hcov⟩ := hsteps H ((le_max_left _ _).trans hH) k hk X.toStepData hData
    𝕜 G G' X r δ κ rfl (hReg.mono hTK)
  obtain ⟨hnorm, heps, hu, huu', hu'u, hp, hscale, hu', _, hcap, hcov⟩ := hcov
  obtain ⟨ε, κform, Ccov, hS, hO, _⟩ := hData.kernels
  have hg := hO.grid
  have hco := hReg.coarse
  have hsideNat : X.g.side ≤ 5 * L := by rcases hData.side with h | h <;> omega
  have hside : (X.g.side : ℝ) ≤ 5 * L := by exact_mod_cast hsideNat
  have hMside : (X.g.side : ℝ) ≤ X.M :=
    hside.trans ((le_max_left _ _).trans hLrg.range.1)
  have hMside' : X.g.side ≤ X.M := by exact_mod_cast hMside
  have hM : 1 ≤ X.M := (Nat.succ_le_iff.mpr hg.lawful.side_pos).trans hMside'
  have hKc' : 1 ≤ X.Kc := hData.scaleK.symm ▸ hK₀.trans hKc
  intro x Q E f N hf
  let B := X.regionOf x Q
  let U := (X.calm B T)ᶜ
  let Hload := 1 + (X.T.load X.M Q : ℝ)
  let C := Hload ^ 407730 * Real.exp (-X.p ^ 2 / T ^ 2) * N
  have hHload : 1 ≤ Hload := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hN : 0 ≤ N := by
    let e : Sph n := ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp⟩
    exact (norm_nonneg _).trans (Tools.jetLe_value hf.bound.2 hu (fun _ => e)
      (by intro e _; simp [Periods.diff, hu]))
  obtain ⟨hsize, hpoint⟩ := henv X x Q E f N m r s K J hg.lawful hco hM hMside' hKc'
    hcap hu' hK hReg.order hLrg hf (fun st o => (hmean st o).2)
  have hdom (V : Config G' n)
      (_ : ∀ e ∈ X.T'.bondsIn B, ‖X.T'.diff V e‖ < 4 * X.u') (j : ℕ)
      (A : Fin j → G' → Skew n) :=
    OrbitDomination.moved_domination X x Q hg hco hu (mul_pos (zero_lt_one.trans_le hKc') hu)
      hcap E f N hf V j A
  have h := restricted_smoothLe X x Q E f U C hdom ?_
  · have hH : 1 + (X.T.load X.M Q : ℝ) ≤ X.big + X.T.load X.M Q :=
      add_le_add hnorm.big le_rfl
    have hC : ((r + 1 : ℕ) : ℝ) * C ≤
        T * (X.big + X.T.load X.M Q) ^ 407730 * Real.exp (-X.p ^ 2 / T ^ 2) * N := by
      have hr₉ : (r + 1 : ℕ) ≤ 9 := by have := hReg.order; omega
      have hrT : ((r + 1 : ℕ) : ℝ) ≤ T :=
        (by exact_mod_cast hr₉ : ((r + 1 : ℕ) : ℝ) ≤ 9).trans hT₉
      exact sum_budget (m := 407730) (zero_le_one.trans hHload) hH
        (Nat.cast_nonneg _) hrT (Real.exp_nonneg _) hN
    exact ⟨h.1, h.2.1, Tools.jetLe_mono h.2.2 hC⟩
  · intro V hV j hj A hA
    let I := X.free B ∅ × Fin n
    let cov : Matrix I I ℝ := Matrix.kronecker (X.matC B ∅) 1
    have hcovX := hcov B ∅
    have hpos := TransferSmooth.matC_posDef X B ∅
      (inv_pos.mpr (zero_lt_one.trans_le hK)) hcovX.2
    have hPSD : cov.PosSemidef := hpos.posSemidef.kronecker Matrix.PosSemidef.one
    have hdiag (i : I) : cov i i ≤ K := by
      change X.covK B ∅ i.1 i.1 * (1 : Matrix (Fin n) (Fin n) ℝ) i.2 i.2 ≤ K
      rw [Matrix.one_apply_eq, mul_one]
      exact (le_abs_self _).trans (hcovX.1 _ _)
    have hi := ((restricted_derivatives X x Q E f U V j A (hdom V hV j A)).2 j hj).1.norm
    exact hint X B T K J (Cb K) Cd Hload N s (by omega) hT
      (zero_lt_one.trans_le hK) ((le_max_right K _).trans (le_max_right _ _))
      ((le_max_left _ _).trans (le_max_right _ _)) (hCb K hK) hCd hHload hN
      ((le_max_right _ _).trans (le_max_right _ _)) (by dsimp [s]; omega)
      (by dsimp [s]; omega) hLrg hPSD hdiag hsize _ hi (fun Z => hpoint V hV j hj A hA Z)

end SigmaModel


