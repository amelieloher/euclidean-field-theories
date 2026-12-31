module

public import SigmaModel.Proofs.Exp.WeightFactor.UniformBundle
public import SigmaModel.Proofs.Exp.WeightFactor.StepBudgets
public import SigmaModel.Proofs.Exp.WeightFactor.Transfer
public import SigmaModel.Proofs.Exp.Precision.Precision
public import SigmaModel.Proofs.Exp.WindowDomain.Closed.RestrictedWindowDomain
public import SigmaModel.Proofs.Exp.WindowDomain.Closed.WindowWalkConvergence
public import SigmaModel.Proofs.Exp.SmoothTerms.Proof

/-! # The regular-step inputs to WeightFactorContinuity (L7055–L7092). -/

public section

namespace SigmaModel.WeightFactor

open Classical

/-- The named statements needed from the rest of the proof. -/
structure CampaignInputs : Prop where
  large : LargeStep.Stmt
  localTerms : LocalTerms.Stmt
  matrixTerms : MatrixTerms.Stmt
  residualTerms : ResidualTerms.Stmt
  tailTerms : TailTerms.Stmt
  polynomialTerms : PolynomialTerms.Stmt
  old : OldLabels.Stmt
  matrixDomain : RestrictedMatrixWalkDomain.Stmt
  marked : MarkedJet.Stmt
  densitySmooth : DensityTransferSmooth.Stmt
  densityBound : DensityTransferBound.Stmt
  failure : FailureBound.Stmt
  integrand : IntegrandBounded.Stmt

/-- A uniform statement remembers its proposition, preserving its original constants. -/
structure RegularInput (n : ℕ) (Cl : StepClass) where
  Q : ℕ → ℝ → StepData → Prop
  proof : Uniformly n Cl Q

@[expose] def RegularInput.of {n : ℕ} {Cl : StepClass} {Q : ℕ → ℝ → StepData → Prop}
    (h : Uniformly n Cl Q) : RegularInput n Cl := ⟨Q,h⟩

/-- The law moment order is fixed before all lower thresholds, as in the corrected statement. -/
@[expose] noncomputable def campaignInputList (h : CampaignInputs) (n : ℕ) (Cl : StepClass)
    (hn : 3 ≤ n) (hCl : Cl.IsValid) (md : ℕ)
    (hLaw : Uniformly n Cl (Stepwise true n (fun _ K r _ _ X =>
      ∀ C, LawTransfer X C r md K))) (i : Fin 11) : RegularInput n Cl :=
  match i.val with
  | 0 => RegularInput.of (PrecisionAt.proof n Cl hn hCl)
  | 1 => RegularInput.of (RestrictedWindowDomain.proof n Cl hn hCl)
  | 2 => RegularInput.of (h.matrixDomain n Cl hn hCl)
  | 3 => RegularInput.of (WindowWalkConvergence.proof n Cl hn hCl)
  | 4 => RegularInput.of ((kinds_of hn hCl (t := 0) le_rfl h.localTerms h.matrixTerms
      h.residualTerms h.tailTerms h.polynomialTerms SmoothTerms.proof).atAccuracy 1)
  | 5 => RegularInput.of (h.old n Cl 0 hn hCl le_rfl)
  | 6 => RegularInput.of (h.marked n Cl hn hCl)
  | 7 => RegularInput.of hLaw
  | 8 => RegularInput.of ((h.failure n Cl hn hCl).atAccuracy md)
  | 9 => RegularInput.of (h.integrand n Cl hn hCl)
  | _ => RegularInput.of (ExpRegion.readScales_uniform h.large n Cl hn hCl)

@[expose] def campaignPower (m : Fin 11 → ℕ) : ℕ := 1+∑ i, m i

@[expose] noncomputable def campaignScale (Cl : StepClass) (L : ℕ)
    (K : Fin 11 → ℝ) (_W Kc : ℝ) : ℝ :=
  max 32 (max (8*Kc) (max (40*(L:ℝ)*Cl.R) (Finset.univ.sup' Finset.univ_nonempty K)))

theorem campaignScale_one (Cl : StepClass) (L : ℕ) (K : Fin 11 → ℝ) (W Kc : ℝ) :
    1 ≤ campaignScale Cl L K W Kc := le_trans (by norm_num) (le_max_left _ _)

theorem campaignScale_const (Cl : StepClass) (L : ℕ) (K : Fin 11 → ℝ) (W Kc : ℝ) (i : Fin 11) :
    K i ≤ campaignScale Cl L K W Kc := by
  unfold campaignScale
  exact (Finset.le_sup' K (Finset.mem_univ i)).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))

theorem campaignPower_le (m : Fin 11 → ℕ) (i : Fin 11) : m i ≤ campaignPower m := by
  unfold campaignPower
  exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (by omega)

end SigmaModel.WeightFactor
