module

public import SigmaModel.Proofs.Mob.RadialReduction.PredictorChoice
public import SigmaModel.Proofs.Mob.RadialReduction.FiniteUniformity

/-! L5196–L5218. Uniform deterministic predictors at bounded rank and radius. -/

public section

namespace SigmaModel.MobRadialReduction

open Classical in
/-- A common threshold for all local predictors of the ranks and radii in one polynomial. -/
theorem finite_predictor_choice :
    ∀ (n : ℕ), 3 ≤ n → ∀ φ : ℝ → ℝ, IsBump φ →
    ∀ (Ag : ℕ → ℝ) (F : FormClass) (c C : ℝ), 0 < c → 0 < C →
    ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
    ∀ (σpoly : ℕ → ℕ → ℝ) (C_L A₀ : ℝ) (d lmax amax : ℕ) (K : ℝ),
    0 < C_L → 0 < A₀ → 0 < K →
    ∃ b₀ : ℝ, 1 < b₀ ∧
    ∀ (l a : ℕ), 1 ≤ l → l ≤ lmax → 1 ≤ a → a ≤ amax →
    ∀ (b b' : ℝ), b₀ ≤ b → b₀ ≤ b' → |b'-b| ≤ K →
    ∀ (D : SpinAuxiliary L (spinRadius a b) n) (O : StepOps Lattice Lattice),
    SpinStepChart φ Ag F c C b σpoly C_L A₀ d D O a →
    let g := ordinaryGrid φ L
    ∀ (o : Lattice) (B : ℝ) (f : LocalTest (spinWindow o (spinRadius a b)) n l 1 B),
    ∃ P : LocalPrediction n l L (spinRadius a b) (spinOutputRadius a b') g o b,
      P.1 = D ∧ LocalPrediction.Valid P b' B f := by
  intro n hn φ hφ Ag F c C hc hC
  obtain ⟨L₀,hL₀,hOut⟩ := choose_local_prediction n hn φ hφ Ag F c C hc hC
  refine ⟨L₀,hL₀,?_⟩
  intro L _ hL σpoly C_L A₀ d lmax amax K hCL hA₀ hK
  have hh (i : Fin lmax × Fin amax) :=
    hOut L hL σpoly C_L A₀ d hCL hA₀ (i.1.val+1) ((i.2.val:ℝ)+1) K
      (by omega) (by linarith [Nat.cast_nonneg (α := ℝ) i.2.val]) hK
  choose b₀ hb₀ hh using hh
  obtain ⟨bmin,hbmin,hbound⟩ := finite_upper_bound b₀
  refine ⟨max 2 bmin,(by norm_num : (1:ℝ)<2).trans_le (le_max_left _ _),?_⟩
  intro l a hl hl' ha ha' b b' hb hb' hdiff D O hchart g o B f
  let i : Fin lmax × Fin amax := (⟨l-1,by omega⟩,⟨a-1,by omega⟩)
  have hlEq : i.1.val+1 = l := by dsimp [i]; omega
  have haEq : ((i.2.val:ℝ)+1) = (a:ℝ) := by
    dsimp [i]
    exact_mod_cast (show a-1+1 = a by omega)
  have h := hh i b b' ((hbound i).trans ((le_max_right _ _).trans hb))
    ((hbound i).trans ((le_max_right _ _).trans hb')) hdiff
  rw [hlEq,haEq] at h
  exact h D O hchart o B f

end SigmaModel.MobRadialReduction
