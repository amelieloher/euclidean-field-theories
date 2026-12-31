module

public import SigmaModel.Proofs.Exp.WeightFactor.Precision

/-! # Uniform precision modulus for regular nearby steps (L7073–L7078) -/

public section

namespace SigmaModel.WeightFactor

variable {G : Type} [AddCommGroup G]

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G' : Type} [AddCommGroup G']

/-- The folded root of a regular step has the original absolute row and column budgets. -/
theorem regular_folded_root_bound (X : StepOn 𝕜 n G G')
    {Cl : StepClass} {L k : ℕ} {σ : ℕ → ℕ → ℝ} {U W Kc P H : ℝ}
    (hCl : Cl.IsValid) (hX : X.toStepData.IsRegular Cl n L σ U W Kc P H k) :
    KernelLe (fun _ _ => 0) 0 X.ker.root Cl.B Cl.B := by
  obtain ⟨ε, κ, C, _, hO, _⟩ := hX.kernels
  have he : X.O.root = edgeKer (ε X.lvl) := hO.step.2.2.2.1
  have hb := hO.bounded.root
  have h : KernelLe (fun e f : EdgeOf G => X.T.dist e.1 f.1) Cl.c
      X.ker.root Cl.B Cl.B :=
    folded_cut_root_bound X.T X.T' (O := X.O) (g := X.g) (ε := ε X.lvl)
      he hCl.c_pos.le hb (cutRange X.M)
  have hh := kernelLe_mono (a' := 0)
    (fun e f : EdgeOf G => ObsEnergy.dist_nonneg X.T e.1 f.1)
    hCl.c_pos.le le_rfl le_rfl h
  simpa only [Bg.KernelBound, zero_mul, Real.exp_zero, one_mul] using hh

/-- The precision itself has a uniform entry modulus for regular nearby steps. -/
theorem regular_precision_difference {X Y : StepOn 𝕜 n G G'} (h : Common X Y)
    {Cl : StepClass} {a U W Kc P H t : ℝ} {σ : ℕ → ℕ → ℝ} {L k : ℕ}
    (hCl : Cl.IsValid) (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hNear : X.toStepData.IsNear Y.toStepData a σ t)
    (hX : X.toStepData.IsRegular Cl n L σ U W Kc P H k)
    (hY : Y.toStepData.IsRegular Cl n L σ U W Kc P H k)
    (x y : G) :
    |X.prec x y - Y.prec x y| ≤ 2 * (4 * √Cl.c₀ + 4 * Cl.B) * (4 * t) := by
  have hK := regular_folded_root_bound X hCl hX
  have hL := regular_folded_root_bound Y hCl hY
  have hentry := (folded_entry_bounds h hCl ha hNear hX hY).1
  have hXr e := (absolute_row (a := 0) le_rfl (fun _ _ => le_rfl) hK e).1
  have hYr e := (absolute_row (a := 0) le_rfl (fun _ _ => le_rfl) hL e).1
  have hg : Y.g = X.g := by rw [h.same]
  have hT : Y.T = X.T := by rw [h.same]
  have hT' : Y.T' = X.T' := by rw [h.same]
  obtain ⟨_, _, _, hSX, hOX, _⟩ := hX.kernels
  obtain ⟨_, _, _, _, hOY, _⟩ := hY.kernels
  have hc : X.S.c₀ = Cl.c₀ := by
    rw [hSX]
    rfl
  have havg : X.ker.avg = Y.ker.avg := by
    have hQ : X.O.avg = Y.O.avg := by rw [hOX.step.2.2.1, hOY.step.2.2.1, hg]
    simp only [StepOn.ker, StepData.cutO, StepOps.cut, StepOps.fold, hT, hT', hQ]
  have hrowsX := rowKer_column_bound X.T hCl.B_pos.le hK (c₀ := Cl.c₀)
  have hrowsY := rowKer_column_bound X.T hCl.B_pos.le hL (c₀ := Cl.c₀)
  have hdiff i j := rowKer_entry_difference X.T X.ker.root Y.ker.root Cl.c₀ ht
    hXr hYr hentry i j
  simp only [StepOn.prec, ← h.c₀, hc, hT]
  exact step_gram_difference X.ker Y.ker X.T.step Cl.c₀ havg hrowsX hrowsY
    (by positivity) hdiff x y

end SigmaModel.WeightFactor

