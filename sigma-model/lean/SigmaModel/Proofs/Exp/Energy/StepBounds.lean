module

public import SigmaModel.Proofs.Exp.Energy.OperatorLoss
public import SigmaModel.Proofs.Exp.Energy.RegionalActions
public import SigmaModel.Proofs.Obs.Fold.NormalEquations

/-! Uniform operator constants for EnergyLowerAt (L1262–L1266). -/

public section

open scoped Matrix

namespace SigmaModel.EnergyLowerAt

open ObsFold ObsTorus

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')

/-- Bounds of the five cut operators and the exact full identities. -/
structure StepBounds (c B D τ : ℝ) : Prop where
  root : CutBounds (fun e f : EdgeOf G => X.T.placeDist (X.T.bondPlace e) (X.T.bondPlace f))
    (X.O.fold X.T X.T').root X.ker.root c B B (cutRange X.M)
  root' : CutBounds (fun e f : EdgeOf G' => X.T.placeDist
      (X.g.coarsePlace (X.T'.lift e.1, e.2)) (X.g.coarsePlace (X.T'.lift f.1, f.2)))
    (X.O.fold X.T X.T').root' X.ker.root' (c / X.g.side) B B (cutRange X.M)
  M₁ : CutBounds (fun (ρ : RowOf G) (r : RowOf G') =>
      X.T.placeDist (X.T.bondPlace ρ.2) (outputPlace X r))
    (fun ρ r => (X.O.fold X.T X.T').isoM (Sum.inl ρ) r)
    (fun ρ r => X.ker.isoM (Sum.inl ρ) r) (c / X.g.side) (B / X.g.side) (B * X.g.side)
    (cutRange X.M)
  M₂ : CutBounds (fun Y (r : RowOf G') =>
      X.T.placeDist (X.g.blockPlace (X.T'.lift Y)) (outputPlace X r))
    (fun Y r => (X.O.fold X.T X.T').isoM (Sum.inr Y) r)
    (fun Y r => X.ker.isoM (Sum.inr Y) r) (c / X.g.side) B B (cutRange X.M)
  N : CutBounds (fun h r => X.T.placeDist (defectPlace X h) (outputPlace X r))
    (X.O.fold X.T X.T').isoN X.ker.isoN (c / X.g.side) B B (cutRange X.M)
  approxRoot : ApproxKernel (X.O.fold X.T X.T').root X.ker.root D τ
  approxRoot' : ApproxKernel (X.O.fold X.T X.T').root' X.ker.root' D τ
  approxM₁ : ApproxKernel (fun ρ r => (X.O.fold X.T X.T').isoM (Sum.inl ρ) r)
    (fun ρ r => X.ker.isoM (Sum.inl ρ) r) D τ
  approxM₂ : ApproxKernel (fun Y r => (X.O.fold X.T X.T').isoM (Sum.inr Y) r)
    (fun Y r => X.ker.isoM (Sum.inr Y) r) D τ
  approxM : ApproxKernel (X.O.fold X.T X.T').isoM X.ker.isoM D τ
  approxN : ApproxKernel (X.O.fold X.T X.T').isoN X.ker.isoN D τ
  exact : (X.O.fold X.T X.T').IsExact X.T.step X.T'.step X.S.c₀
  avg : AbsBound (X.O.fold X.T X.T').avg
  avg_eq : (X.O.fold X.T X.T').avg = foldKernel X.T'.lift X.T.proj X.g.avg

theorem StepBounds.geometry {c B D τ : ℝ} (h : StepBounds X c B D τ) : CutGeometry X := by
  refine ⟨h.root.range, h.root'.range, ?_, h.N.range⟩
  intro ρ r
  cases ρ with
  | inl ρ => exact h.M₁.range ρ r
  | inr Y => exact h.M₂.range Y r

private theorem avg_fold_bound (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T') :
    AbsBound (foldKernel X.T'.lift X.T.proj X.g.avg) := by
  let P := fineSites X.T X.T' hg hc
  let Q := coarseSites X.T'
  have hI : Q.Invariant P X.g.avg := by
    intro γ Y x
    change X.g.avg (γ.val + Y) (X.g.mat *ᵥ γ.val + x) = _
    rw [add_comm γ.val Y, add_comm (X.g.mat *ᵥ γ.val) x]
    exact avg_translate X.g γ Y x
  obtain ⟨r, c, hr, hc', h⟩ := avg_abs_lawful hg
  exact ⟨r, c, hr, hc', Q.fold_bound P le_rfl hI (fun _ _ => le_rfl) h⟩

theorem step_bounds {A : ℕ → ℝ} {F : FormClass} {c b B D : ℝ}
    {κ : Lattice → ℝ} {C : Lattice → Lattice → ℝ} {ε ε' : EdgeCoef}
    (h : X.O.IsRegularStep X.g A F X.S.c₀ c b κ C ε ε')
    (hc : X.T.IsCoarse X.g X.T') (hc' : 0 < c) (hb : 0 < b)
    (hB : 1 ≤ B) (hB' : Real.exp (2 * c) * b ≤ B)
    (hD : 4 * B * (X.g.side + 1) ≤ D) :
    StepBounds X c B D (Real.exp (-(c / X.g.side) * cutRange X.M)) := by
  let τ := Real.exp (-(c / X.g.side) * cutRange X.M)
  have hτ : 0 ≤ τ := (Real.exp_pos _).le
  let d₀ : ℝ := 2 * B * (X.g.side + 1)
  have hd₀ : 0 ≤ d₀ := by dsimp [d₀]; positivity
  have hg := h.grid.lawful
  have hs : (1 : ℝ) ≤ X.g.side := by exact_mod_cast hg.side_pos
  have hb' : Real.exp c * b ≤ B := le_trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (by linarith)) hb.le) hB'
  have hb₀ : b ≤ B := (le_mul_of_one_le_left hb.le (Real.one_le_exp hc'.le)).trans hb'
  have havg := h.step.2.2.1
  have hro := h.step.2.2.2.1
  have hro' := h.step.2.2.2.2
  have hroot := cutBounds_mono
    (fine_root_cut X.T X.T' hg hc (s := cutRange X.M) hro hc'.le h.bounded) hb' hb'
  have hroot' := cutBounds_mono
    (coarse_root_cut X.T X.T' hg hc (s := cutRange X.M) hro' hc'.le h.bounded) hb' hb'
  have hM₁ := cutBounds_mono (r' := B / X.g.side) (c' := B * X.g.side)
    (fine_M_cut X.T X.T' hg hc (s := cutRange X.M) h.covariant hc'.le h.bounded)
    (by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hb' (Nat.cast_nonneg _))
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hb' (Nat.cast_nonneg _))
  have hM₂ := cutBounds_mono
    (coarse_M_cut X.T X.T' hg hc (s := cutRange X.M) hro' h.exact hc'.le h.bounded) hb' hb'
  have hN := cutBounds_mono
    (N_cut X.T X.T' hg hc (s := cutRange X.M) h.covariant hc'.le h.bounded) hB' hB'
  obtain ⟨a, k, ha, hk⟩ := h.cov.decay
  obtain ⟨hex, -, hfullRoot, hfullRoot', hfullM₁, hfullM₂, hfullN⟩ :=
    TorusStep.proof X.O X.g X.S.c₀ c b a k G G' X.T X.T' hc' ha hg havg h.exact
      h.bounded h.covariant
      ⟨C, ε, ε', h.step, hk, fun x y Z => cov_translate h.grid h.form h.cov Z x y⟩ hc
  -- All tails are bounded at the coarse rate.
  have ht : Real.exp (-c * (cutRange X.M : ℝ)) ≤ τ := by
    apply Real.exp_le_exp.mpr
    have hle : c / (X.g.side : ℝ) ≤ c :=
      div_le_self hc'.le hs
    nlinarith only [mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg (α := ℝ) (cutRange X.M))]
  have hBd : B ≤ d₀ := by dsimp [d₀]; nlinarith
  have hBl : B * X.g.side ≤ d₀ := by dsimp [d₀]; nlinarith
  have hBi : B / X.g.side ≤ d₀ := (div_le_self (by linarith) hs).trans hBd
  have hdd : 2 * d₀ ≤ D := by dsimp [d₀]; linarith
  have hd : d₀ ≤ D := by linarith
  have hA₁ : ApproxKernel (fun ρ r => (X.O.fold X.T X.T').isoM (.inl ρ) r)
      (fun ρ r => X.ker.isoM (.inl ρ) r) d₀ τ := by
    apply approx_of_cut hfullM₁ hM₁ hc'.le (by positivity)
      (fun _ _ => div_nonneg (ObsEnergy.dist_nonneg X.T _ _) (Nat.cast_nonneg _))
      (fun _ _ => place_nonneg X.T _ _) hd₀
    · rw [← mul_div_assoc]
      exact (div_le_div_of_nonneg_right hb' (Nat.cast_nonneg _)).trans hBi
    · rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_right hb' (Nat.cast_nonneg _)).trans hBl
    · exact hBi
    · exact hBl
    · exact le_rfl
  have hA₂ : ApproxKernel (fun ρ r => (X.O.fold X.T X.T').isoM (.inr ρ) r)
      (fun ρ r => X.ker.isoM (.inr ρ) r) d₀ τ :=
    approx_of_cut hfullM₂ hM₂ hc'.le (by positivity) (fun _ _ => ObsEnergy.dist_nonneg X.T' _ _)
      (fun _ _ => place_nonneg X.T _ _) hd₀ (hb₀.trans hBd) (hb₀.trans hBd) hBd hBd le_rfl
  have hAN := approx_of_cut hfullN hN hc'.le (by positivity)
    (fun _ _ => ObsEnergy.dist_nonneg X.T' _ _) (fun _ _ => place_nonneg X.T _ _) hd₀
      (hb₀.trans hBd) (hb₀.trans hBd) hBd hBd (le_rfl : τ ≤ τ)
  have hAR := approx_of_cut hfullRoot hroot hc'.le hc'.le
    (fun _ _ => ObsEnergy.dist_nonneg X.T _ _) (fun _ _ => place_nonneg X.T _ _) hd₀
    (hb₀.trans hBd) (hb₀.trans hBd) hBd hBd ht
  have hAR' := approx_of_cut hfullRoot' hroot' hc'.le (by positivity)
    (fun _ _ => ObsEnergy.dist_nonneg X.T' _ _) (fun _ _ => place_nonneg X.T _ _) hd₀
    (hb₀.trans hBd) (hb₀.trans hBd) hBd hBd (le_rfl : τ ≤ τ)
  have hAM := approx_sum_middle hA₁ hA₂ hd₀ hτ
  have hAvg : (X.O.fold X.T X.T').avg = foldKernel X.T'.lift X.T.proj X.g.avg := by
    change foldKernel X.T'.lift X.T.proj X.O.avg = _
    rw [havg]
  refine ⟨hroot, hroot', hM₁, hM₂, hN, approx_mono hAR hd hτ, approx_mono hAR' hd hτ,
    approx_mono hA₁ hd hτ, approx_mono hA₂ hd hτ, approx_mono hAM hdd hτ,
    approx_mono hAN hd hτ, hex, ?_, hAvg⟩
  rw [hAvg]
  exact avg_fold_bound X hg hc

end SigmaModel.EnergyLowerAt

