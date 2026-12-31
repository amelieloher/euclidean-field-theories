module

public import SigmaModel.Proofs.Obs.EnergyLower.Data
public import SigmaModel.Proofs.Obs.Fold.NormalEquations

/-! Uniform constants and folded identities for EnergyLower (L1262–L1266). -/

public section

open scoped Matrix

namespace SigmaModel.ObsEnergyLower

open ObsTorus ObsFold EnergyLowerAt

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G'] {n : ℕ}
    (X : Data G G' n)

structure Bounds (c B D τ : ℝ) : Prop where
  root : CutBounds (fun e f : EdgeOf G => X.T.dist e.1 f.1)
    X.full.root X.cut.root c B B (cutRange X.M)
  root' : CutBounds (fun e f : EdgeOf G' => X.T'.dist e.1 f.1)
    X.full.root' X.cut.root' c B B (cutRange X.M / (X.g.side : ℝ))
  M₁ : CutBounds (mixedDist X.g X.T X.T')
    (fun ρ r => X.full.isoM (Sum.inl ρ) r) (fun ρ r => X.cut.isoM (Sum.inl ρ) r)
    c (B / X.g.side) (B * X.g.side) (cutRange X.M / (X.g.side : ℝ))
  M₂ : CutBounds (fun Y r => X.T'.dist Y (rowSite r))
    (fun Y r => X.full.isoM (Sum.inr Y) r) (fun Y r => X.cut.isoM (Sum.inr Y) r)
    c B B (cutRange X.M / (X.g.side : ℝ))
  N : CutBounds (fun h r => X.T'.dist (Sum.elim rowSite id h) (rowSite r))
    X.full.isoN X.cut.isoN c B B (cutRange X.M / (X.g.side : ℝ))
  approxRoot : ApproxKernel X.full.root X.cut.root D τ
  approxRoot' : ApproxKernel X.full.root' X.cut.root' D τ
  approxM₁ : ApproxKernel (fun ρ r => X.full.isoM (Sum.inl ρ) r)
    (fun ρ r => X.cut.isoM (Sum.inl ρ) r) D τ
  approxM₂ : ApproxKernel (fun Y r => X.full.isoM (Sum.inr Y) r)
    (fun Y r => X.cut.isoM (Sum.inr Y) r) D τ
  approxM : ApproxKernel X.full.isoM X.cut.isoM D τ
  approxN : ApproxKernel X.full.isoN X.cut.isoN D τ
  exact : X.full.IsExact X.T.step X.T'.step X.c₀
  avg : AbsBound X.full.avg
  avg_eq : X.full.avg = foldKernel X.T'.lift X.T.proj X.g.avg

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
    (h : X.O.IsRegularStep X.g A F X.c₀ c b κ C ε ε')
    (hc : X.T.IsCoarse X.g X.T') (hc' : 0 < c) (hb : 0 < b)
    (hB : 1 ≤ B) (hB' : Real.exp c * b ≤ B)
    (hD : 4 * B * (X.g.side + 1) ≤ D) :
    Bounds X c B D (Real.exp (-(c / X.g.side) * cutRange X.M)) := by
  let τ := Real.exp (-(c / X.g.side) * cutRange X.M)
  have hτ : 0 ≤ τ := (Real.exp_pos _).le
  let d₀ : ℝ := 2 * B * (X.g.side + 1)
  have hd₀ : 0 ≤ d₀ := by dsimp [d₀]; positivity
  have hg := h.grid.lawful
  have hs : (1 : ℝ) ≤ X.g.side := by exact_mod_cast hg.side_pos
  have hb₀ : b ≤ B := (le_mul_of_one_le_left hb.le (Real.one_le_exp hc'.le)).trans hB'
  have havg := h.step.2.2.1
  have hro := h.step.2.2.2.1
  have hro' := h.step.2.2.2.2
  have hroot := cutBounds_mono
    (fine_root_cut X.T X.T' hg hc (s := cutRange X.M) hro hc'.le h.bounded) hb₀ hb₀
  have hroot' := cutBounds_mono
    (coarse_root_cut X.T X.T' hg (s := cutRange X.M) hro' hc'.le h.bounded) hb₀ hb₀
  have hM₁ := cutBounds_mono (r' := B / X.g.side) (c' := B * X.g.side)
    (fine_map_cut X.T X.T' hg hc (s := cutRange X.M) hc'.le h.bounded h.covariant)
    (div_le_div_of_nonneg_right hb₀ (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_right hb₀ (Nat.cast_nonneg _))
  have hM₂ := cutBounds_mono
    (coarse_map_cut X.T X.T' hg (s := cutRange X.M) hc'.le h.bounded h.exact hro') hb₀ hb₀
  have hN := cutBounds_mono
    (defect_map_cut X.T X.T' hg (s := cutRange X.M) hc'.le h.bounded h.covariant) hb₀ hb₀
  obtain ⟨a, k, ha, hk⟩ := h.cov.decay
  obtain ⟨hex, -, hfullRoot, hfullRoot', hfullM₁, hfullM₂, hfullN⟩ :=
    TorusStep.proof X.O X.g X.c₀ c b a k G G' X.T X.T' hc' ha hg havg h.exact
      h.bounded h.covariant
      ⟨C, ε, ε', h.step, hk, fun x y Z => cov_translate h.grid h.form h.cov Z x y⟩ hc
  have ht : Real.exp (-c * (cutRange X.M : ℝ)) ≤ τ := by
    apply Real.exp_le_exp.mpr
    have hle : c / (X.g.side : ℝ) ≤ c := div_le_self hc'.le hs
    nlinarith only [mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg (α := ℝ) (cutRange X.M))]
  have ht' : Real.exp (-c * ((cutRange X.M : ℝ) / X.g.side)) ≤ τ := by
    dsimp [τ]
    rw [show -c * ((cutRange X.M : ℝ) / X.g.side) =
      -(c / X.g.side) * cutRange X.M by ring]
  have hBd : B ≤ d₀ := by dsimp [d₀]; nlinarith
  have hBl : B * X.g.side ≤ d₀ := by dsimp [d₀]; nlinarith
  have hBi : B / X.g.side ≤ d₀ := (div_le_self (by linarith) hs).trans hBd
  have hdd : 2 * d₀ ≤ D := by dsimp [d₀]; linarith
  have hd : d₀ ≤ D := by linarith
  have hA₁ : ApproxKernel (fun ρ r => X.full.isoM (.inl ρ) r)
      (fun ρ r => X.cut.isoM (.inl ρ) r) d₀ τ := by
    apply approx_of_cut hfullM₁ hM₁ hc'.le hc'.le
      (fun _ _ => div_nonneg (ObsEnergy.dist_nonneg X.T _ _) (Nat.cast_nonneg _))
      (fun _ _ => le_max_left _ _) hd₀
    · rw [← mul_div_assoc]
      exact (div_le_div_of_nonneg_right hB' (Nat.cast_nonneg _)).trans hBi
    · rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_right hB' (Nat.cast_nonneg _)).trans hBl
    · exact hBi
    · exact hBl
    · exact ht'
  have hA₂ := approx_of_cut hfullM₂ hM₂ hc'.le hc'.le (fun _ _ => ObsEnergy.dist_nonneg X.T' _ _)
    (fun _ _ => ObsEnergy.dist_nonneg X.T' _ _) hd₀ (hb₀.trans hBd) (hb₀.trans hBd) hBd hBd ht'
  have hAN := approx_of_cut hfullN hN hc'.le hc'.le
    (fun _ _ => ObsEnergy.dist_nonneg X.T' _ _) (fun _ _ => ObsEnergy.dist_nonneg X.T' _ _)
    hd₀ (hb₀.trans hBd) (hb₀.trans hBd) hBd hBd ht'
  have hAR := approx_of_cut hfullRoot hroot hc'.le hc'.le
    (fun _ _ => ObsEnergy.dist_nonneg X.T _ _) (fun _ _ => ObsEnergy.dist_nonneg X.T _ _)
    hd₀ (hb₀.trans hBd) (hb₀.trans hBd) hBd hBd ht
  have hAR' := approx_of_cut hfullRoot' hroot' hc'.le hc'.le
    (fun _ _ => ObsEnergy.dist_nonneg X.T' _ _) (fun _ _ => ObsEnergy.dist_nonneg X.T' _ _)
    hd₀ (hb₀.trans hBd) (hb₀.trans hBd) hBd hBd ht'
  have hAM := approx_sum_middle hA₁ hA₂ hd₀ hτ
  have hAvg : X.full.avg = foldKernel X.T'.lift X.T.proj X.g.avg := by
    change foldKernel X.T'.lift X.T.proj X.O.avg = _
    rw [havg]
  refine ⟨hroot, hroot', hM₁, hM₂, hN, approx_mono hAR hd hτ,
    approx_mono hAR' hd hτ, approx_mono hA₁ hd hτ, approx_mono hA₂ hd hτ,
    approx_mono hAM hdd hτ, approx_mono hAN hd hτ, hex, ?_, hAvg⟩
  rw [hAvg]
  exact avg_fold_bound X hg hc

end SigmaModel.ObsEnergyLower
