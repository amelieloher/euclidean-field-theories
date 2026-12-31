module

public import SigmaModel.Statements.Exp.Prediction
import SigmaModel.Proofs.Obs.Energy.BlockSites
import SigmaModel.Proofs.Obs.Fold.SquareAverage
import SigmaModel.Proofs.Obs.Jets.Chart
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Smoothness of the stationary residual (FarResidual, L1324–L1336 and L1345–L1350)

When evaluated on the parent field, the observation equals its chosen normalised mean.
The quadratic branch and the fixed-site cutoff then give smooth functions of the output rotations.
-/

public section

namespace SigmaModel.FarResidual

open scoped Matrix

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
  {X : StepOn 𝕜 n G G'}

theorem parent_siteOf (hG : X.T.IsCoarse X.g X.T') (hg : X.g.IsLawful)
    (V : Config G' n) (Y : G') {k : Lattice} (hk : k ∈ X.g.block) :
    X.parent V (X.T.siteOf X.g X.T' Y k) = V Y := by
  let z := X.g.mat *ᵥ X.T'.lift Y + k
  have hz : X.T.proj (X.T.lift (X.T.proj z) - z) = 0 := by rw [map_sub, X.T.proj_lift, sub_self]
  obtain ⟨p, hp, he⟩ := (hG _).mp hz
  change V (X.T'.proj (X.g.index (X.T.lift (X.T.proj z)))) = V Y
  rw [show X.T.lift (X.T.proj z) = z + X.g.mat *ᵥ p by rw [← he]; abel,
    hg.index_add, map_add, hp, add_zero]
  have hindex : X.g.index z = X.T'.lift Y := by
    change X.g.index (X.g.mat *ᵥ X.T'.lift Y + k) = X.T'.lift Y
    rw [add_comm, hg.index_add, (ObsFold.mem_block hg k).mp hk, zero_add]
  rw [hindex, X.T'.proj_lift]

theorem chosen_parent (hG : X.T.IsCoarse X.g X.T') {A : ℕ → ℝ} (hg : X.g.IsRegular A)
    (V : Config G' n) (Y : G') :
    X.chosen (fun _ => none) (X.parent V) Y = (V Y : Amb n) := by
  have hm : X.g.mean (fun k => (X.parent V (X.T.siteOf X.g X.T' Y k) : Amb n)) = V Y := by
    unfold StepGrid.mean
    calc
      _ = ∑ k ∈ X.g.block, X.g.weight k • (V Y : Amb n) := by
        apply Finset.sum_congr rfl
        intro k hk
        simp only [parent_siteOf hG hg.lawful V Y hk]
      _ = _ := by
        rw [← Finset.sum_smul]
        have hw : ∑ k ∈ X.g.block, X.g.weight k = 1 := by
          unfold StepGrid.weight
          rw [← Finset.sum_div, div_self hg.mass_pos.ne']
        rw [hw, one_smul]
  simp [StepOn.chosen, hm]

omit [AddCommGroup G'] in
private theorem rotation_smooth {m : ℕ} (A : Fin m → G' → Skew n)
    (V : Config G' n) (Y : G') :
    ContDiff ℝ (⊤ : ℕ∞) (fun z => (rotateSpins A z V Y : Amb n)) := by
  let B : (Fin m → ℝ) →L[ℝ] ObsJets.SpinEnd n :=
    ∑ i, (ContinuousLinearMap.proj i).smulRight (ObsJets.matrixEnd n (A i Y))
  convert ObsJets.rotated_smooth 1 (V Y) B using 1
  funext z
  simp [ObsJets.rotateSpins_ambient, ObsJets.rotated, B]

private theorem parent_diff_smooth {m : ℕ} (A : Fin m → G' → Skew n)
    (V : Config G' n) (e : EdgeOf G) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z => X.T.diff (X.parent (rotateSpins A z V)) e) := by
  unfold Periods.diff StepOn.parent
  exact (rotation_smooth A V _).sub (rotation_smooth A V _)

private theorem coarse_diff_smooth {m : ℕ} (A : Fin m → G' → Skew n)
    (V : Config G' n) (e : EdgeOf G') :
    ContDiff ℝ (⊤ : ℕ∞) (fun z => X.T'.diff (rotateSpins A z V) e) := by
  unfold Periods.diff
  exact (rotation_smooth A V _).sub (rotation_smooth A V _)

private theorem zeta_smooth {m : ℕ} (A : Fin m → G' → Skew n)
    (s : StepState n G G') (r : Fin 2 × X.T'.bondsIn s.B) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z =>
      (X.quad s.B (X.parent (rotateSpins A z s.V)) (rotateSpins A z s.V)).ζ r) := by
  classical
  by_cases hi : r.1 = 0
  · have he (z : Fin m → ℝ) :
        (X.quad s.B (X.parent (rotateSpins A z s.V)) (rotateSpins A z s.V)).ζ r =
        √X.S.c₀ • X.T'.diff (rotateSpins A z s.V) r.2 := by
      simp [EnergyData.ζ, EnergyData.Long, hi, StepOn.quad, StepOn.energyIn]
    simp only [he]
    exact (coarse_diff_smooth (X := X) A s.V r.2).const_smul _
  · have he (z : Fin m → ℝ) :
        (X.quad s.B (X.parent (rotateSpins A z s.V)) (rotateSpins A z s.V)).ζ r =
        ∑ f : X.T'.bondsIn s.B, X.ker.root' r.2 f • X.T'.diff (rotateSpins A z s.V) f := by
      simp [EnergyData.ζ, EnergyData.X', hi, StepOn.quad, StepOn.energyIn]
    simp only [he]
    exact ContDiff.sum fun f _ => (coarse_diff_smooth (X := X) A s.V f).const_smul _

private theorem zw_smooth {m : ℕ} (A : Fin m → G' → Skew n)
    (s : StepState n G G') (r : (Fin 2 × X.edges s.B) ⊕ s.B) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z =>
      (X.quad s.B (X.parent (rotateSpins A z s.V)) (rotateSpins A z s.V)).zw r) := by
  unfold EnergyData.zw
  exact ContDiff.sum fun j _ => (zeta_smooth (X := X) A s j).const_smul _

private theorem fineRow_smooth {m : ℕ} (A : Fin m → G' → Skew n)
    (s : StepState n G G') (r : Fin 2 × X.edges s.B) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z =>
      (X.quad s.B (X.parent (rotateSpins A z s.V)) (rotateSpins A z s.V)).X r) := by
  classical
  by_cases hi : r.1 = 0
  · simp only [EnergyData.X, hi, ite_true, StepOn.quad, StepOn.energyIn]
    exact (parent_diff_smooth (X := X) A s.V r.2).const_smul _
  · simp only [EnergyData.X, hi, ite_false, StepOn.quad, StepOn.energyIn]
    exact ContDiff.sum fun f _ => (parent_diff_smooth (X := X) A s.V f).const_smul _

theorem phys_parent_smooth {m : ℕ} (A : Fin m → G' → Skew n)
    (s : StepState n G G') (hG : X.T.IsCoarse X.g X.T') {Ag : ℕ → ℝ}
    (hg : X.g.IsRegular Ag) (h : RowOf G ⊕ G') :
    ContDiff ℝ (⊤ : ℕ∞) (fun z =>
      X.phys s.B (X.parent (rotateSpins A z s.V)) (rotateSpins A z s.V) h) := by
  classical
  cases h with
  | inl r =>
    rcases r with ⟨i, e⟩
    by_cases he : e ∈ X.edges s.B
    · simp only [StepOn.phys, he, dite_true]
      exact (fineRow_smooth (X := X) A s (i, ⟨e, he⟩)).sub
        (zw_smooth (X := X) A s (Sum.inl (i, ⟨e, he⟩)))
    · simpa only [StepOn.phys, he, dite_false] using
        (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : Fin m → ℝ => (0 : Amb n)))
  | inr Y =>
    by_cases hY : Y ∈ s.B
    · simp only [StepOn.phys, hY, dite_true]
      have he (z : Fin m → ℝ) :
          (X.quad s.B (X.parent (rotateSpins A z s.V)) (rotateSpins A z s.V)).obs ⟨Y, hY⟩ =
            0 := by
        change (rotateSpins A z s.V Y : Amb n) -
          X.chosen (fun _ => none) (X.parent (rotateSpins A z s.V)) Y = 0
        rw [chosen_parent hG hg, sub_self]
      simp only [he, zero_sub]
      exact (zw_smooth (X := X) A s (Sum.inr ⟨Y, hY⟩)).neg
    · simpa only [StepOn.phys, hY, dite_false] using
        (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : Fin m → ℝ => (0 : Amb n)))

private theorem tang_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p v : E → Amb n} (hp : ContDiff ℝ (⊤ : ℕ∞) p) (hv : ContDiff ℝ (⊤ : ℕ∞) v) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z => tang (p z) (v z)) := by
  unfold tang
  exact hv.sub ((hp.inner ℝ hv).smul hp)

private theorem fixed_smooth {m : ℕ} (A : Fin m → G' → Skew n)
    (s : StepState n G G') (x : G) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z =>
      X.cutA (X.turnSq (rotateSpins A z s.V) s.q x) •
        X.coord (rotateSpins A z s.V) s.q x) := by
  let p := fun z => (X.parent (rotateSpins A z s.V) x : Amb n)
  have hp : ContDiff ℝ (⊤ : ℕ∞) p := rotation_smooth A s.V _
  have hq : ContDiff ℝ (⊤ : ℕ∞) (fun _ : Fin m → ℝ => (s.q x : Amb n)) := contDiff_const
  have hnorm : ContDiff ℝ (⊤ : ℕ∞) (fun v : Amb n => ‖v‖ ^ 2) := contDiff_norm_sq ℝ
  have hc : ContDiff ℝ (⊤ : ℕ∞) (fun z => X.turnSq (rotateSpins A z s.V) s.q x) :=
    hnorm.comp (hq.sub hp)
  have hcut : ContDiff ℝ (⊤ : ℕ∞) X.cutA := by
    unfold StepOn.cutA Bg.descendingCutoff
    exact contDiff_const.sub (Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const _))
  exact (hcut.comp hc).smul (tang_smooth hp hq)

theorem affine_smooth {m : ℕ} (A : Fin m → G' → Skew n)
    (s : StepState n G G') (hG : X.T.IsCoarse X.g X.T') {Ag : ℕ → ℝ}
    (hg : X.g.IsRegular Ag) (h : RowOf G ⊕ G') :
    ContDiff ℝ (⊤ : ℕ∞) (fun z => X.affine {s with V := rotateSpins A z s.V} h) := by
  simp only [StepOn.affine, mul_smul]
  exact (phys_parent_smooth A s hG hg h).add
    (ContDiff.sum fun x _ => (fixed_smooth (X := X) A s x).const_smul _)

private theorem mean_smooth {m : ℕ} (A : Fin m → G' → Skew n)
    (s : StepState n G G') (hG : X.T.IsCoarse X.g X.T') {Ag : ℕ → ℝ}
    (hg : X.g.IsRegular Ag) (x : G) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z => X.mu {s with V := rotateSpins A z s.V} x) := by
  classical
  by_cases hx : x ∈ X.free s.B s.m
  · simp only [StepOn.mu, hx, dite_true, tangentMean, StepOn.matD, StepOn.matC]
    apply ContDiff.neg
    apply tang_smooth (rotation_smooth A s.V _)
    refine ContDiff.sum (s := (Finset.univ : Finset (X.free s.B s.m))) (fun y _ => ?_)
    exact (tang_smooth (rotation_smooth A s.V (X.T.blockOf X.g X.T' y))
      (ContDiff.sum (s := (Finset.univ : Finset (X.rows s.B s.m))) fun h _ =>
        (affine_smooth A s hG hg h).const_smul (X.rowK h y))).const_smul
          (X.covK s.B s.m x y)
  · simpa only [StepOn.mu, hx, dite_false] using
      (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : Fin m → ℝ => (0 : Amb n)))

/-- Arbitrary finite families of rotations have smooth residuals. -/
theorem residual_smooth {m : ℕ} (A : Fin m → G' → Skew n)
    (s : StepState n G G') (hG : X.T.IsCoarse X.g X.T') {Ag : ℕ → ℝ}
    (hg : X.g.IsRegular Ag) (h : RowOf G ⊕ G') :
    ContDiff ℝ (⊤ : ℕ∞) (fun z => X.resid {s with V := rotateSpins A z s.V} h) := by
  simp only [StepOn.resid, StepOn.affineAt]
  exact (ContDiff.sum fun x _ => (mean_smooth A s hG hg x).const_smul _).add
    (affine_smooth A s hG hg h)

end SigmaModel.FarResidual
