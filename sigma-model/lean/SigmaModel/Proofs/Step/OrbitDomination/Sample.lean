module

public import SigmaModel.Proofs.Step.OrbitDomination.Chart

/-! Exact chart representation of the moved integrand (L1818–L1823).
The additional radial cutoff is one wherever the original angle cutoff is nonzero. -/

public section

namespace SigmaModel.OrbitDomination

open GaussianCoordinates
open scoped Matrix

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')
  (x : G) (Q : Finset G)

noncomputable abbrev movedSample (V : Config G' n)
    (Z : X.free (X.regionOf x Q) ∅ × Fin n → ℝ) : Config G n :=
  X.sample (X.regionOf x Q) ∅ V (fun y => X.parent V y) Z

@[expose] noncomputable def movedCoord (V : Config G' n)
    (Z : X.free (X.regionOf x Q) ∅ × Fin n → ℝ)
    (y : angleSites X x Q) : Amb n :=
  let B := X.regionOf x Q
  tangentSample (fun a : X.free B ∅ => X.parent V a)
    (fun a => X.mu ⟨B, ∅, V, X.withFixed B ∅ V (fun y => X.parent V y)⟩ a)
    X.eps Z ⟨y, angleSites_free X x Q y⟩

private theorem coord_tangent (V : Config G' n)
    (Z : X.free (X.regionOf x Q) ∅ × Fin n → ℝ) (y : angleSites X x Q) :
    movedCoord X x Q V Z y ∈ Bg.SpinTangent (X.parent V y) := by
  classical
  have hy := angleSites_free X x Q y
  unfold movedCoord tangentSample
  apply Submodule.add_mem
  · simp only [StepOn.mu, hy, dite_true, tangentMean]
    exact Submodule.neg_mem _ (tang_mem _ _)
  · exact Submodule.smul_mem _ _ (tang_mem _ _)

private theorem sample_eq_chart (V : Config G' n)
    (Z : X.free (X.regionOf x Q) ∅ × Fin n → ℝ) (y : G)
    (hy : y ∈ Q ∨ y ∈ angleSites X x Q) :
    movedSample X x Q V Z y = chartConfig X x Q V (movedCoord X x Q V Z) y := by
  classical
  by_cases h : y ∈ angleSites X x Q
  · have hfree := angleSites_free X x Q ⟨y, h⟩
    simp only [movedSample, StepOn.sample, hfree, dite_true, chartConfig, h, movedCoord]
  · have hfree : y ∉ X.free (X.regionOf x Q) ∅ := by
      intro hh
      exact h (free_mem_angle X x Q (hy.resolve_right h) hh)
    simp [movedSample, StepOn.sample, hfree, StepOn.withFixed, chartConfig, h]

private theorem att_eq_chart (V : Config G' n)
    (Z : X.free (X.regionOf x Q) ∅ × Fin n → ℝ) :
    X.att ⟨X.regionOf x Q, ∅, V, movedSample X x Q V Z⟩ (X.placeOf x Q) =
      X.att ⟨X.regionOf x Q, ∅, V, chartConfig X x Q V (movedCoord X x Q V Z)⟩
        (X.placeOf x Q) := by
  classical
  change (∏ y ∈ angleSites X x Q, X.cutB (X.turnSq V (movedSample X x Q V Z) y)) =
    ∏ y ∈ angleSites X x Q,
      X.cutB (X.turnSq V (chartConfig X x Q V (movedCoord X x Q V Z)) y)
  apply Finset.prod_congr rfl
  intro y hy
  unfold StepOn.turnSq
  rw [sample_eq_chart X x Q V Z y (Or.inr hy)]

private theorem masked_eq_chart (V : Config G' n)
    (Z : X.free (X.regionOf x Q) ∅ × Fin n → ℝ) (E : Finset (EdgeOf G))
    (f : Config G n → 𝕜) (hs : X.T.sites E ⊆ Q) (hf : DependsOn f (X.T.sites E : Set G)) :
    X.movedIntegrand x Q E f V Z =
      let s : StepState n G G' := ⟨X.regionOf x Q, ∅, V,
        chartConfig X x Q V (movedCoord X x Q V Z)⟩
      ((X.att s (X.placeOf x Q) * X.graphMask s E : ℝ) : 𝕜) * f s.q := by
  classical
  have hq (y : G) (hy : y ∈ X.T.sites E) :=
    sample_eq_chart X x Q V Z y (Or.inl (hs hy))
  have he : X.graphMask ⟨X.regionOf x Q, ∅, V, movedSample X x Q V Z⟩ E =
      X.graphMask ⟨X.regionOf x Q, ∅, V, chartConfig X x Q V (movedCoord X x Q V Z)⟩ E := by
    rw [graphMask_empty, graphMask_empty]
    apply Finset.prod_congr rfl
    intro e he
    unfold Periods.diff
    rw [hq _ (Finset.mem_union_right _ (Finset.mem_image_of_mem X.T.tip he)),
      hq _ (Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst he))]
  change ((X.att ⟨X.regionOf x Q, ∅, V, movedSample X x Q V Z⟩ (X.placeOf x Q) *
    X.graphMask ⟨X.regionOf x Q, ∅, V, movedSample X x Q V Z⟩ E : ℝ) : 𝕜) *
    f (movedSample X x Q V Z) = _
  rw [att_eq_chart X x Q V Z, he, hf (fun y hy => hq y hy)]

private theorem chart_coord_small (T : Sph n) (w : Amb n)
    (hw : w ∈ Bg.SpinTangent T) (hc : ‖(chartSpin T w : Amb n) - T‖ ≤ 1 / 8) :
    ‖w‖ ≤ 1 / 8 := by
  have ht := tang_eq_self T ⟨w, hw⟩
  change tang (T : Amb n) w = w at ht
  have hdom : ‖tang (T : Amb n) w‖ ≤ 1 := by
    by_contra! h
    rw [chartSpin, dite_eq_right (not_le.mpr h)] at hc
    change ‖-(T : Amb n) - T‖ ≤ 1 / 8 at hc
    rw [show -(T : Amb n) - T = (-2 : ℝ) • (T : Amb n) by module,
      norm_smul, norm_eq_of_mem_sphere] at hc
    norm_num at hc
  have hproj : tangL (T : Amb n) ((chartSpin T w : Amb n) - T) = w := by
    rw [map_sub]
    change tang (T : Amb n) (chartSpin T w : Amb n) - tang (T : Amb n) T = w
    rw [TransferSmooth.tang_chartSpin T w hdom, ht]
    simp [tang, norm_eq_of_mem_sphere]
  rw [← hproj]
  exact (DensityTransferBound.tang_norm_le T _).trans hc

private theorem coord_small (hK : 0 < X.Kc * X.u) (hcap : 3 * X.Kc * X.u ≤ 1 / 8)
    (V : Config G' n) (Z : X.free (X.regionOf x Q) ∅ × Fin n → ℝ)
    (h : X.att ⟨X.regionOf x Q, ∅, V, movedSample X x Q V Z⟩ (X.placeOf x Q) ≠ 0)
    (y : angleSites X x Q) : ‖movedCoord X x Q V Z y‖ ≤ 1 / 8 := by
  classical
  have hs := IntegrandBounded.att_small X (X.regionOf x Q) ∅ V hK h
  have hsq := hs y (angleSites_free X x Q y) (Finset.mem_filter.mp y.property).2
  have hc : ‖(movedSample X x Q V Z y : Amb n) - X.parent V y‖ ≤
      3 * X.Kc * X.u :=
    (sq_le_sq₀ (norm_nonneg _) (by linarith : 0 ≤ 3 * X.Kc * X.u)).mp hsq
  have he := sample_eq_chart X x Q V Z y (Or.inr y.property)
  rw [he, chartConfig, dite_eq_left y.property] at hc
  exact chart_coord_small _ _ (coord_tangent X x Q V Z y) (hc.trans hcap)

theorem chartIntegrand_eq {P : Type*} [NormedAddCommGroup P]
    (V : P → Config G' n) (E : Finset (EdgeOf G)) (f : Config G n → 𝕜)
    (hs : X.T.sites E ⊆ Q) (hf : DependsOn f (X.T.sites E : Set G))
    (hK : 0 < X.Kc * X.u) (hcap : 3 * X.Kc * X.u ≤ 1 / 8)
    (z : P) (Z : X.free (X.regionOf x Q) ∅ × Fin n → ℝ) :
    chartIntegrand X x Q V E f (z, movedCoord X x Q (V z) Z) =
      X.movedIntegrand x Q E f (V z) Z := by
  classical
  let w := movedCoord X x Q (V z) Z
  have he := masked_eq_chart X x Q (V z) Z E f hs hf
  dsimp only at he
  have he' : chartIntegrand X x Q V E f (z, w) =
      if ‖w‖ < 1 / 2 then
        (radialMask X x Q w : 𝕜) * X.movedIntegrand x Q E f (V z) Z else 0 := by
    unfold chartIntegrand
    dsimp only
    split_ifs
    · rw [he]
    · rfl
  rw [he']
  by_cases h : X.att ⟨X.regionOf x Q, ∅, V z, movedSample X x Q (V z) Z⟩
      (X.placeOf x Q) = 0
  · have hzero : X.movedIntegrand x Q E f (V z) Z = 0 := by
      unfold StepOn.movedIntegrand
      change ((X.att ⟨X.regionOf x Q, ∅, V z, movedSample X x Q (V z) Z⟩
        (X.placeOf x Q) * _ : ℝ) : 𝕜) * _ = 0
      simp [h]
    simp [hzero]
  · have hw (y : angleSites X x Q) : ‖w y‖ ≤ 1 / 8 :=
      coord_small X x Q hK hcap (V z) Z h y
    have hnorm : ‖w‖ ≤ 1 / 8 :=
      (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8)).mpr hw
    have hr : radialMask X x Q w = 1 := by
      unfold radialMask
      apply Finset.prod_eq_one
      intro y _
      exact cutoff_one (by norm_num) (by nlinarith [hw y, norm_nonneg (w y)])
    have hlt : ‖w‖ < 1 / 2 := hnorm.trans_lt (by norm_num)
    rw [ite_eq_left hlt, hr, RCLike.ofReal_one, one_mul]

end SigmaModel.OrbitDomination

