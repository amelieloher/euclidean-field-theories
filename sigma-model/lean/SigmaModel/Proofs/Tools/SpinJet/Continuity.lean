module

public import SigmaModel.Defs.Exp.Regular
public import SigmaModel.Proofs.Obs.Jets.RotationDerivOfSpinJet
public import SigmaModel.Proofs.Obs.Jets.LiftedChart
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! Smoothness and continuity from rotation tests on a finite spin configuration.
Use the normed-space-valued extension of AmbientSmooth.proof for local charts and
the continuity consequence for observables (L1538).
-/

public section

namespace SigmaModel.Tools

open Bg ObsJets ContinuousLinearMap Filter
open scoped Topology

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

private theorem smooth_rotation_pullback {ι : Type*} [Fintype ι] {n r m : ℕ}
    {w : ι → ℝ} (hw : ∀ i, 0 < w i) (q : Config ι n) (f : (ι → Amb n) → W)
    (hf : ContDiffAt ℝ r (f ∘ moveSpins w q) 0) (A : Fin m → ι → Skew n) :
    ContDiffAt ℝ r (fun z : Fin m → ℝ => f fun i => (rotateSpins A z q i : Amb n)) 0 := by
  let B := fun i => parameterGenerator (fun j => A j i) (w i)⁻¹
  let T := fun (z : Fin m → ℝ) i => rotationChart (w i) (q i) (B i) z
  have hT0 : T 0 = 0 := funext fun i => rotationChart_zero _ _ _
  have hT : ContDiffAt ℝ r T 0 := contDiffAt_pi.mpr fun i => rotationChart_smooth _ _ _
  have h : ContDiffAt ℝ r (f ∘ moveSpins w q) (T 0) := by rwa [hT0]
  apply (h.comp 0 hT).congr_of_eventuallyEq
  have he (i : ι) := rotationChart_spec (hw i) (q i) (B i)
    (parameterGenerator_skew (fun j => A j i) _)
  filter_upwards [Filter.eventually_all.mpr he] with z hz
  apply congrArg f
  funext i
  change (rotateSpins A z q i : Amb n) = normalizeVector ((q i : Amb n) + w i • T z i)
  rw [hz i, rotateSpins_ambient, rotated]
  dsimp only [B]
  rw [parameterGenerator_apply, Finset.smul_sum]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_smul, mul_left_comm, mul_inv_cancel₀ (hw i).ne', mul_one]

private theorem all_rotations_smooth_horizontal {ι : Type*} [Fintype ι] {n r : ℕ}
    (w : ι → ℝ) (q : Config ι n) (f : (ι → Amb n) → W)
    (hf : ∀ (m : ℕ) (A : Fin m → ι → Skew n),
      ContDiffAt ℝ r (fun z : Fin m → ℝ => f fun i => (rotateSpins A z q i : Amb n)) 0) :
    ContDiffAt ℝ r (fun v => f fun i => rotated (w i) (q i) (siteLift q i) v) 0 := by
  classical
  let V := ι → Amb n
  let m := Module.finrank ℝ V
  let L : (Fin m → ℝ) ≃L[ℝ] V := ContinuousLinearEquiv.ofFinrankEq (by simp [m])
  let v : Fin m → V := fun j => L (Pi.single j 1)
  have hL (z : Fin m → ℝ) : directionSum v z = L z := by
    have hz : ∑ j, z j • Pi.single j (1 : ℝ) = z := by
      funext j
      rw [Finset.sum_apply]
      have hs (i : Fin m) : (z i • Pi.single i (1 : ℝ)) j = Pi.single i (z i) j := by
        by_cases h : j = i
        · subst j
          simp
        · simp [h]
      simp only [hs, Finset.sum_pi_single, Finset.mem_univ, ite_true]
    calc
      _ = ∑ j, z j • L (Pi.single j 1) := directionSum_apply v z
      _ = L (∑ j, z j • Pi.single j (1 : ℝ)) := by simp only [map_sum, map_smul]
      _ = L z := congrArg (fun t => L t) hz
  let R := fun x : V => f fun i => rotated (w i) (q i) (siteLift q i) x
  have he : R ∘ L = fun z : Fin m → ℝ => f fun i =>
      (rotateSpins (liftDirections w q v) z q i : Amb n) := by
    funext z
    apply congrArg f
    funext i
    exact hL z ▸ rotated_directionSum w q v z i
  have hR : ContDiffAt ℝ r (R ∘ L) (L.symm 0) := by
    simpa only [he, map_zero] using hf m (liftDirections w q v)
  have h := hR.comp 0 L.symm.contDiff.contDiffAt
  convert h using 1
  funext x
  exact (congrArg R (L.apply_symm_apply x)).symm

/-- The ambient chart and all rotation pullbacks have equivalent finite-order smoothness. -/
theorem ambientSmooth_of_rotations {ι : Type*} [Fintype ι] {n r : ℕ}
    (w : ι → ℝ) (q : Config ι n) (f : (ι → Amb n) → W) (hw : ∀ i, 0 < w i) :
    ContDiffAt ℝ r (f ∘ moveSpins w q) 0 ↔
      ∀ (m : ℕ) (A : Fin m → ι → Skew n),
        ContDiffAt ℝ r (fun z => f fun i => (rotateSpins A z q i : Amb n)) 0 := by
  refine ⟨fun hf m A => smooth_rotation_pullback hw q f hf A, ?_⟩
  intro h
  let V := ι → Amb n
  let E : V ≃L[ℝ] V := ContinuousLinearEquiv.refl ℝ V
  let g := liftedChart w q
  let S := f ∘ moveSpins w q
  let R := fun v : V => f fun i => rotated (w i) (q i) (siteLift q i) v
  have hR : ContDiffAt ℝ r R 0 := all_rotations_smooth_horizontal w q f h
  have hg : ContDiffAt ℝ (r + 1 : ℕ) g 0 := liftedChart_smooth w q
  have hD : HasFDerivAt g (E : V →L[ℝ] V) 0 := liftedChart_hasFDerivAt hw q
  have hn : ((r + 1 : ℕ) : WithTop ℕ∞) ≠ 0 := by positivity
  let k := hg.localInverse hD hn
  have hg0 : g 0 = 0 := liftedChart_zero _ _
  have hk0 : k 0 = 0 := by simpa only [hg0] using hg.localInverse_apply_image hD hn
  have hk : ContDiffAt ℝ r k 0 := by
    have hh := hg.to_localInverse hD hn
    rw [hg0] at hh
    exact hh.of_le (by exact_mod_cast Nat.le_succ r)
  have hki : g ∘ k =ᶠ[𝓝 0] id := by
    have he := (hg.hasStrictFDerivAt' hD hn).eventually_right_inverse
    change ∀ᶠ y in 𝓝 (g 0), g (k y) = y at he
    rw [hg0] at he
    exact he
  have he : S ∘ g =ᶠ[𝓝 0] R := (liftedChart_spec hw q).fun_comp f
  have hke : S =ᶠ[𝓝 0] R ∘ k := by
    have hkt : Tendsto k (𝓝 0) (𝓝 0) := by
      simpa only [hk0] using hk.continuousAt.tendsto
    filter_upwards [he.comp_tendsto hkt, hki] with x hx hix
    change g (k x) = x at hix
    exact (congrArg S hix).symm.trans hx
  exact ((show ContDiffAt ℝ r R (k 0) by rwa [hk0]).comp 0 hk).congr_of_eventuallyEq hke

end SigmaModel.Tools
