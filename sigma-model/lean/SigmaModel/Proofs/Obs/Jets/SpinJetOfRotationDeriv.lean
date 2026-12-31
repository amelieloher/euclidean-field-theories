module

public import SigmaModel.Proofs.Obs.Jets.RotationDerivOfSpinJet
public import SigmaModel.Proofs.Obs.Jets.LiftedChart
public import SigmaModel.Proofs.Obs.Jets.InverseJet

/-!
# SpinJetOfRotationDeriv

The horizontal generator at L1818 turns arbitrary unit ambient directions into the allowed
rotation directions of L1074–L1078. The inverse chain rule controls the normalized spin jet.
-/

public section

namespace SigmaModel

open Bg ObsJets ContinuousLinearMap Filter
open scoped Topology

private theorem bounded_horizontal_rotation {ι : Type*} [Fintype ι] {n r : ℕ}
    {w : ι → ℝ} (hw : ∀ i, 0 < w i) (q : Config ι n) (f : (ι → Amb n) → ℝ) {N : ℝ}
    (hN : 0 ≤ N) (hf : ContDiffAt ℝ r (f ∘ moveSpins w q) 0)
    (hA : ∀ m ≤ r, ∀ A : Fin m → ι → Skew n,
      (∀ j i v, ‖Matrix.toEuclideanLin (A j i : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ w i * ‖v‖) →
      |iteratedFDeriv ℝ m (fun z : Fin m → ℝ => f fun i => (rotateSpins A z q i : Amb n)) 0
        (fun j => Pi.single j 1)| ≤ N) :
    ∀ j ≤ r, ‖iteratedFDeriv ℝ j ((f ∘ moveSpins w q) ∘ liftedChart w q) 0‖ ≤ N := by
  intro j hj
  let R := fun v => f fun i => rotated (w i) (q i) (siteLift q i) v
  have he : R =ᶠ[𝓝 0] (f ∘ moveSpins w q) ∘ liftedChart w q :=
    (liftedChart_spec hw q).symm.fun_comp f
  have hj' : (j : WithTop ℕ∞) ≤ r := by exact_mod_cast hj
  have hf' : ContDiffAt ℝ j (f ∘ moveSpins w q) (liftedChart w q 0) := by
    simpa only [liftedChart_zero] using hf.of_le hj'
  have hr : ContDiffAt ℝ j R 0 :=
    (hf'.comp 0 (liftedChart_smooth w q)).congr_of_eventuallyEq he
  rw [← (Filter.EventuallyEq.iteratedFDeriv ℝ he j).eq_of_nhds]
  apply multilinear_norm_le hN
  intro v hv
  let L := directionSum v
  have hs := iterated_linear_precomp L (f := R) (j := j) (x := 0)
    (by simpa only [map_zero] using hr)
  have hS := DFunLike.congr_fun hs (fun j => Pi.single j (1 : ℝ))
  simp only [map_zero, ContinuousMultilinearMap.compContinuousLinearMap_apply, L,
    directionSum_single] at hS
  have hfun : R ∘ L = fun z : Fin j → ℝ => f fun i =>
      (rotateSpins (liftDirections w q v) z q i : Amb n) :=
    funext fun z => congrArg f (funext fun i => rotated_directionSum w q v z i)
  rw [← hS, hfun, Real.norm_eq_abs]
  exact hA j hj _ (liftDirections_bound hw q v hv)

private theorem spinJetOfRotationDeriv_core : SpinJetOfRotationDeriv.Stmt := by
  intro r
  obtain ⟨D, hD, hd⟩ := liftedChart_bound r
  obtain ⟨C, hC, hc⟩ := inverse_chart_jet_bound r D hD
  refine ⟨(r + 1 : ℕ) * C, by positivity, ?_⟩
  intro ι _ n w K N q f hK hw hf hA
  have hKp : 0 < K := zero_lt_one.trans_le hK
  let u : ι → ℝ := fun i => w i * K⁻¹
  have hu (i : ι) : 0 < u i ∧ u i ≤ 1 :=
    ⟨mul_pos (hw i).1 (inv_pos.mpr hKp),
      (mul_le_mul_of_nonneg_right (hw i).2 (by positivity)).trans_eq (mul_inv_cancel₀ hKp.ne')⟩
  have hN : 0 ≤ N :=
    (abs_nonneg _).trans (hA 0 (Nat.zero_le r) (fun j => Fin.elim0 j) (fun j => Fin.elim0 j))
  have hu' (i : ι) : u i ≤ w i := mul_le_of_le_one_right (hw i).1.le (inv_le_one_of_one_le₀ hK)
  have hfu : ContDiffAt ℝ r (f ∘ moveSpins u q) 0 := spin_scale K⁻¹ w q f hf
  have hrot := bounded_horizontal_rotation (fun i => (hu i).1) q f hN hfu
    (fun m hm A hAu => hA m hm A fun j i v =>
      (hAu j i v).trans (mul_le_mul_of_nonneg_right (hu' i) (norm_nonneg v)))
  have hj := hc (f ∘ moveSpins u q) (liftedChart u q) N hN hfu (liftedChart_smooth u q)
    (liftedChart_zero _ _) (liftedChart_hasFDerivAt (fun i => (hu i).1) q).fderiv
    (hd hu q) hrot
  have hujet : spinJetNorm r u q f ≤ (r + 1 : ℕ) * (C * N) :=
    jet_le_of_derivatives r (f ∘ moveSpins u q) 0 (C * N) hj
  have hw' : (fun i => u i * K) = w := funext fun i => by
    dsimp [u]
    rw [mul_assoc, inv_mul_cancel₀ hKp.ne', mul_one]
  have hscale := SpinJetChangeWeights.proof n r u (fun _ => K) q f K hK
    (fun _ => abs_of_nonneg hKp.le |>.le) hfu
  rw [hw'] at hscale
  calc
    _ ≤ K ^ r * spinJetNorm r u q f := hscale
    _ ≤ K ^ r * ((r + 1 : ℕ) * (C * N)) := mul_le_mul_of_nonneg_left hujet (by positivity)
    _ = _ := by ring

theorem SpinJetOfRotationDeriv.proof : SpinJetOfRotationDeriv.Stmt :=
  spinJetOfRotationDeriv_core

end SigmaModel
