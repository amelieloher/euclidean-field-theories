module

public import Phi44.Proofs.S1011.Cov.SpinLimit
public import Phi44.Proofs.S1011.Cov.RiemannLimit

/-! Riemann convergence of the normalized grid averages on the momentum torus. -/

namespace Phi44.Proofs

open Filter MeasureTheory UnitAddTorus Set
open scoped Topology

private theorem grid_angle (N : ℕ) [NeZero N] (j : TorusSite N) :
    covariance_momentumQuotient (torusMomentum j) = fun k =>
      (((j k).val / (N : ℝ) : ℝ) : UnitAddCircle) := by
  funext k
  unfold covariance_momentumQuotient torusMomentum
  congr 1
  field_simp [Real.pi_ne_zero]

private theorem finEquiv_val (n : ℕ) [NeZero n] (a : Fin n) : ((ZMod.finEquiv n) a).val = a.val := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => rfl

/-- The arithmetic grid measure converges against each continuous test on the torus. -/
public theorem covariance_grid_average_tendsto (hR : RiemannSum.ofCellOscillation.Stmt)
    {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) [∀ M, NeZero (n M)]
    (F : C(UnitAddTorus (Fin 4), ℝ)) :
    Tendsto (fun M => (n M : ℝ)⁻¹ ^ 4 *
      ∑ j : TorusSite (n M), F (covariance_momentumQuotient (torusMomentum j))) atTop
      (𝓝 (∫ p, F p)) := by
  let f (x : Fin 4 → ℝ) := F (fun i => (x i : UnitAddCircle))
  have hfc : Continuous f := F.continuous.comp (continuous_pi fun i =>
    (AddCircle.continuous_mk' (p := (1 : ℝ))).comp (continuous_apply i))
  have h := (covariance_grid_riemann_tendsto hR (0 : Fin 4 → ℝ) zero_lt_one hfc.continuousOn).comp hn
  have ht : (∫ x in Icc (0 : Fin 4 → ℝ) (fun k => (0 : Fin 4 → ℝ) k + 1), f x) = ∫ p, F p := by
    calc
      _ = ∫ x in {x : Fin 4 → ℝ | ∀ i, x i ∈ Ioc ((0 : Fin 4 → ℝ) i) ((0 : Fin 4 → ℝ) i + 1)}, f x := by
        apply setIntegral_congr_set
        have hbox : {x : Fin 4 → ℝ | ∀ i, x i ∈ Ioc ((0 : Fin 4 → ℝ) i) ((0 : Fin 4 → ℝ) i + 1)} =
            Set.univ.pi (fun i => Ioc ((0 : Fin 4 → ℝ) i) ((0 : Fin 4 → ℝ) i + 1)) := by
          ext x
          exact Set.mem_univ_pi.symm
        rw [hbox]
        simpa only [volume_pi] using
          (Measure.univ_pi_Ioc_ae_eq_Icc (α := fun _ : Fin 4 => ℝ) (μ := fun _ => volume) (f := (0 : Fin 4 → ℝ))
            (g := fun k => (0 : Fin 4 → ℝ) k + 1)).symm
      _ = _ := by
        refine (UnitAddTorus.integral_preimage (⇑F) (0 : Fin 4 → ℝ)).symm.trans ?_
        congr 1
        change Measure.pi (fun _ : Fin 4 => AddCircle.haarAddCircle (T := (1 : ℝ))) = _
        rw [volume_pi]
        congr 1
        funext i
        simp only [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
  rw [ht] at h
  refine h.congr fun M => ?_
  simp only [Function.comp_apply, one_div, Pi.zero_apply, zero_add, smul_eq_mul, ← div_eq_inv_mul]
  congr 1
  let e : (Fin 4 → Fin (n M)) ≃ TorusSite (n M) :=
    Equiv.piCongrRight fun _ => (ZMod.finEquiv (n M)).toEquiv
  apply Fintype.sum_equiv e
  intro j
  rw [grid_angle]
  congr 1
  funext k
  change ((j k).val : ℝ) / (n M : ℝ) = ((ZMod.finEquiv (n M) (j k)).val : ℝ) / (n M : ℝ)
  rw [finEquiv_val]

end Phi44.Proofs
