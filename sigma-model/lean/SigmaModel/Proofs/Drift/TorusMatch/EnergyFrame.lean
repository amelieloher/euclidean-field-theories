module

public import SigmaModel.Proofs.Drift.TorusMatch.EnergyPath
import all SigmaModel.Proofs.Drift.TorusMatch.EnergyPath
public import SigmaModel.Proofs.Drift.TorusMatch.MovingTaylor
public import SigmaModel.Proofs.Drift.TorusMatch.FrameSample
import all SigmaModel.Proofs.Drift.TorusMatch.SampleCongr
import all SigmaModel.Proofs.Drift.TorusMatch.DiagonalTaylor
import all SigmaModel.Proofs.Step.LowExpansion.JointTaylor

/-!
# Moving-frame Taylor comparison of the kinetic energy, L2243
-/

public section

namespace SigmaModel.DriftTorusMatch

open Classical Filter Asymptotics LowExpansionAux LowExpansionAux.FormalInput
open scoped Topology

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y]

omit [Fintype X] in
private theorem joint_energy_smooth {n : ℕ} (I : FormalInput X Y)
    (φ : ℝ → Leg X Y → Amb n) (hφ : ∀ a, ContDiffAt ℝ 7 (fun t => φ t a) 0)
    (y : Y) :
    ContDiffAt ℝ 7 (fun z : ℝ × ℝ => pathEnergy I (φ z.2) y z.1) (0,0) := by
  have ho (x : Y) :
      ContDiffAt ℝ 7 (fun z : ℝ × ℝ => pathOut (φ z.2) x z.1) (0,0) := by
    have h₁ : ContDiffAt ℝ 7 (fun z : ℝ × ℝ => φ z.2 Leg.pole) (0,0) :=
      (hφ Leg.pole).comp ((0:ℝ),0) contDiffAt_snd
    have h₂ : ContDiffAt ℝ 7 (fun z : ℝ × ℝ => φ z.2 (.out x)) (0,0) :=
      (hφ (Leg.out x)).comp ((0:ℝ),0) contDiffAt_snd
    have hi := ContDiffAt.inner ℝ h₂ h₂
    have hs : ContDiffAt ℝ 7 (fun z : ℝ × ℝ =>
        1-z.1^2*inner ℝ (φ z.2 (.out x)) (φ z.2 (.out x))) (0,0) := by fun_prop
    have hs' := hs.sqrt (by norm_num)
    unfold pathOut
    fun_prop
  have hd (r : RowOf Y) :
      ContDiffAt ℝ 7 (fun z : ℝ × ℝ => pathDual I (φ z.2) r z.1) (0,0) := by
    unfold pathDual pathApply
    simp only [tsum_fintype]
    exact ContDiffAt.sum fun x _ => (ho x).const_smul (I.rows' r x)
  unfold pathEnergy
  simp only [tsum_fintype]
  exact contDiffAt_const.mul (ContDiffAt.sum fun r _ =>
    contDiffAt_const.mul (ContDiffAt.inner ℝ (hd r) (hd r)))

private theorem energy_polynomial_remainder {n : ℕ} (I : FormalInput X Y)
    (φ : ℝ → Leg X Y → Amb n)
    (hφ : ∀ a, ContDiffAt ℝ 7 (fun t => φ t a) 0)
    (hframe : ∀ᶠ t : ℝ in 𝓝 0, inner ℝ (φ t Leg.pole) (φ t Leg.pole) = 1 ∧
      ∀ y, inner ℝ (φ t Leg.pole) (φ t (.out y)) = 0)
    (y : Y) :
    (fun t => pathEnergy I (φ t) y t -
      ∑ j ∈ Finset.range 5, t^j*(PowerSeries.coeff j (I.energyAt y)).eval (φ t))
        =O[𝓝 0] (fun t => t^5) := by
  let H (t x : ℝ) := pathEnergy I (φ x) y t
  have hH : ContDiffAt ℝ (4+1 : ℕ) (Function.uncurry H) (0,0) :=
    (joint_energy_smooth I φ hφ y).of_le (by norm_num)
  have h := diagonal_taylor_remainder hH
  refine h.congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [hframe] with g hg
  have ht := path_energy_taylor I (φ g) hg.1 hg.2 y
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [(ht.coeff j (by have := Finset.mem_range.mp hj; omega)).2]
  unfold H
  ring

private theorem reduce_energy_remainder {n : ℕ} (I : FormalInput X Y)
    (φ : ℝ → Leg X Y → Amb n) (hφ : ∀ a, ContDiffAt ℝ 7 (fun t => φ t a) 0)
    (hframe : ∀ᶠ t : ℝ in 𝓝 0, inner ℝ (φ t Leg.pole) (φ t Leg.pole) = 1 ∧
      ∀ y, inner ℝ (φ t Leg.pole) (φ t (.out y)) = 0)
    (y : Y)
    (hZ : ∀ᶠ t : ℝ in 𝓝 0, ∀ j ∈ ({0,1,3} : Finset ℕ),
      (PowerSeries.coeff j (I.energyAt y)).eval (φ t) = 0) :
    (fun t => pathEnergy I (φ t) y t -
      t^2*(PowerSeries.coeff 2 (I.energyAt y)).eval (φ t) -
      t^4*(PowerSeries.coeff 4 (I.energyAt y)).eval (φ t))
        =O[𝓝 0] (fun t => t^5) := by
  have h := energy_polynomial_remainder I φ hφ hframe y
  refine h.congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [hZ] with g hg
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,hg 0 (by decide),
    hg 1 (by decide),hg 3 (by decide)]
  ring

/-- The second and fourth kinetic coefficients have the same change of
chart as the singleton cumulants. -/
theorem energy_frame_remainder {n : ℕ} (I : FormalInput X Y)
    (e : Amb n) (he : inner ℝ e e = 1) (v : Y → Amb n)
    (hv : ∀ y, inner ℝ e (v y) = 0) (o y : Y)
    (hZ : ∀ j ∈ ({0,1,3} : Finset ℕ),
      (PowerSeries.coeff j (I.energyAt y)).eval (legValue e v 0) = 0)
    (hZ' : ∀ᶠ g : ℝ in 𝓝 0, ∀ j ∈ ({0,1,3} : Finset ℕ),
      (PowerSeries.coeff j (I.energyAt y)).eval (movingLegs e v 0 o g) = 0) :
    (fun g => (PowerSeries.coeff 2 (I.energyAt y)).eval (legValue e v 0) +
        g^2*(PowerSeries.coeff 4 (I.energyAt y)).eval (legValue e v 0) -
        ((PowerSeries.coeff 2 (I.energyAt y)).eval (movingLegs e v 0 o g) +
          g^2*(PowerSeries.coeff 4 (I.energyAt y)).eval (movingLegs e v 0 o g)))
      =O[𝓝[≠] (0:ℝ)] (fun g => g^3) := by
  have hs (a : Leg X Y) : ContDiffAt ℝ 7 (fun t => movingLegs e v 0 o t a) 0 := by
    cases a with
    | pole => exact chartSpin_smooth e (v o) 7
    | out z => exact anchorField_smooth e (v o) (v z) 7
    | noise z => exact contDiffAt_const
  have h₁ := reduce_energy_remainder I (fun _ => legValue e v 0)
    (fun _ => contDiffAt_const) (Eventually.of_forall fun _ => ⟨he,hv⟩) y
    (Eventually.of_forall fun _ => hZ)
  have h₂ := reduce_energy_remainder I (movingLegs e v 0 o) hs
    (moving_legs_tangent e he v hv 0 o) y hZ'
  apply bigO_cancel_pow (k := 2)
  refine (h₂.sub h₁).congr' ?_ EventuallyEq.rfl
  filter_upwards [chart_small v,Filter.eventually_all.mpr (fun z => anchorCos_near (v o) (v z))]
    with g hg hc
  have hout (z : Y) : pathOut (legValue (X := X) e v 0) z g =
      pathOut (movingLegs (X := X) e v 0 o g) z g := by
    rw [pathOut_read]
    unfold movingLegs
    rw [pathOut_read]
    exact (moving_chart_read he (hv o) (hv z) (hg o) (hg z) (hc z)).symm
  have hpath : pathEnergy I (movingLegs e v 0 o g) y g =
      pathEnergy I (legValue e v 0) y g := by
    unfold pathEnergy pathDual pathApply
    simp_rw [hout]
  rw [hpath]
  ring

end SigmaModel.DriftTorusMatch
