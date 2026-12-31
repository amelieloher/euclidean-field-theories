module

public import SigmaModel.Proofs.Drift.FoldedJets.ScaledPathEnergy
public import SigmaModel.Proofs.Drift.FoldedJets.CommonMean
import all SigmaModel.Proofs.Drift.Finite.PartitionJets
import SigmaModel.Proofs.Drift.FiniteJoint.Ray

/-!
# Coarse energy in the squared chart scale, L2221 and L2264–2271.
-/

@[expose] public section

namespace SigmaModel.DriftFoldedJets

open DriftFinite LowExpansionAux LowExpansionAux.FormalInput

noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup X] [AddCommGroup Y]
    {d : ℕ} (I : SigmaModel.FormalInput X Y) (v : Y → Amb d)

def coarseTime (t : ℝ) : ℝ :=
  (∑ r : RowOf Y, (‖∑ y, I.rows' r y • v y‖^2 +
    t * (∑ y, I.rows' r y * (‖v y‖^2/(1+height (t*‖v y‖^2))))^2))/2

omit [AddCommGroup Y] in
private theorem lift_tail_sum (r : Y → ℝ) :
    (∑ y, r y • liftTail (v y)) = liftTail (∑ y, r y • v y) := by
  ext i
  cases i using Fin.cases
  · simp [liftTail]
  · simp [liftTail]

omit [Fintype X] in
theorem coarse_time_eq (g : ℝ) : scaledCoarse I v g = coarseTime I v (g^2) := by
  unfold scaledCoarse coarseTime
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  unfold outBase
  simp only [smul_add, Finset.sum_add_distrib, smul_smul, ← Finset.sum_smul]
  rw [lift_tail_sum v]
  have hp : inner ℝ (pole d) (liftTail (∑ y, I.rows' r y • v y)) = 0 := by
    rw [pole_inner]
    rfl
  have he : ‖pole d‖ = 1 := by simp [pole]
  rw [norm_add_sq_real, real_inner_smul_left, hp, mul_zero, mul_zero, add_zero,
    norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]
  have hn (u : Amb d) : ‖liftTail u‖^2 = ‖u‖^2 := by
    rw [← real_inner_self_eq_norm_sq, lift_tail_inner, real_inner_self_eq_norm_sq]
  rw [hn]
  have hh : (∑ y, I.rows' r y * (-g * ‖v y‖^2 / (1+height (g^2*‖v y‖^2)))) =
      -g * ∑ y, I.rows' r y * (‖v y‖^2/(1+height (g^2*‖v y‖^2))) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [hh]
  ring

omit [Fintype X] in
theorem coarse_time_smooth {r : ℕ∞} : ContDiff ℝ r (coarseTime I v) := by
  unfold coarseTime
  apply ContDiff.div_const
  apply ContDiff.sum
  intro r' _
  apply ContDiff.add contDiff_const
  apply ContDiff.mul contDiff_id
  apply ContDiff.pow
  apply ContDiff.sum
  intro y _
  apply ContDiff.mul contDiff_const
  apply ContDiff.div contDiff_const
  · exact contDiff_const.add (height_smooth.comp (contDiff_id.mul contDiff_const))
  · intro t
    unfold height
    positivity

theorem coarse_time_coeff (k : Fin 3) :
    driftFiniteCoeff k.val (coarseTime I v) =
      ∑ y, driftEvalFormalOuter (PowerSeries.coeff (2*k.val+2) (I.energyAt y)) v := by
  let φ : Leg X Y → Amb (d+1) := legValue (pole d) (fun y => liftTail (v y)) 0
  have he : inner ℝ (φ Leg.pole) (φ Leg.pole) = 1 := by
    simp [φ, legValue,pole]
  have ht (y : Y) : inner ℝ (φ Leg.pole) (φ (Leg.out y)) = 0 := by
    change inner ℝ (pole d) (liftTail (v y)) = 0
    rw [pole_inner]
    rfl
  let m := 2*k.val+2
  have hnear : ∀ᶠ g in nhds (0:ℝ), ∀ y, g^2*‖v y‖^2 ≤ 1/4 := by
    apply Filter.eventually_all.mpr
    intro y
    have h : ContinuousAt (fun g : ℝ => g^2*‖v y‖^2) 0 := by fun_prop
    exact (h.eventually_lt_const (by norm_num)).mono fun _ h => h.le
  have heq : (∑ y, energyPath I φ y) =ᶠ[nhds (0:ℝ)] fun g => g^2*coarseTime I v (g^2) := by
    filter_upwards [hnear] with g hg
    rw [Finset.sum_apply, scaled_energy_read I v 0 g hg, coarse_time_eq I v]
  have h := DriftFiniteJoint.radial_jet (coarseTime I v) (coarse_time_smooth I v) k
  change iteratedDeriv m (fun g => g^2*coarseTime I v (g^2)) 0 / (m.factorial:ℝ) = _ at h
  rw [← h, ← heq.iteratedDeriv_eq m]
  rw [show (∑ y, energyPath I φ y) = (fun g => ∑ y, energyPath I φ y g) by
    funext g; rw [Finset.sum_apply]]
  rw [iteratedDeriv_fun_sum (fun y _ => (energy_path_taylor I φ he ht y).smooth.of_le (by
    exact_mod_cast (show m ≤ 7 by dsimp [m]; omega))), Finset.sum_div]
  apply Finset.sum_congr rfl
  intro y _
  have hh := ((energy_path_taylor I φ he ht y).coeff m (by dsimp [m]; omega)).2
  change _ = (PowerSeries.coeff m (I.energyAt y)).eval φ
  rw [hh]
  ring

end

end SigmaModel.DriftFoldedJets
