module

public import SigmaModel.Statements.JoinCont.Collar
public import SigmaModel.Proofs.JoinCont.NormalizeCollar.Estimate
import SigmaModel.Statements.JoinCont.PathAssembly

/-! # `JoinContNormalizeCollar` (C2, P2:L4217–4219) -/

public section

open Set MeasureTheory

namespace SigmaModel

namespace JoinContNormalizeCollar

private theorem path_disk_le {R ρ s ε t K : ℝ} {w : JoinContField} {c : Sph 3}
    (h : CollarData R ρ s ε w c) (ht : t ∈ Icc 0 1)
    (hE : joinContEnergy (path R ρ s w c t)
      (joinContAnnulus (Real.exp (ρ - s)) (Real.exp (ρ + s))) ≤ K) :
    joinContEnergy (path R ρ s w c t) (joinContDisk R) ≤
      joinContEnergy w (joinContDisk R) + K := by
  let a := Real.exp (ρ - s)
  let b := Real.exp (ρ + s)
  let S := joinContAnnulus a b
  let T := joinContDisk R
  let U := {x : E2 | ‖x‖ < Real.exp (ρ - s / 2)} ∪ {x | Real.exp (ρ + s / 2) < ‖x‖}
  let p := path R ρ s w c t
  have hU : IsOpen U := (isOpen_lt continuous_norm continuous_const).union
    (isOpen_lt continuous_const continuous_norm)
  have hSU : Sᶜ ⊆ U := by
    intro x hx
    by_contra! hu
    have h1 : ¬ ‖x‖ < Real.exp (ρ - s / 2) := fun hh => hu (Or.inl hh)
    have h2 : ¬ Real.exp (ρ + s / 2) < ‖x‖ := fun hh => hu (Or.inr hh)
    exact hx ⟨(Real.exp_lt_exp.mpr (by linarith [h.width])).trans_le (le_of_not_gt h1),
      (le_of_not_gt h2).trans_lt (Real.exp_lt_exp.mpr (by linarith [h.width]))⟩
  have hEq : EqOn p w U := by
    rintro x (hx | hx)
    · exact path_eq_of_cutoff_zero h.regular (cutoff_zero_inner h.width hx.le)
    · exact path_eq_of_cutoff_zero h.regular (cutoff_zero_outer h.width hx.le)
  have hS : MeasurableSet S := measurableSet_Ioo.preimage continuous_norm.measurable
  have hT : MeasurableSet T := Metric.isClosed_closedBall.measurableSet
  have hST : S ⊆ T := by
    intro x hx
    have hbr : b ≤ Real.exp (ρ + 4 * s) := Real.exp_le_exp.mpr (by linarith [h.width])
    change x ∈ Metric.closedBall (0 : E2) R
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hx.2.trans_le hbr).le.trans h.room.le
  have hi := joinCont_density_int (by linarith : R < R + 2) (path_regular h ht)
    (show T ⊆ joinContDisk R from subset_rfl)
  have hp : joinContEnergy p T = joinContEnergy p S + joinContEnergy p (T \ S) := by
    have hes := integral_inter_add_sdiff hS hi
    rw [inter_eq_right.mpr hST] at hes
    exact hes.symm
  have he : joinContEnergy p (T \ S) = joinContEnergy w (T \ S) :=
    setIntegral_congr_fun (hT.diff hS) fun _ hx =>
      joinCont_density_congr hU hEq (hSU hx.2)
  have hm := joinCont_energy_mono (by linarith : R < R + 2) h.regular
    (show T \ S ⊆ T from sdiff_subset) (show T ⊆ joinContDisk R from subset_rfl)
  change joinContEnergy p T ≤ joinContEnergy w T + K
  rw [hp, he]
  linarith

end JoinContNormalizeCollar

open JoinContNormalizeCollar

/-- A normalized interpolation makes the trace constant on a smaller annulus. -/
theorem JoinContNormalizeCollar.proof : JoinContNormalizeCollar.Stmt := by
  obtain ⟨M, -, hβ⟩ := beta_deriv_bound
  let A := 2 * Real.pi * (12 * M) ^ 2
  let C := max 4096 A
  refine ⟨C, (by norm_num : (0 : ℝ) < 4096).trans_le (le_max_left _ _), ?_⟩
  intro R ρ s B ε hs _ hB hε hε' hR w c hw hcomp hd he
  have h : CollarData R ρ s ε w c := ⟨hs, hR, hε', hw, hcomp, hd⟩
  let p := path R ρ s w c
  refine ⟨p, p 1, ⟨path_start hw, rfl, ?_, path_value_continuous h,
    path_spatial_continuous h, 8, by norm_num, fun t ht t' _ x hx => path_speed h ht hx⟩,
    path_collar h⟩
  intro t ht
  refine ⟨path_regular h ht, ?_, ?_⟩
  · intro x hx
    by_cases hi : ‖x‖ ≤ Real.exp (ρ - 4 * s)
    · exact path_eq_of_cutoff_zero hw (cutoff_zero_inner hs
        (hi.trans (Real.exp_le_exp.mpr (by linarith))))
    · have ho : Real.exp (ρ + 4 * s) ≤ ‖x‖ := le_of_not_gt fun hl => hx ⟨lt_of_not_ge hi, hl⟩
      exact path_eq_of_cutoff_zero hw (cutoff_zero_outer hs
        ((Real.exp_le_exp.mpr (by linarith)).trans ho))
  · apply path_disk_le h ht
    refine (strip_energy h hβ he ht).trans ?_
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end SigmaModel
