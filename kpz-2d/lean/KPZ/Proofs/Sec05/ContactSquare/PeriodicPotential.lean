module

public import KPZ.Statements.Sec05.Basic
import KPZ.Proofs.DiskProblem.Potential
import KPZ.Proofs.Foundations.Profile.Periodization
import KPZ.Proofs.Foundations.Weight.Lattice
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean
import KPZ.Proofs.Sec08.Resolvent.Mollifier
import KPZ.Proofs.Common.Lattice

/-!
# The periodic potential in the two-contact cylinder

The lifted Feynman–Kac equation uses a smooth periodic potential with bounded
derivatives. On the cylinder of Step 2 of the proof of Proposition 5.13 only the two designated
planar contacts contribute.
-/

open Filter
open scoped ENNReal

namespace KPZ.ContactSquare

public theorem pairPotential_zero_of_lt (η : Mollifier) {d v : ℝ} (hd : 0 < d) {x : Plane}
    (hx : d / 4 < ‖x‖) : pairPotential η d v x = 0 := by
  rw [pairPotential, resolvent_rescale_autocorr_vanishes η hd hx, mul_zero]

public theorem pairSumPotential_contDiff (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hl : 0 < l) (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (pairSumPotential η d v l (n := n)) := by
  have hc : ContDiff ℝ (⊤ : ℕ∞) (periodize l (pairPotential η d v)) := by
    apply Foundations.Profile.contDiff_periodize hl (R := d / 4)
    · exact contDiff_const.mul (contDiff_const.mul
        ((DiskProblem.contDiff_diskAutocorr η).comp (contDiff_const_smul d⁻¹)))
    · exact fun _ => pairPotential_zero_of_lt η hd
  refine ContDiff.sum fun i _ => ContDiff.sum fun j _ => ?_
  exact hc.comp ((contDiff_apply ℝ Plane i).sub (contDiff_apply ℝ Plane j))

public theorem pairSumPotential_periodic (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞) (n : ℕ) :
    IsPeriodicTest l (pairSumPotential η d v l (n := n)) := by
  intro β hβ X
  unfold pairSumPotential
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [Pi.add_apply, add_sub_add_comm]
  exact WeightAux.periodize_add_lattice l _ _ (KPZ.sub_mem_lattice (hβ i) (hβ j))

public theorem periodic_iteratedFDeriv_bounded {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {n : ℕ} {f : (Fin n → Plane) → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hp : IsPeriodicTest l f) (j : ℕ) :
    ∃ B : ℝ, ∀ X, ‖iteratedFDeriv ℝ j f X‖ ≤ B := by
  have hc := hf.continuous_iteratedFDeriv (m := j) (by exact_mod_cast le_top)
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Fin n → Plane) l.toReal).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨B, fun X => ?_⟩
  let Y := fun i : Fin n => torusRep l (X i)
  have hY : Y ∈ Metric.closedBall (0 : Fin n → Plane) l.toReal := by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg ENNReal.toReal_nonneg]
    exact fun i => Foundations.Tools.norm_torusRep_le hl hlt (X i)
  have hβ : ∀ i, (Y - X) i ∈ lattice l := fun i => WeightAux.torusRep_sub_mem l (X i)
  have hshift : (fun Z => f (Z + (Y - X))) = f := funext (hp (Y - X) hβ)
  have he := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := f) j (Y - X) X
  rw [hshift, show X + (Y - X) = Y by abel] at he
  rw [he]
  exact hB Y hY

/-- Only the zero translate can contribute at a short lifted distance. -/
public theorem periodize_eq_of_short_support {f : Plane → ℝ} {l : ℝ≥0∞} {R : ℝ}
    (hf : ∀ y, R < ‖y‖ → f y = 0) {x : Plane} (hx : ‖x‖ + R < l.toReal) :
    periodize l f x = f x := by
  unfold periodize
  let z : lattice l := ⟨0, WeightAux.zero_mem_lattice l⟩
  rw [tsum_eq_single z]
  · change f (x - 0) = f x
    rw [sub_zero]
  · intro β hβ
    have hn : (β : Plane) ≠ 0 := fun h => hβ (Subtype.ext h)
    apply hf
    have ht := norm_sub_le x (x - (β : Plane))
    rw [sub_sub_cancel] at ht
    linarith [KPZ.lattice_norm_le_of_ne_zero β.2 hn]

public theorem periodize_vanishes_of_torusNorm {f : Plane → ℝ} {l : ℝ≥0∞} {R : ℝ}
    (hf : ∀ y, R < ‖y‖ → f y = 0) {x : Plane} (hx : R < torusNorm l x) :
    periodize l f x = 0 := by
  unfold periodize
  have he (β : lattice l) : f (x - β) = 0 := by
    apply hf
    exact hx.trans_le (by simpa only [torusNorm, dist_eq_norm] using Metric.infDist_le_dist_of_mem β.2)
  simp only [he, tsum_zero]

/-- End point periodization is invariant under a further shift by a lattice configuration. -/
public theorem attractedKernel_periodic_end (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞) {n : ℕ}
    (t : ℝ) (Z : Fin n → Plane) : IsPeriodicTest l (attractedKernel η d v l t Z) := by
  intro β hβ X
  let E : (Fin n → lattice l) ≃ (Fin n → lattice l) :=
    { toFun := fun γ i => ⟨β i + γ i, KPZ.add_mem_lattice (hβ i) (γ i).2⟩
      invFun := fun γ i => ⟨γ i - β i, KPZ.sub_mem_lattice (γ i).2 (hβ i)⟩
      left_inv := fun γ => funext fun i => Subtype.ext (add_sub_cancel_left _ _)
      right_inv := fun γ => funext fun i => Subtype.ext (by change β i + (γ i - β i) = γ i; abel) }
  unfold attractedKernel
  rw [← E.tsum_eq (fun γ => feynmanKacKernel (pairSumPotential η d v l) 0 t Z
    (fun i => X i + γ i))]
  simp only [E, Equiv.coe_fn_mk, Pi.add_apply, add_assoc]

end KPZ.ContactSquare
