module

public import Phi44.Proofs.S1011.Cov.SpinLimit
public import Phi44.Proofs.S1314.Analytic.Periodic
public import Phi44.Proofs.S9.Crit.MomentumGrid
import Mathlib.Algebra.Group.Subgroup.ZPowers.Lemmas

/-!
# Periodic symbols on the momentum torus

The continuous limiting symbol descends from the Brillouin zone to the
quotient by the coordinate periods.
-/

public section

open Set UnitAddTorus

namespace Phi44.Proofs.InfVol

theorem continuous_momentumQuotient : Continuous covariance_momentumQuotient := by
  apply continuous_pi
  exact fun k => (AddCircle.continuous_mk' 1).comp ((continuous_apply k).div_const _)

theorem torusMomentumBZ_mem {N : ℕ} [NeZero N] (j : TorusSite N) :
    torusMomentumBZ j ∈ brillouinZone := by
  have hn : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  refine ⟨fun k => ?_, fun k => ?_⟩
  · have h : -(N : ℝ) < ((j k).valMinAbs : ℝ) * 2 := by
      exact_mod_cast (ZMod.valMinAbs_mem_Ioc (j k)).1
    change -Real.pi ≤ 2 * Real.pi * ((j k).valMinAbs : ℝ) / N
    exact (le_div_iff₀ hn).mpr (by nlinarith only [mul_le_mul_of_nonneg_left h.le Real.pi_pos.le])
  · have h : ((j k).valMinAbs : ℝ) * 2 ≤ N := by exact_mod_cast (ZMod.valMinAbs_mem_Ioc (j k)).2
    change 2 * Real.pi * ((j k).valMinAbs : ℝ) / N ≤ Real.pi
    exact (div_le_iff₀ hn).mpr (by nlinarith only [mul_le_mul_of_nonneg_left h Real.pi_pos.le])

private theorem coe_add_integer (a : ℝ) (n : ℤ) :
    ((a + (n : ℝ) : ℝ) : UnitAddCircle) = (a : UnitAddCircle) := by
  rw [← zsmul_one, AddCircle.coe_add, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]

private theorem quotient_of_index {N : ℕ} [NeZero N] (j : TorusSite N)
    (z : Site) (hz : ∀ k, (z k : ZMod N) = j k) :
    covariance_momentumQuotient (fun k => 2 * Real.pi * (z k : ℝ) / N) =
      covariance_momentumQuotient (torusMomentum j) := by
  funext k
  have hval : (((j k).val : ℤ) : ZMod N) = j k := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  obtain ⟨d, hd⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ N).mp (hval.trans (hz k).symm)
  have he : (z k : ℝ) - (j k).val = (N : ℝ) * d := by exact_mod_cast hd
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  have heq : (2 * Real.pi * (z k : ℝ) / N) / (2 * Real.pi) =
      (2 * Real.pi * ((j k).val : ℝ) / N) / (2 * Real.pi) + d := by
    field_simp
    linarith only [he]
  change ((2 * Real.pi * (z k : ℝ) / N / (2 * Real.pi) : ℝ) : UnitAddCircle) = _
  rw [heq, coe_add_integer]
  rfl

theorem quotient_torusMomentumBZ {N : ℕ} [NeZero N] (j : TorusSite N) :
    covariance_momentumQuotient (torusMomentumBZ j) = covariance_momentumQuotient (torusMomentum j) :=
  quotient_of_index j (fun k => (j k).valMinAbs) (fun k => ZMod.coe_valMinAbs (j k))

theorem quotient_centeredMomentum {N : ℕ} [NeZero N] (j : TorusSite N) :
    covariance_momentumQuotient (criticalCenteredMomentum j) = covariance_momentumQuotient (torusMomentum j) :=
  quotient_of_index j (fun k => criticalCenteredIndex (j k)) (fun k => criticalCenteredIndex_cast (j k))

private theorem quotient_fiber {p q : Fin 4 → ℝ}
    (h : covariance_momentumQuotient p = covariance_momentumQuotient q) :
    ∃ n : Site, ∀ k, q k = p k + (2 * Real.pi) * n k := by
  have hπ : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
  have hex (k : Fin 4) : ∃ n : ℤ, q k = p k + (2 * Real.pi) * n := by
    have hk := congrFun h k
    change QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ)) (p k / (2 * Real.pi)) =
      QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ)) (q k / (2 * Real.pi)) at hk
    obtain ⟨z, hz, he⟩ := (QuotientAddGroup.mk'_eq_mk' (AddSubgroup.zmultiples (1 : ℝ))).mp hk
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp hz
    refine ⟨n, ?_⟩
    rw [← hn, zsmul_one] at he
    have hh := congrArg (fun r : ℝ => (2 * Real.pi) * r) he
    rw [mul_add, mul_div_cancel₀ _ hπ, mul_div_cancel₀ _ hπ] at hh
    exact hh.symm
  exact Classical.skolem.mp hex

/-- A continuous periodic real function descends continuously to the
angular quotient. -/
theorem exists_continuous_momentum_lift
    {f : (Fin 4 → ℝ) → ℝ} (hf : Continuous f)
    (hper : ∀ p (n : Site), f (fun k => p k + (2 * Real.pi) * n k) = f p) :
    ∃ F : C(UnitAddTorus (Fin 4), ℝ), ∀ p, F (covariance_momentumQuotient p) = f p := by
  classical
  let π : brillouinZone → UnitAddTorus (Fin 4) := fun p => covariance_momentumQuotient p
  have hs : Function.Surjective π := by
    intro q
    let e := measurableEquivPiIoc (fun _ : Fin 4 => -(1 / 2 : ℝ))
    let p : Fin 4 → ℝ := fun k => 2 * Real.pi * (e q).1 k
    have hp : p ∈ brillouinZone := by
      constructor
      · intro k
        have h := (e q).2 k
        exact (show -Real.pi < p k by dsimp [p]; nlinarith only [h.1, Real.pi_pos]).le
      · intro k
        have h := (e q).2 k
        show p k ≤ Real.pi
        dsimp [p]
        nlinarith only [h.2, Real.pi_pos]
    refine ⟨⟨p, hp⟩, ?_⟩
    rw [← e.symm_apply_apply q]
    funext k
    change ((p k / (2 * Real.pi) : ℝ) : UnitAddCircle) = ((e q).1 k : UnitAddCircle)
    congr 1
    exact mul_div_cancel_left₀ _ Real.two_pi_pos.ne'
  let F : UnitAddTorus (Fin 4) → ℝ := fun q => f (hs q).choose
  have hF (p : Fin 4 → ℝ) : F (covariance_momentumQuotient p) = f p := by
    obtain ⟨n, hn⟩ := quotient_fiber ((hs (covariance_momentumQuotient p)).choose_spec :
      covariance_momentumQuotient (hs (covariance_momentumQuotient p)).choose = covariance_momentumQuotient p)
    have he := hper (hs (covariance_momentumQuotient p)).choose n
    rw [← funext hn] at he
    exact he.symm
  have hπ : Continuous π := continuous_momentumQuotient.comp continuous_subtype_val
  let instInfVolBrillouinCompact : CompactSpace brillouinZone := isCompact_iff_compactSpace.mp isCompact_Icc
  have hquot := hπ.isClosedMap.isQuotientMap hπ hs
  have hc : Continuous F := hquot.continuous_iff.mpr (by
    simp only [Function.comp_def, π, hF]
    exact hf.comp continuous_subtype_val)
  exact ⟨⟨F, hc⟩, hF⟩

end Phi44.Proofs.InfVol
