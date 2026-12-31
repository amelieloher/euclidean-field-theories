module

public import Phi44.Proofs.S1011.Cov.AliasMass
public import Phi44.Proofs.S1011.Cov.TorusTests
public import Phi44.Proofs.S1011.Cov.CenteredAliases
import Phi44.Proofs.S7.Ref.ComplexFactor
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecificLimits.Basic

/-! Continuum alias weights have the same unit total mass as on the
finite torus (paper lines 3070 and 3095). -/

namespace Phi44.Proofs

open Filter UnitAddTorus Complex
open scoped Topology

private theorem grid_corners_tendsto (q : Fin 4 → ℝ)
    (hq : ∀ i, 0 ≤ q i ∧ q i < 2 * Real.pi) :
    ∃ j : (n : ℕ) → TorusSite (n + 1),
      Tendsto (fun n => torusMomentum (j n)) atTop (𝓝 q) := by
  let a := 2 * Real.pi
  have ha : 0 < a := mul_pos (by norm_num) Real.pi_pos
  let x (n : ℕ) (i : Fin 4) := (n + 1 : ℝ) * (q i / a)
  have hx (n : ℕ) (i : Fin 4) : 0 ≤ x n i := by
    exact mul_nonneg (by positivity) (div_nonneg (hq i).1 ha.le)
  have hu (n : ℕ) (i : Fin 4) : ⌊x n i⌋₊ < n + 1 := by
    apply (Nat.floor_lt (hx n i)).mpr
    push_cast
    exact mul_lt_of_lt_one_right (by positivity) ((div_lt_one ha).mpr (hq i).2)
  let j (n : ℕ) : TorusSite (n + 1) := fun i => (⌊x n i⌋₊ : ZMod (n + 1))
  refine ⟨j, tendsto_pi_nhds.2 fun i => ?_⟩
  have hvan : Tendsto (fun n : ℕ => a / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).const_mul a
  have hleft (n : ℕ) : torusMomentum (j n) i ≤ q i := by
    rw [torusMomentum, show (j n i).val = ⌊x n i⌋₊ from ZMod.val_natCast_of_lt (hu n i)]
    have hn : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    have hh := Nat.floor_le (hx n i)
    apply (div_le_iff₀ hn).mpr
    have hh' := mul_le_mul_of_nonneg_left hh ha.le
    dsimp only [x] at hh'
    have hscale : a * ((n + 1 : ℝ) * (q i / a)) = q i * (n + 1 : ℝ) := by field_simp [ha.ne']
    rw [hscale] at hh'
    simpa only [a, x, Nat.cast_add, Nat.cast_one] using hh'
  have hright (n : ℕ) : q i - a / ((n + 1 : ℕ) : ℝ) ≤ torusMomentum (j n) i := by
    rw [torusMomentum, show (j n i).val = ⌊x n i⌋₊ from ZMod.val_natCast_of_lt (hu n i)]
    have hn : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    have hh := Nat.lt_floor_add_one (x n i)
    apply (le_div_iff₀ hn).mpr
    have hh' := mul_lt_mul_of_pos_left hh ha
    dsimp only [x] at hh'
    have hscale : a * ((n + 1 : ℝ) * (q i / a)) = q i * (n + 1 : ℝ) := by field_simp [ha.ne']
    rw [hscale] at hh'
    push_cast at hn ⊢
    rw [sub_mul, div_mul_cancel₀ _ hn.ne']
    linarith only [hh']
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa only [sub_zero] using (tendsto_const_nhds (x := q i)).sub hvan)
    tendsto_const_nhds hright hleft

private theorem continuous_aliasFactor {s : ℕ} [NeZero s] (hs : Odd s) :
    Continuous (aliasFactor s) := by
  have h := continuous_re.comp
    ((continuous_iff_continuousAt.mpr fun x => (complexAliasFactor_analytic s x).continuousAt).comp
      continuous_ofReal)
  convert h using 1
  funext p
  simp only [Function.comp_apply, complexAliasFactor_ofReal s hs, ofReal_re]

/-- At every coarse angle in the half-open reciprocal cube, the squared alias weights sum to one. -/
public theorem covariance_aliasMass_continuous (hp : GaussianReference.planeWave.Stmt)
    {s : ℕ} [NeZero s] (hs : Odd s) {q : Fin 4 → ℝ} (hq : ∀ i, 0 ≤ q i ∧ q i < 2 * Real.pi) :
    ∑ k : Fin 4 → Fin s, aliasF s q k ^ 2 = 1 := by
  obtain ⟨j, hlim⟩ := grid_corners_tendsto q hq
  have hcont : Continuous (fun q' => ∑ k : Fin 4 → Fin s, aliasF s q' k ^ 2) := by
    apply continuous_finsetSum
    intro k _
    apply Continuous.pow _ _
    apply continuous_finsetProd
    intro i _
    apply (continuous_aliasFactor hs).comp
    exact ((continuous_apply i).add continuous_const).div_const _
  have hh := (hcont.continuousAt.tendsto.comp hlim)
  have hconst : Tendsto (fun n => ∑ k : Fin 4 → Fin s, aliasF s (torusMomentum (j n)) k ^ 2)
      atTop (𝓝 (1 : ℝ)) := by
    simp_rw [covariance_aliasF_sq_sum hp hs]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique hh hconst

private theorem aliasWeight_real {s : ℕ} [NeZero s] (hs : Odd s) (p : Fin 4 → ℝ) :
    covariance_torusBlockWeight s (covariance_momentumQuotient p) =
      (∏ i, aliasFactor s (p i)) ^ 2 := by
  have he : aliasMomentum s (s • p) (0 : Fin 4 → Fin s) = p := by
    funext i
    have hs' : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne s)
    simp only [aliasMomentum, Pi.smul_apply, Pi.zero_apply, Fin.val_zero, Nat.cast_zero,
      mul_zero, add_zero, nsmul_eq_mul, mul_div_cancel_left₀ _ hs']
  rw [← he, covariance_torusBlockWeight_eval s hs, aliasF, he]

private theorem uncentered_alias_quotient {s : ℕ} [NeZero s] (q : Fin 4 → ℝ)
    (k : Fin 4 → Fin s) (e : (Fin 4 → Fin s) ≃ (Fin 4 → ZMod s))
    (he : ∀ i, (e k i).val = (k i).val) :
    covariance_momentumQuotient (aliasMomentum s q k) =
      covariance_momentumQuotient ((s : ℝ)⁻¹ • q) + covariance_kernelPoint s (e k) := by
  funext i
  simp only [covariance_momentumQuotient, aliasMomentum, covariance_kernelPoint, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, he, ← QuotientAddGroup.mk_add]
  congr 1
  have hs : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne s)
  field_simp [Real.pi_ne_zero]

/-- The sum of the squared weights is one for the centered aliases at every
coarse angle, as used in lines 3095 and 3107. -/
public theorem covariance_centered_mass (hp : GaussianReference.planeWave.Stmt)
    {s : ℕ} [NeZero s] (hs : Odd s) (q : Fin 4 → ℝ) :
    ∑ k : Fin 4 → ZMod s, levelsAliasShape s q (covariance_centeredIndex k) ^ 2 = 1 := by
  let a := 2 * Real.pi
  have ha : 0 < a := by dsimp only [a]; positivity
  let u (i : Fin 4) := toIcoMod ha 0 (q i)
  have hu (i : Fin 4) := toIcoMod_mem_Ico' ha (q i)
  have hqu : covariance_momentumQuotient q = covariance_momentumQuotient u := by
    funext i
    let j := toIcoDiv ha 0 (q i)
    have h : q i = u i + (j : ℝ) * a := by
      simpa only [u, j, zsmul_eq_mul] using (toIcoMod_add_toIcoDiv_zsmul ha 0 (q i)).symm
    change ((q i / a : ℝ) : UnitAddCircle) = ((u i / a : ℝ) : UnitAddCircle)
    rw [h, add_div, mul_div_cancel_right₀ _ ha.ne', QuotientAddGroup.mk_add]
    have hj : (((j : ℝ)) : UnitAddCircle) = 0 :=
      (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mpr ⟨j, by simp only [zsmul_eq_mul, mul_one]⟩
    rw [hj, add_zero]
  let e : (Fin 4 → Fin s) ≃ (Fin 4 → ZMod s) :=
    Equiv.piCongrRight fun _ => (ZMod.finEquiv s).toEquiv
  have he (k : Fin 4 → Fin s) (i : Fin 4) : (e k i).val = (k i).val := by
    change ((ZMod.finEquiv s) (k i)).val = (k i).val
    cases s with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ n => rfl
  have hfold : s • covariance_momentumQuotient ((s : ℝ)⁻¹ • u) =
      covariance_momentumQuotient u := by
    rw [← covariance_momentumQuotient_nsmul]
    congr 1
    funext i
    simp only [Pi.smul_apply, nsmul_eq_mul, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne s) : (s : ℝ) ≠ 0), one_mul]
  let F : UnitAddTorus (Fin 4) → ℝ := covariance_torusBlockWeight s
  have hsum : (∑ k : Fin 4 → ZMod s,
      F (covariance_momentumQuotient ((s : ℝ)⁻¹ • u) + covariance_kernelPoint s k)) = 1 := by
    rw [← e.sum_comp]
    calc
      _ = ∑ k : Fin 4 → Fin s, aliasF s u k ^ 2 := by
        apply Finset.sum_congr rfl
        intro k _
        rw [← uncentered_alias_quotient u k e (he k)]
        exact covariance_torusBlockWeight_eval s hs u k
      _ = 1 := covariance_aliasMass_continuous hp hs hu
  have hf := covariance_aliasAverage_fold s F (covariance_momentumQuotient ((s : ℝ)⁻¹ • u))
  have hs₀ : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne s)
  rw [hfold, hsum, ← hqu, covariance_aliasAverage_centered, mul_one,
    mul_eq_left₀ (pow_ne_zero _ (inv_ne_zero hs₀))] at hf
  rw [← hf]
  apply Finset.sum_congr rfl
  intro k _
  exact (aliasWeight_real hs _).symm

end Phi44.Proofs
