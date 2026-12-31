module

public import Phi44.Proofs.P1.Chi.StopDepth
public import Phi44.Statements.S7.ReferenceAlias
public import Phi44.Statements.S9.GibbsMoments
import Phi44.Proofs.P1.Chi.StopSusceptibility
import Phi44.Proofs.P1.Chi.StopBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The uniform susceptibility estimate on the limiting stop ranges

Lines 2911–2920 use a fixed terminal mass while sending the depth to infinity.
The exponential mass asymptotic ensures that all sufficiently large stop
ranges lie above the critical mass, so the finite-volume comparison of box
and torus susceptibility in line 2983 can be omitted.
-/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Phi44.Proofs

variable {D : TunedSetup} {g c C E : ℝ} (R : ChiRegularStops D g c C E)

public theorem chi_last_masses_eq (D : TunedSetup) :
    chi_last_masses D = Set.Icc (chi_scale_ratio D * D.θ) D.θ := by
  unfold chi_last_masses chi_scale_ratio
  rw [div_eq_mul_inv, mul_comm D.θ]

/-- Wave estimates for each chosen stopped torus. -/
@[expose] public def ChiRegularStops.HasExports (F : ℝ) : Prop :=
  ∀ M (s : Stop D.b D.θ M),
    let T := R.coords M s
    SubGaussianMoments D.b D.Q M F T.mass g s.n ∧
    ∀ j : TorusSite (D.levSide M s.n),
      let μ := levelLaw D.b D.Q M T.mass g s.n
      let ν := T.stiffness s.n T.mass
      let gm := T.coupling s.n T.mass
      MemLp (wave j) 2 μ ∧ 0 < sqNorm μ (wave j) ∧
      ‖((((sqNorm μ (wave j)).toReal)⁻¹ : ℝ) : ℂ) -
        (convSymbol (refCov D.b s.n (D.levSide M s.n) ν s.θ') j)⁻¹‖ ≤ F * gm ^ 2

/-- Uniform stop susceptibility, normalized by the terminal mass and
the square of the block scale. -/
public theorem chi_stop_chi_uniform (hAlias : GaussianReference.alias.Stmt) (hMom : GibbsMoments.Stmt)
    (hfree : FreeStateIsTemperedGibbs.Stmt)
    (hg : 0 < g) (hc : 0 < c) (hC : 0 < C) (hQ : Even D.Q) (hθ₁ : D.θ ≤ 1)
    (hlaw : CriticalLawWellDefined g)
    (huniq : ∀ lam, criticalMass g ≤ lam → ∃! μ : Measure Field, IsTemperedGibbs g lam 0 μ)
    {F : ℝ} (hF : 0 < F) (hExport : R.HasExports F)
    {σ : ℕ → ℕ} (hσ : StrictMono σ)
    {Λ : ℕ → ℝ → ℝ} {K : ℕ} (hK : 1 ≤ K)
    (hlim : ∀ n ≥ K, ∀ t ∈ chi_last_masses D, Tendsto (fun j => R.mass (σ j + 1) n t) atTop (𝓝 (Λ n t)))
    (hpos : ∀ᶠ n in atTop, ∀ t ∈ chi_last_masses D, criticalMass g < Λ n t) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ t ∈ chi_last_masses D,
      |(susceptibility g (Λ n t)).toReal * t * chi_scale_ratio D ^ n - 1| < ε := by
  let a := D.θ / (D.b : ℝ) ^ 2
  have ha : 0 < a := by
    have hb : (0 : ℝ) < D.b := Nat.cast_pos.mpr D.b_pos
    exact div_pos R.theta_pos (sq_pos_of_pos hb)
  let A (n : ℕ) := F * (C / (g⁻¹ + n)) ^ 2
  have hA₀ (n : ℕ) : 0 ≤ A n := by dsimp [A]; positivity
  have hAt : Tendsto A atTop (𝓝 0) := by
    have h := (tendsto_atTop_add_const_left _ (g⁻¹) tendsto_natCast_atTop_atTop :
      Tendsto (fun n : ℕ => g⁻¹ + (n : ℝ)) atTop atTop).inv_tendsto_atTop
    have hh := ((h.const_mul C).pow 2).const_mul F
    rw [mul_zero, zero_pow (by decide : 2 ≠ 0), mul_zero] at hh
    exact hh
  have hE (n : ℕ) : 0 ≤ 2 * (36 / a) ^ 2 * A n :=
    mul_nonneg (by positivity) (hA₀ n)
  have hErr : Tendsto (fun n => D.θ * (2 * (36 / a) ^ 2 * A n + chi_scale_ratio D ^ n / 64)) atTop (𝓝 0) := by
    have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one (chi_scale_ratio_pos D).le R.q_lt_one).div_const 64
    rw [zero_div] at hp
    have hh := ((hAt.const_mul (2 * (36 / a) ^ 2)).add hp).const_mul D.θ
    rw [mul_zero, zero_add, mul_zero] at hh
    exact hh
  intro ε hε
  filter_upwards [hErr.eventually_lt_const hε, hAt.eventually_lt_const (inv_pos.mpr (by positivity : 0 < 2 * (36 / a))),
    hpos, eventually_ge_atTop K] with n he hn hposn hnK t ht
  have ht₀ : 0 < t := ha.trans_le ht.1
  let M (j : ℕ) := σ (j + n) + 1
  have hσ' := hσ.tendsto_atTop.comp (tendsto_add_atTop_nat n)
  have hM : Tendsto M atTop atTop := (tendsto_add_atTop_nat 1).comp hσ'
  have hnM (j : ℕ) : n ≤ M j := by
    have hh := hσ.id_le (j + n)
    exact (Nat.le_add_left _ _).trans (hh.trans (Nat.le_succ _))
  let s (j : ℕ) := R.atStop (M j) n (hK.trans hnK) (hnM j) t ht
  let T (j : ℕ) := R.coords (M j) (s j)
  let mass (j : ℕ) := (T j).mass
  let nu (j : ℕ) := (T j).stiffness n (T j).mass
  have hlim' : Tendsto mass atTop (𝓝 (Λ n t)) := by
    exact ((hlim n hnK t ht).comp (tendsto_add_atTop_nat n)).congr (fun j => R.mass_eq (M j) (s j))
  have hν (j : ℕ) : nu j ∈ Set.Icc (1 / 2 : ℝ) 2 := by
    have hv := abs_le.mp ((T j).bounds n le_rfl).2.2
    exact ⟨by linarith only [hv.1], by linarith only [hv.2]⟩
  have hl : criticalMass g < Λ n t := hposn t ht
  have hprec : ∀ᶠ j in atTop, ∀ k : TorusSite (levelSide D.Q D.b (M j) n),
      let μ := levelLaw D.b D.Q (M j) (mass j) g n
      MemLp (wave k) 2 μ ∧ 0 < sqNorm μ (wave k) ∧
        ‖((((sqNorm μ (wave k)).toReal)⁻¹ : ℝ) : ℂ) -
          (convSymbol (refCov D.b n (levelSide D.Q D.b (M j) n) (nu j) t) k)⁻¹‖ ≤ A n := by
    refine Eventually.of_forall fun j k => ?_
    obtain ⟨hLp, hpos, herr⟩ := (hExport (M j) (s j)).2 k
    refine ⟨hLp, hpos, herr.trans ?_⟩
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      ((T j).coupling_pos hg hc (show n ≤ (s j).n from le_rfl)).le ((T j).bounds n le_rfl).2.1 2) hF.le
  have hsmall : A n ≤ (2 * (36 / t))⁻¹ := hn.le.trans
    (inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (by norm_num) ha ht.1) (by norm_num)))
  have hb := chi_susceptibility_at_stop hAlias hMom hfree R.three_le_b R.odd_b hQ hM hnM hg
    hlim' ⟨ht₀, ht.2.trans hθ₁⟩ hν (huniq _ hl.le) (hlaw.freeState_correlations_nonnegative _)
    ((hlaw.susceptibility_lt_top_iff _).2 hl) (Eventually.of_forall fun j => (hExport (M j) (s j)).1) hsmall hprec
  let q := chi_scale_ratio D
  let ell := (D.ell n) ^ 2
  have hePos : 0 < ell := pow_pos (pow_pos (Nat.cast_pos.mpr D.b_pos) _) _
  let X := (susceptibility g (Λ n t)).toReal
  have herrEq : X * t * q ^ n - 1 =
      (X - (ell / t - 1 / 64)) * (t * q ^ n) - t * q ^ n / 64 := by
    rw [chi_scale_ratio_pow]
    change X * t * ell⁻¹ - 1 = (X - (ell / t - 1 / 64)) * (t * ell⁻¹) - t * ell⁻¹ / 64
    field_simp [hePos.ne', ht₀.ne']
    ring
  change |X * t * q ^ n - 1| < ε
  rw [herrEq]
  have hq₀ : 0 ≤ q ^ n := pow_nonneg (chi_scale_ratio_pos D).le _
  have hE' : 2 * (36 / t) ^ 2 * A n ≤ 2 * (36 / a) ^ 2 * A n := by
    have hh := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 36) ha ht.1
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hh 2) (by norm_num)) (hA₀ n)
  calc
    _ ≤ |X - (ell / t - 1 / 64)| * (t * q ^ n) + t * q ^ n / 64 := by
      simpa only [abs_mul, abs_of_nonneg (mul_nonneg ht₀.le hq₀),
        abs_of_nonneg (by positivity : 0 ≤ t * q ^ n / 64)] using
        abs_sub ((X - (ell / t - 1 / 64)) * (t * q ^ n)) (t * q ^ n / 64)
    _ ≤ (ell * (2 * (36 / a) ^ 2 * A n)) * (t * q ^ n) + t * q ^ n / 64 := by
      refine add_le_add (mul_le_mul_of_nonneg_right ?_ (mul_nonneg ht₀.le hq₀)) le_rfl
      exact hb.trans (mul_le_mul_of_nonneg_left hE' hePos.le)
    _ = t * (2 * (36 / a) ^ 2 * A n + q ^ n / 64) := by
      have hh : ell * q ^ n = 1 := by rw [chi_scale_ratio_pow]; exact mul_inv_cancel₀ hePos.ne'
      calc
        _ = (ell * q ^ n) * (t * (2 * (36 / a) ^ 2 * A n)) + t * q ^ n / 64 := by ring
        _ = _ := by rw [hh, one_mul, mul_add, mul_div_assoc]
    _ ≤ D.θ * (2 * (36 / a) ^ 2 * A n + q ^ n / 64) :=
      mul_le_mul_of_nonneg_right ht.2 (add_nonneg (hE n) (div_nonneg hq₀ (by norm_num)))
    _ < ε := he

end Phi44.Proofs
