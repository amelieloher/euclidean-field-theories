module

public import Phi44.Statements.S8a.Step
public import Phi44.Statements.S8b.Coefficients
public import Phi44.Statements.S8b.TunedMass
public import Phi44.Statements.S9.CriticalFlow
import Phi44.Proofs.S9.Flow.Series
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The finite-depth bounds used in Proposition 9.5

The tuned window has allowance zero. The one-step estimates and the
coefficient estimates give the errors to be sent to zero in the depth
limit (paper line 2961).
-/

open Filter
open scoped Topology

namespace Phi44.Proofs

private theorem transportWindow {b m N P : ℕ} [NeZero b] [NeZero N] [NeZero P] (e : N = P) {H : TorusField N → ℝ}
    {cst : AdmConstants} {t K W g a ν r x : ℝ}
    (h : InWindow b m N cst t K W g a H ν r x) :
    InWindow b m P cst t K W g a (transportEnergy e H) ν r x := by
  subst P
  have he : transportEnergy rfl H = H := by
    funext φ
    congr 1
  rwa [he]

private theorem betaStar_div (b : ℕ) :
    betaStar b / (48 * Real.pi ^ 2) = 3 * Real.log b / (128 * Real.pi ^ 4) := by
  unfold betaStar
  field_simp [Real.pi_ne_zero]
  ring

/-- Finite-depth initial values, two-sided bounds, and recursions for every
tuned flow whose coordinates and limits have been supplied. -/
public theorem criticalFlow_finiteRecursion (hTune : TunedMass.Stmt) (hStep : OneStep.Stmt)
    (hCoef : FlowCoefficients.Stmt) :
    TunedSetup.Eventually fun D => 3 ≤ D.b ∧ ∃ c > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ T : TunedFlow D g, ∀ M : ℕ, 1 ≤ M →
        T.nu M 0 = 1 ∧ |T.coup M 0 - g| ≤ C * g * (g + D.θ / ((D.b : ℝ) ^ M) ^ 2) ∧
        (∀ m ≤ M, c / (g⁻¹ + m) ≤ T.coup M m ∧ T.coup M m ≤ C / (g⁻¹ + m) ∧
          |T.nu M m - 1| ≤ 1 / 4) ∧
        ∀ m < M,
          let t := schedAt D.b M D.θ m
          let x := T.coup M m
          let e := (((D.b : ℝ) ^ m) ^ (-c) + ((D.b : ℝ) ^ m / (D.b : ℝ) ^ M) ^ c) * x ^ 2
          |T.coup M (m + 1) - (x - betaStar D.b * x ^ 2)| ≤ C * (x ^ 3 + t ^ 2 * x ^ 2 + e) ∧
          |T.nu M (m + 1) - T.nu M m * (1 + betaStar D.b * x ^ 2 / (48 * Real.pi ^ 2))| ≤
            C * (x ^ 3 + t ^ 2 * x ^ 2 + e) := by
  obtain ⟨hA, hB, _⟩ := hStep
  unfold TunedMass.Stmt at hTune
  unfold OneStep.partA.Stmt at hA
  unfold OneStep.partB.Stmt at hB
  unfold FlowCoefficients.Stmt at hCoef
  obtain ⟨ϱ, hTune, hA, hB⟩ := (hTune.and (hA.and hB)).exists
  unfold TunedSetup.Eventually
  filter_upwards [hTune, hA, hB] with κ hTune hA hB
  obtain ⟨δ, hTune, hA, hB⟩ := (hTune.and (hA.and hB)).exists
  obtain ⟨Λ, hTune, hA, hB⟩ := (hTune.and (hA.and hB)).exists
  obtain ⟨ϱ', hTune, hA, hB, hCoef⟩ := (hTune.and (hA.and (hB.and hCoef))).exists
  filter_upwards [hTune, hA, hB, hCoef, eventually_ge_atTop (3 : ℕ)] with b hTune hA hB hCoef hb
  intro bpos hodd
  let : NeZero b := ⟨bpos.ne'⟩
  obtain ⟨_, _, hA⟩ := hA hodd
  filter_upwards [hTune hodd, hA, hB hodd, hCoef hodd] with θ hTune hA hB hCoef
  obtain ⟨Λ', hTune, hA, hB⟩ := (hTune.and (hA.and hB)).exists
  obtain ⟨ς, hTune, hA, hB⟩ := (hTune.and (hA.and hB)).exists
  intro Q Qpos hratio
  let : NeZero Q := ⟨Qpos.ne'⟩
  obtain ⟨K, hTune, hK⟩ := ((hTune Q hratio).and (eventually_gt_atTop (0 : ℝ))).exists
  obtain ⟨ct, hct, Ct, hCt, hTune⟩ := hTune
  obtain ⟨cc, hcc, Cc, hCc, hCoef⟩ := hCoef Q hratio
  obtain ⟨_, _, hA⟩ := hA Q hratio
  obtain ⟨_, _, hA⟩ := hA K hK 1 le_rfl
  have hB := hB Q hratio K hK 1 le_rfl
  have hw : Tendsto (fun W : ℝ => Ct * W) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hCt).2 tendsto_id
  filter_upwards [hTune] with Cbar hTune
  filter_upwards [hTune, hw.eventually hA, hw.eventually hB] with W hTune hA hB
  obtain ⟨Ca, hCa, hA⟩ := hA
  obtain ⟨Cb, hCb, hB⟩ := hB
  let c := min ct cc
  let C := Ct + Ca + Cb + 2 * Cc
  have hc : 0 < c := lt_min hct hcc
  have hC : 0 < C := by positivity
  have hcct : c ≤ ct := min_le_left _ _
  have hccc : c ≤ cc := min_le_right _ _
  refine ⟨hb, c, hc, C, hC, ?_⟩
  filter_upwards [hTune, hA, hB, self_mem_nhdsWithin] with g hTune hA hB hg
  have hg₀ : 0 < g := hg
  intro T M hM
  let s := Stop.last b θ M hM hb hodd hratio.1
  obtain ⟨α, β, hα, hβ, hUniq, hInfo⟩ := (hTune M s).2 (T.lam M) (T.isTunedMass M hM)
  obtain ⟨ν, rem, gm, hCoords⟩ := hUniq.exists_isFlowCoords
  obtain ⟨rem', hTCoords⟩ := T.isFlowCoords M hM
  have hl : T.lam M ∈ Set.Ioo α β := ⟨hα, hβ⟩
  have hEq (j : ℕ) (hj : j ≤ M) :
      (ν j (T.lam M), rem j (T.lam M), gm j (T.lam M)) =
      (T.nu M j, rem' j (T.lam M), T.coup M j) := by
    exact (hUniq j hj _ hl).unique (hCoords j hj _ hl)
      (hTCoords j hj _ (Set.mem_singleton _))
  have hν (j : ℕ) (hj : j ≤ M) : ν j (T.lam M) = T.nu M j := congrArg Prod.fst (hEq j hj)
  have hg' (j : ℕ) (hj : j ≤ M) : gm j (T.lam M) = T.coup M j := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) (hEq j hj)
  have hi := hInfo ν rem gm hCoords
  have hwin (j : ℕ) (hj : j ≤ M) :=
    (hi.1 j hj).2.2.2 (T.lam M) hl
  have hCtC : Ct ≤ C := le_add_of_nonneg_right (by positivity : 0 ≤ Ca + Cb + 2 * Cc) |>.trans_eq
    (by dsimp only [C]; ring)
  refine ⟨(hν 0 (Nat.zero_le M)).symm.trans hi.2.1, ?_, ?_, ?_⟩
  · have hh := hi.2.2.1
    rw [hg' 0 (Nat.zero_le M)] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCtC hg₀.le) (by exact add_nonneg hg₀.le (div_nonneg hratio.1.le (sq_nonneg _))))
  · intro j hj
    obtain ⟨-, -, -, hlo, hup, -⟩ := hi.2.2.2.2 j hj
    have hh := (hwin j hj).2.2.2.2.2.2.1
    rw [hν j hj] at hh
    rw [hg' j hj] at hlo hup
    exact ⟨(div_le_div_of_nonneg_right hcct (by positivity)).trans hlo,
      hup.trans (div_le_div_of_nonneg_right hCtC (by positivity)), hh⟩
  · intro m hm
    have hm' : m + 1 ≤ M := hm
    let x := gm m (T.lam M)
    let v := ν m (T.lam M)
    let t := s.sched m
    let H := stepEnergy b Q M (T.lam M) g m
    let N := levelSide Q b M (m + 1)
    have hW : InWindow b m (b * N) ⟨ϱ, ϱ', κ * δ, δ, Λ, Λ', ς, θ⟩ t K (Ct * W) g 0 H v
        (rem m (T.lam M)) x := by
      dsimp only [H]
      rw [stepEnergy_eq b Q M (T.lam M) g m hm']
      exact transportWindow (levelSide_succ Q b M m hm') (hwin m hm.le)
    have hx : 0 < x := hW.2.2.2.2.1
    have hv : v ∈ Set.Icc (3 / 4 : ℝ) (5 / 4) := by
      have hh := abs_le.mp hW.2.2.2.2.2.2.1
      exact ⟨by linarith only [hh.1], by linarith only [hh.2]⟩
    have hnext : IsCoords b (m + 1) N θ (s.sched (m + 1)) (rgStep b N H)
        (ν (m + 1) (T.lam M)) (rem (m + 1) (T.lam M)) (gm (m + 1) (T.lam M)) := by
      rw [← flowEnergy_succ b Q M (T.lam M) g m hm']
      exact hCoords (m + 1) hm' _ hl
    have ha := (hA M s m hm H v _ x 0 le_rfl (by simpa only [one_mul] using hx.le) hW)
    have hb' := (hB M s m hm H v _ x 0 le_rfl (by simpa only [one_mul] using hx.le) hW)
    have hνstep := (ha.2.2.2.2.2.2.2 _ _ _ hnext).2.1
    have hgstep := hb'.2.2 _ _ _ hnext
    simp only [zero_mul, add_zero] at hνstep hgstep
    have hcoef := ((hCoef M s m hm).1 v hv).2.2.2
    let p : ℝ := (b : ℝ) ^ m
    let q : ℝ := (b : ℝ) ^ M
    have hb₁ : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
    have hp : 1 ≤ p := one_le_pow₀ hb₁
    have hq : 0 < q := by positivity
    have hpq : p / q ≤ 1 := (div_le_one hq).2 (pow_le_pow_right₀ hb₁ hm.le)
    have he : p ^ (-cc) + (p / q) ^ cc ≤ p ^ (-c) + (p / q) ^ c :=
      add_le_add (Real.rpow_le_rpow_of_exponent_le hp (neg_le_neg hccc))
        (Real.rpow_le_rpow_of_exponent_ge (by positivity) hpq hccc)
    let e := p ^ (-c) + (p / q) ^ c
    have he₀ : 0 ≤ e := by dsimp only [e, p, q]; positivity
    have hcoef' : |betaCoef b m N v t - betaStar b| +
        |betaPrimeCoef b m N v t / v - betaStar b / (48 * Real.pi ^ 2)| ≤ Cc * e := by
      rw [betaStar_div]
      exact hcoef.trans (mul_le_mul_of_nonneg_left he hCc.le)
    have hco₁ : |betaCoef b m N v t - betaStar b| ≤ Cc * e :=
      (le_add_of_nonneg_right (abs_nonneg _)).trans hcoef'
    have hco₂ : |betaPrimeCoef b m N v t - v * (betaStar b / (48 * Real.pi ^ 2))| ≤
        (5 / 4 : ℝ) * (Cc * e) := by
      have hv₀ : 0 < v := (by norm_num : (0 : ℝ) < 3 / 4).trans_le hv.1
      have heq : betaPrimeCoef b m N v t - v * (betaStar b / (48 * Real.pi ^ 2)) =
          v * (betaPrimeCoef b m N v t / v - betaStar b / (48 * Real.pi ^ 2)) := by
        field_simp [hv₀.ne']
      rw [heq, abs_mul, abs_of_pos hv₀]
      exact mul_le_mul hv.2 ((le_add_of_nonneg_left (abs_nonneg _)).trans hcoef') (abs_nonneg _)
        (by norm_num)
    have hpos : 0 ≤ x ^ 3 + t ^ 2 * x ^ 2 := by positivity
    have herr : 0 ≤ e * x ^ 2 := by positivity
    have hhg : |gm (m + 1) (T.lam M) - (x - betaStar b * x ^ 2)| ≤
        C * (x ^ 3 + t ^ 2 * x ^ 2 + e * x ^ 2) := by
      have heq : gm (m + 1) (T.lam M) - (x - betaStar b * x ^ 2) =
          (gm (m + 1) (T.lam M) - (x - betaCoef b m N v t * x ^ 2)) -
            (betaCoef b m N v t - betaStar b) * x ^ 2 := by ring
      rw [heq]
      have h := (abs_sub _ _).trans (add_le_add hgstep (show
        |(betaCoef b m N v t - betaStar b) * x ^ 2| ≤ Cc * e * x ^ 2 by
          rw [abs_mul, abs_of_nonneg (sq_nonneg x)]
          exact mul_le_mul_of_nonneg_right hco₁ (sq_nonneg x)))
      have hh : Cb * x ^ 3 ≤ Cb * (x ^ 3 + t ^ 2 * x ^ 2) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg (sq_nonneg t) (sq_nonneg x))) hCb.le
      refine h.trans (le_trans (add_le_add_left hh _) ?_)
      have h₁ : Cb ≤ C := by dsimp only [C]; linarith only [hCt, hCa, hCc]
      have h₂ : Cc ≤ C := by dsimp only [C]; linarith only [hCt, hCa, hCb, hCc]
      linarith only [mul_le_mul_of_nonneg_right h₁ hpos, mul_le_mul_of_nonneg_right h₂ herr]
    have hhν : |ν (m + 1) (T.lam M) - v * (1 + betaStar b * x ^ 2 / (48 * Real.pi ^ 2))| ≤
        C * (x ^ 3 + t ^ 2 * x ^ 2 + e * x ^ 2) := by
      have heq : ν (m + 1) (T.lam M) - v * (1 + betaStar b * x ^ 2 / (48 * Real.pi ^ 2)) =
          (ν (m + 1) (T.lam M) - (v + betaPrimeCoef b m N v t * x ^ 2)) +
            (betaPrimeCoef b m N v t - v * (betaStar b / (48 * Real.pi ^ 2))) * x ^ 2 := by ring
      rw [heq]
      have h := (abs_add_le _ _).trans (add_le_add hνstep (show
        |(betaPrimeCoef b m N v t - v * (betaStar b / (48 * Real.pi ^ 2))) * x ^ 2| ≤
          5 / 4 * (Cc * e) * x ^ 2 by
          rw [abs_mul, abs_of_nonneg (sq_nonneg x)]
          exact mul_le_mul_of_nonneg_right hco₂ (sq_nonneg x)))
      refine h.trans ?_
      have h₁ : Ca ≤ C := by dsimp only [C]; linarith only [hCt, hCb, hCc]
      have h₂ : 5 / 4 * Cc ≤ C := by dsimp only [C]; linarith only [hCt, hCa, hCb, hCc]
      linarith only [mul_le_mul_of_nonneg_right h₁ hpos, mul_le_mul_of_nonneg_right h₂ herr]
    dsimp only [x, v, t, e, p, q] at hhg hhν
    rw [hg' m hm.le, hg' (m + 1) hm'] at hhg
    rw [hν m hm.le, hν (m + 1) hm', hg' m hm.le] at hhν
    exact ⟨hhg, hhν⟩

private theorem flowErrors_tendsto {b : ℕ} (hb : (1 : ℝ) < b) (θ : ℝ) {c : ℝ} (hc : 0 < c)
    (m : ℕ) :
    Tendsto (fun M : ℕ => θ / ((b : ℝ) ^ M) ^ 2) atTop (𝓝 0) ∧
    Tendsto (fun M : ℕ => schedAt b M θ m) atTop (𝓝 0) ∧
    Tendsto (fun M : ℕ => ((b : ℝ) ^ m / (b : ℝ) ^ M) ^ c) atTop (𝓝 0) := by
  have hb₀ : (0 : ℝ) < b := zero_lt_one.trans hb
  have hi := tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt hb)
  have ht (w : ℝ) : Tendsto (fun M : ℕ => w / ((b : ℝ) ^ M) ^ 2) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, inv_pow, div_eq_mul_inv, zero_pow (by decide : (2 : ℕ) ≠ 0),
      mul_zero] using (hi.pow 2).const_mul w
  refine ⟨ht θ, ?_, ?_⟩
  · convert ht (θ * ((b : ℝ) ^ m) ^ 2) using 1
    funext M
    unfold schedAt
    rw [mul_sub, zpow_sub₀ hb₀.ne']
    rw [show (2 : ℤ) * m = (m : ℤ) * 2 by ring, show (2 : ℤ) * M = (M : ℤ) * 2 by ring,
      zpow_mul, zpow_mul, zpow_natCast, zpow_natCast, zpow_ofNat, zpow_ofNat]
    ring
  · have hh := (Real.continuous_rpow_const hc.le).continuousAt.tendsto.comp
      (hi.const_mul ((b : ℝ) ^ m))
    simpa only [Function.comp_def, mul_zero, Real.zero_rpow hc.ne', div_eq_mul_inv] using hh

/-- Step 4 of Proposition 9.5 for a tuned flow with given coordinate limits.
The finite-depth bounds pass to the limits of the fields of `TunedFlow`. -/
public theorem criticalFlow_flowEstimates (hTune : TunedMass.Stmt) (hStep : OneStep.Stmt)
    (hCoef : FlowCoefficients.Stmt) :
    TunedSetup.Eventually fun D => ∃ c > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ T : TunedFlow D g,
        T.critNu 0 = 1 ∧ |T.critG 0 - g| ≤ C * g ^ 2 ∧
        (∀ m : ℕ, c / (g⁻¹ + m) ≤ T.critG m ∧ T.critG m ≤ C / (g⁻¹ + m) ∧
          |T.critNu m - 1| ≤ 1 / 4) ∧
        (∀ m : ℕ,
          |T.critG (m + 1) - (T.critG m - betaStar D.b * T.critG m ^ 2)| ≤
            C * (T.critG m ^ 3 + ((D.b : ℝ) ^ m) ^ (-c) * T.critG m ^ 2) ∧
          |T.critNu (m + 1) - T.critNu m * (1 + betaStar D.b * T.critG m ^ 2 / (48 * Real.pi ^ 2))| ≤
            C * (T.critG m ^ 3 + ((D.b : ℝ) ^ m) ^ (-c) * T.critG m ^ 2)) ∧
        (∀ m : ℕ, |1 / T.critG m - (1 / g + betaStar D.b * m)| ≤ C * (1 + Real.log (1 + g * m))) ∧
        Summable (fun i => T.critG i ^ 2) ∧
        (∀ m : ℕ, |(∑' i, T.critG (m + i) ^ 2) - T.critG m / betaStar D.b| ≤ C * T.critG m ^ 2) ∧
        ∃ V : ℝ, Tendsto T.critNu atTop (𝓝 V) ∧
          (∀ m : ℕ, |(V - T.critNu m) / V - T.critG m / (48 * Real.pi ^ 2)| ≤ C * T.critG m ^ 2) ∧
          |V - (1 + g / (48 * Real.pi ^ 2))| ≤ C * g ^ 2 := by
  have h := criticalFlow_finiteRecursion hTune hStep hCoef
  unfold TunedSetup.Eventually at h ⊢
  filter_upwards [h] with κ h
  filter_upwards [h] with b h
  intro bpos oddb
  filter_upwards [h bpos oddb] with θ h
  intro Q Qpos hratio
  filter_upwards [h Q Qpos hratio] with Cbar h
  filter_upwards [h] with W h
  obtain ⟨hb, c, hc, E, hE, h⟩ := h
  have hb₁ : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  let q : ℝ := (b : ℝ) ^ (-c)
  have hq : 0 ≤ q := by positivity
  have hq₁ : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg hb₁ (neg_lt_zero.mpr hc)
  have hβ : 0 < betaStar b := by
    unfold betaStar
    exact div_pos (mul_pos (by norm_num) (Real.log_pos hb₁)) (by positivity)
  have hk : 0 < 48 * Real.pi ^ 2 := by positivity
  obtain ⟨A, hA, hs⟩ := criticalFlow_recursionConsequences hc hE hq hq₁ hβ hk hE.le
  let C := E + A
  refine ⟨c, hc, C, by positivity, ?_⟩
  have hEC : E ≤ C := le_add_of_nonneg_right hA.le
  have hAC : A ≤ C := le_add_of_nonneg_left hE.le
  have hsmall : ∀ᶠ g : ℝ in 𝓝[>] 0, g < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  filter_upwards [h, self_mem_nhdsWithin, hsmall] with g h hg hg₁
  have hg₀ : 0 < g := hg
  intro T
  have ht (m : ℕ) := flowErrors_tendsto hb₁ θ hc m
  have hν₀ : T.critNu 0 = 1 :=
    tendsto_nhds_unique (T.tendsto_nu 0) (tendsto_const_nhds.congr'
      ((eventually_ge_atTop 1).mono fun M hM => (h T M hM).1.symm))
  have hg₀' : |T.critG 0 - g| ≤ E * g ^ 2 := by
    have hh := (tendsto_const_nhds (x := g)).add (ht 0).1
    rw [add_zero] at hh
    have hh' := hh.const_mul (E * g)
    rw [show E * g * g = E * g ^ 2 by ring] at hh'
    exact le_of_tendsto_of_tendsto ((T.tendsto_coup 0).sub_const g).abs hh'
      ((eventually_ge_atTop 1).mono fun M hM => (h T M hM).2.1)
  have hsize (m : ℕ) : c / (g⁻¹ + m) ≤ T.critG m ∧ T.critG m ≤ E / (g⁻¹ + m) ∧
      |T.critNu m - 1| ≤ 1 / 4 := by
    have he := (eventually_ge_atTop (max 1 m)).mono
      (fun M hM => (h T M ((le_max_left 1 m).trans hM)).2.2.1 m ((le_max_right 1 m).trans hM))
    exact ⟨ge_of_tendsto (T.tendsto_coup m) (he.mono fun _ hM => hM.1),
      le_of_tendsto (T.tendsto_coup m) (he.mono fun _ hM => hM.2.1),
      le_of_tendsto ((T.tendsto_nu m).sub_const 1).abs (he.mono fun _ hM => hM.2.2)⟩
  have hlimit (m : ℕ) :
      |T.critG (m + 1) - (T.critG m - betaStar b * T.critG m ^ 2)| ≤
        E * (T.critG m ^ 3 + q ^ m * T.critG m ^ 2) ∧
      |T.critNu (m + 1) - T.critNu m * (1 + betaStar b * T.critG m ^ 2 / (48 * Real.pi ^ 2))| ≤
        E * (T.critG m ^ 3 + q ^ m * T.critG m ^ 2) := by
    have hx := T.tendsto_coup m
    have hn := T.tendsto_nu m
    have ht' := (ht m).2.1
    have hp : q ^ m = ((b : ℝ) ^ m) ^ (-c) :=
      Real.rpow_pow_comm (by positivity) (-c) m
    have herr := (((hx.pow 3).add ((ht'.pow 2).mul (hx.pow 2))).add
      (((tendsto_const_nhds (x := q ^ m)).add (ht m).2.2).mul (hx.pow 2))).const_mul E
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, add_zero] at herr
    rw [hp] at herr
    have he := (eventually_ge_atTop (m + 1)).mono
      (fun M hM => (h T M (by omega)).2.2.2 m (by omega))
    rw [hp]
    refine ⟨le_of_tendsto_of_tendsto ((T.tendsto_coup (m + 1)).sub
        (hx.sub ((hx.pow 2).const_mul (betaStar b)))).abs herr (he.mono fun _ hM => hM.1),
      le_of_tendsto_of_tendsto ?_ herr (he.mono fun _ hM => hM.2)⟩
    exact ((T.tendsto_nu (m + 1)).sub (hn.mul (((hx.pow 2).const_mul (betaStar b)).div_const
      (48 * Real.pi ^ 2) |>.const_add 1))).abs
  obtain ⟨hinv, hsum, htail, V, hV, hVerr, hVinit⟩ :=
    hs hg₀ hg₁.le hν₀ hg₀' (fun m => (hsize m).1) (fun m => (hsize m).2.1)
      (fun m => (hsize m).2.2) (fun m => (hlimit m).1) (fun m => (hlimit m).2)
  refine ⟨hν₀, hg₀'.trans (mul_le_mul_of_nonneg_right hEC (sq_nonneg g)), ?_, ?_, ?_, hsum, ?_,
    V, hV, ?_, hVinit.trans (mul_le_mul_of_nonneg_right hAC (sq_nonneg g))⟩
  · intro m
    obtain ⟨hl, hu, hv⟩ := hsize m
    exact ⟨hl, hu.trans (div_le_div_of_nonneg_right hEC (by positivity)), hv⟩
  · intro m
    have hp : q ^ m = ((b : ℝ) ^ m) ^ (-c) := Real.rpow_pow_comm (by positivity) (-c) m
    have hpos : 0 ≤ T.critG m := (div_nonneg hc.le (by positivity)).trans (hsize m).1
    have hh := mul_le_mul_of_nonneg_right hEC
      (show 0 ≤ T.critG m ^ 3 + q ^ m * T.critG m ^ 2 by positivity)
    rw [← hp]
    exact ⟨(hlimit m).1.trans hh, (hlimit m).2.trans hh⟩
  · intro m
    have hh : 0 ≤ Real.log (1 + g * m) := Real.log_nonneg (le_add_of_nonneg_right (by positivity))
    exact (hinv m).trans (mul_le_mul_of_nonneg_right hAC (by positivity))
  · intro m
    exact (htail m).trans (mul_le_mul_of_nonneg_right hAC (sq_nonneg _))
  · intro m
    exact (hVerr m).trans (mul_le_mul_of_nonneg_right hAC (sq_nonneg _))

end Phi44.Proofs
