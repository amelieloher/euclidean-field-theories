module

public import Phi44.Statements.S9.TunedTori
public import Phi44.Statements.S9.CriticalPoint
public import Phi44.Statements.S9.TwoMassesAtStop
public import Phi44.Statements.S8b.MovingStop
public import Phi44.Statements.S8b.TunedMass
public import Phi44.Statements.S9.ExtremalMeasures
public import Phi44.Statements.S9.GibbsMoments
public import Phi44.Statements.Foundations.S9.Correlation
import Phi44.Proofs.S9.Tori.Pressure
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Sequences

/-! Theorem 9.4, part B, at paper lines 2858–2901. -/

open Filter MeasureTheory Set
open scoped Topology

namespace Phi44.Proofs.Tori

/-- Sides of depth tori diverge as the depth grows. -/
private theorem side_tendsto (D : TunedSetup) (hb : 3 ≤ D.b) :
    Tendsto D.side atTop atTop := by
  have hb' : (1 : ℝ) < (D.b : ℝ) := by exact_mod_cast (show 1 < D.b by omega)
  have hQ : 0 < (D.Q : ℝ) := by exact_mod_cast D.Q_pos
  have ht := (tendsto_pow_atTop_atTop_of_one_lt hb').const_mul_atTop hQ
  apply (tendsto_natCast_atTop_iff (R := ℝ)).1
  simpa only [Function.comp_def, TunedSetup.side, levelSide, Nat.sub_zero, Nat.cast_mul, Nat.cast_pow] using ht

private theorem scale_inverse_tendsto (D : TunedSetup) (hb : 3 ≤ D.b) :
    Tendsto (fun n => (D.ell n ^ 2)⁻¹) atTop (𝓝 0) := by
  have hb' : (1 : ℝ) < (D.b : ℝ) := by exact_mod_cast (show 1 < D.b by omega)
  exact ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
    (tendsto_pow_atTop_atTop_of_one_lt hb')).inv_tendsto_atTop

private theorem scale_window_tendsto (D : TunedSetup) (hb : 3 ≤ D.b) {g : ℝ} (hg : 0 < g) :
    Tendsto (fun n : ℕ => (D.ell n ^ 2)⁻¹ * (1 + g * n) ^ (1 / 3 : ℝ)) atTop (𝓝 0) := by
  have hb' : (1 : ℝ) < (D.b : ℝ) := by exact_mod_cast (show 1 < D.b by omega)
  have hpoly : Tendsto (fun n : ℕ => (1 + g * (n : ℝ)) / (D.b : ℝ) ^ n) atTop (𝓝 0) := by
    have hc := (tendsto_pow_atTop_atTop_of_one_lt hb').inv_tendsto_atTop
    have hn := tendsto_pow_const_div_const_pow_of_one_lt 1 hb'
    refine (show Tendsto (fun n : ℕ => ((D.b : ℝ) ^ n)⁻¹ + g * ((n : ℝ) / (D.b : ℝ) ^ n))
      atTop (𝓝 0) by simpa only [zero_add, mul_zero, pow_one, Pi.inv_apply] using hc.add (hn.const_mul g)).congr ?_
    intro n
    rw [add_div, one_div, mul_div_assoc]
  refine squeeze_zero (fun n => by positivity) (fun n => ?_) hpoly
  have hbase : 1 ≤ 1 + g * (n : ℝ) := le_add_of_nonneg_right (by positivity)
  have hrpow : (1 + g * (n : ℝ)) ^ (1 / 3 : ℝ) ≤ 1 + g * (n : ℝ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hbase
      (show (1 / 3 : ℝ) ≤ 1 by norm_num)
  have hell : 1 ≤ D.ell n := one_le_pow₀ hb'.le
  have hdenom : D.ell n ≤ D.ell n ^ 2 := by nlinarith
  exact (mul_le_mul (inv_anti₀ (lt_of_lt_of_le zero_lt_one hell) hdenom) hrpow
    (by positivity) (by positivity)).trans_eq (by rw [div_eq_mul_inv, mul_comm]; rfl)

private theorem scale_below_tendsto (D : TunedSetup) (hb : 3 ≤ D.b) {g : ℝ} (hg : 0 < g)
    {E A : ℝ} (hE : 0 ≤ E) (hA : 0 ≤ A) :
    Tendsto (fun n : ℕ => E * A * (D.ell n ^ 2)⁻¹ * (g⁻¹ + n)⁻¹ * (1 + g * n) ^ (1 / 3 : ℝ))
      atTop (𝓝 0) := by
  refine squeeze_zero (fun n => by positivity) (fun n => ?_)
    (show Tendsto (fun n : ℕ => (E * A * g) * ((D.ell n ^ 2)⁻¹ * (1 + g * n) ^ (1 / 3 : ℝ)))
      atTop (𝓝 0) by simpa only [mul_zero] using (scale_window_tendsto D hb hg).const_mul (E * A * g))
  have hi : (g⁻¹ + (n : ℝ))⁻¹ ≤ g := by
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hg) (le_add_of_nonneg_right (Nat.cast_nonneg (α := ℝ) n))
  calc
    _ ≤ E * A * (D.ell n ^ 2)⁻¹ * g * (1 + g * n) ^ (1 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi (by positivity)) (by positivity)
    _ = _ := by ring

private theorem right_slope_limit {f : ℝ → ℝ} {a : ℝ}
    (hd : HasDerivWithinAt f a (Ici 0) 0) :
    Tendsto (fun h => (f h - f 0) / h) (𝓝[>] 0) (𝓝 a) := by
  have hh := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl (0 : ℝ))).1 hd.Ioi_of_Ici
  exact hh.congr fun h => by rw [slope_def_field, sub_zero]

private theorem phase_on_subsequence (hd : DataGibbsIsProbability.Stmt)
    (hGKS : GriffithsGinibre.Stmt) (hext : ExtremalMeasures.Stmt)
    (hp : PressureLimit.Stmt) {g : ℝ} (hg : 0 < g)
    {L : ℕ → ℕ} [∀ M, NeZero (L M)] (hL : Tendsto L atTop atTop)
    {lam : ℕ → ℝ} {a : ℝ} {σ : ℕ → ℕ} (hσ : StrictMono σ)
    (ha : Tendsto (lam ∘ σ) atTop (𝓝 a))
    (hcomp : ∀ ε > (0 : ℝ), ∃ B d : ℝ, 0 < d ∧ ∀ᶠ M in atTop, ∀ h : ℝ, 0 ≤ h →
      torusPressure (L M) (lam M + ε) g h - torusPressure (L M) (lam M + ε) g 0 ≤ B * h ^ 2 ∧
      d * h - Real.log 2 / (L M : ℝ) ^ 4 ≤
        torusPressure (L M) (lam M - ε) g h - torusPressure (L M) (lam M - ε) g 0) :
    ∀ m : ℝ, (a < m → HasDerivWithinAt (pressure g m) 0 (Ici 0) 0) ∧
      (m < a → ∀ γ, IsLargestTemperedGibbs g m γ → 0 < ∫ φ, φ 0 ∂γ) := by
  have hLσ := hL.comp hσ.tendsto_atTop
  have hLpred : Tendsto (fun j => L (σ j) - 1) atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [tendsto_atTop.1 hLσ (k + 1)] with j hj
    change k + 1 ≤ L (σ j) at hj
    omega
  have hpσ (m h : ℝ) :
      Tendsto (fun j => torusPressure (L (σ j)) m g h) atTop (𝓝 (pressure g m h)) := by
    refine ((hp g hg m h).2.2.1.comp hLpred).congr fun j => ?_
    have hj : L (σ j) ≠ 0 := NeZero.ne _
    have hside : L (σ j) - 1 + 1 = L (σ j) := by omega
    simp only [Function.comp_apply, hside]
  have hdecay : Tendsto (fun j => Real.log 2 / (L (σ j) : ℝ) ^ 4) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 4 ≠ 0)).comp
      (tendsto_natCast_atTop_atTop.comp hLσ))
  have hnonneg (m h : ℝ) (hh : 0 ≤ h) : 0 ≤ pressure g m h - pressure g m 0 :=
    ge_of_tendsto' ((hpσ m h).sub (hpσ m 0)) fun j =>
      pressure_nonnegative (N := L (σ j)) hd hGKS hg m hh
  intro m
  have hder (γ : Measure Field) (hγ : IsLargestTemperedGibbs g m γ) :=
    ((hext g hg m).2.2.2.1 γ hγ).2.2
  constructor
  · intro hm
    obtain ⟨γ, hγ, _⟩ := (hext g hg m).2.1
    let ε := (m - a) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨B, d, _, hB⟩ := hcomp ε hε
    have hq (h : ℝ) (hh : 0 ≤ h) : pressure g m h - pressure g m 0 ≤ B * h ^ 2 := by
      apply le_of_tendsto ((hpσ m h).sub (hpσ m 0))
      filter_upwards [hσ.tendsto_atTop.eventually hB,
        ha.eventually (gt_mem_nhds (show a < m - ε by dsimp [ε]; linarith))] with j hj hj'
      have hmass : lam (σ j) + ε ≤ m := by
        change lam (σ j) < m - ε at hj'
        linarith
      exact (pressure_mass_antitone (N := L (σ j)) hd hGKS hg hh hmass).trans (hj h hh).1
    have hlim := right_slope_limit (hder γ hγ)
    have hpos : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
    have hl := ge_of_tendsto hlim <| hpos.mono fun h hh => div_nonneg (hnonneg m h hh.le) hh.le
    have ht : Tendsto (fun h : ℝ => h) (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have hu := le_of_tendsto_of_tendsto hlim
      (show Tendsto (fun h : ℝ => B * h) (𝓝[>] 0) (𝓝 0) by
        simpa only [mul_zero] using tendsto_const_nhds.mul ht)
      (hpos.mono fun h hh => (div_le_iff₀ hh).2 (by nlinarith only [hq h hh.le]))
    have hγder := hder γ hγ
    rwa [le_antisymm hu hl] at hγder
  · intro hm γ hγ
    let ε := (a - m) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨B, d, hdpos, hB⟩ := hcomp ε hε
    have hq (h : ℝ) (hh : 0 ≤ h) : d * h ≤ pressure g m h - pressure g m 0 := by
      apply le_of_tendsto_of_tendsto
        (show Tendsto (fun j => d * h - Real.log 2 / (L (σ j) : ℝ) ^ 4) atTop (𝓝 (d * h)) by
          simpa only [sub_zero] using tendsto_const_nhds.sub hdecay)
        ((hpσ m h).sub (hpσ m 0))
      filter_upwards [hσ.tendsto_atTop.eventually hB,
        ha.eventually (lt_mem_nhds (show m + ε < a by dsimp [ε]; linarith))] with j hj hj'
      have hmass : m ≤ lam (σ j) - ε := by
        change m + ε < lam (σ j) at hj'
        linarith
      exact (hj h hh).2.trans (pressure_mass_antitone (N := L (σ j)) hd hGKS hg hh hmass)
    have hpos : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
    exact hdpos.trans_le (ge_of_tendsto (right_slope_limit (hder γ hγ)) <|
      hpos.mono fun h hh => (le_div_iff₀ hh).2 (hq h hh.le))

/-- Subsequential compactness for growing tori whose bare masses converge. -/
private theorem torus_subsequence (hmom : GibbsMoments.Stmt)
    {g a : ℝ} (hg : 0 < g) {L : ℕ → ℕ} [∀ M, NeZero (L M)] {mass : ℕ → ℝ}
    (hL : Tendsto L atTop atTop) (hmass : Tendsto mass atTop (𝓝 a)) :
    ∃ (σ : ℕ → ℕ) (μ : Measure Field), StrictMono σ ∧ IsTemperedGibbs g a 0 μ ∧
      ConvergesLocallyWithMoments (fun n => torusLaw (L (σ n)) (torusGibbs (L (σ n)) (mass (σ n)) g)) μ := by
  obtain ⟨_, _, _, _, htorus⟩ := hmom g hg {(a, (0 : ℝ))} isCompact_singleton
  let L' (n : ℕ) := L n - 1
  have hL' : Tendsto L' atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [tendsto_atTop.1 hL (k + 1)] with n hn
    dsimp only [L']
    omega
  obtain ⟨σ, μ, hσ, hμ, hconv⟩ := htorus a 0 mass (fun _ => 0) L' hL' hmass tendsto_const_nhds
  have hL'eq (n : ℕ) : L' n + 1 = L n := by
    have hne : L n ≠ 0 := NeZero.ne _
    dsimp only [L']
    omega
  have hchange (N N' : ℕ) [NeZero N] [NeZero N'] (he : N = N') (m : ℝ) :
      torusLaw N (torusGibbsField N m g 0) = torusLaw N' (torusGibbs N' m g) := by
    subst N'
    rw [torusGibbsField_zero]
  have hmeas (n : ℕ) := hchange _ _ (hL'eq (σ n)) (mass (σ n))
  exact ⟨σ, μ, hσ, hμ, by simpa only [hmeas] using hconv⟩

private theorem extremal_means (hext : ExtremalMeasures.Stmt) (hp : PressureLimit.Stmt)
    {g m : ℝ} (hg : 0 < g) {μ ν : Measure Field}
    (hμ : IsLargestTemperedGibbs g m μ) (hν : IsSmallestTemperedGibbs g m ν) :
    (∫ φ, φ 0 ∂μ) = -(∫ φ, φ 0 ∂ν) := by
  have hright := ((hext g hg m).2.2.2.1 μ hμ).2.2
  have hleft := ((hext g hg m).2.2.2.2.1 ν hν).2.2
  have hneg : MapsTo (fun x : ℝ => -x) (Ici 0) (Iic 0) := fun _ hx => neg_nonpos.mpr hx
  have hflip := hleft.comp_of_eq 0
    (hasDerivAt_neg' (x := (0 : ℝ))).hasDerivWithinAt hneg (by simp only [neg_zero])
  have heq : pressure g m ∘ (fun x : ℝ => -x) = pressure g m :=
    funext (limit_pressure_even hp hg m)
  rw [heq, mul_neg_one] at hflip
  exact tendsto_nhds_unique (right_slope_limit hright) (right_slope_limit hflip)

private theorem tuned_mass_limit
    (hd : DataGibbsIsProbability.Stmt) (hGKS : GriffithsGinibre.Stmt)
    (hext : ExtremalMeasures.Stmt) (hp : PressureLimit.Stmt)
    (D : TunedSetup) (hb : 3 ≤ D.b) {g A B C E c : ℝ}
    (hg : 0 < g) (hA : 1 ≤ A) (hC : 0 < C) (hE : 0 < E) (hc : 0 < c)
    (huniq : ∀ m, criticalMass g ≤ m → ∃! μ, IsTemperedGibbs g m 0 μ)
    (hmag : ∀ m, m < criticalMass g → ∀ μ, IsLargestTemperedGibbs g m μ → 0 < ∫ φ, φ 0 ∂μ)
    {mass : ℕ → ℝ}
    (hmass : ∀ M ≥ 1, |mass M - -(3 * g * latticeGreen 0)| ≤ C * (g ^ 2 + (D.ell M ^ 2)⁻¹))
    (hstops : ∀ n ≥ 1, ∃ M₀ : ℕ, ∀ M ≥ n, ∃ plus minus : ℝ,
      |plus - mass M| ≤ C * (D.ell n ^ 2)⁻¹ * (1 + g * n) ^ (1 / 3 : ℝ) ∧
      mass M - minus ≤ E * A * (D.ell n ^ 2)⁻¹ * (g⁻¹ + n)⁻¹ * (1 + g * n) ^ (1 / 3 : ℝ) ∧
      (∀ h ≥ 0, torusPressure (D.side M) plus g h - torusPressure (D.side M) plus g 0 ≤
        B * D.ell n ^ 2 * h ^ 2) ∧
      (M₀ ≤ M → ∀ h ≥ 0,
        c * (D.ell n)⁻¹ * (g⁻¹ + n) ^ (-(1 / 2 : ℝ)) * h - Real.log 2 / (D.side M : ℝ) ^ 4 ≤
          torusPressure (D.side M) minus g h - torusPressure (D.side M) minus g 0)) :
    Tendsto mass atTop (𝓝 (criticalMass g)) := by
  let center := -(3 * g * latticeGreen 0)
  let K := C * (g ^ 2 + 1)
  have hbounded : ∀ᶠ M in atTop, mass M ∈ Icc (center - K) (center + K) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ), (scale_inverse_tendsto D hb).eventually
      (gt_mem_nhds zero_lt_one)] with M hM hsmall
    have h : |mass M - center| ≤ K :=
      (hmass M hM).trans (mul_le_mul_of_nonneg_left (add_le_add_right hsmall.le (g ^ 2)) hC.le)
    exact ⟨by linarith only [(abs_le.mp h).1], by linarith only [(abs_le.mp h).2]⟩
  have hcomp (ε : ℝ) (hε : 0 < ε) : ∃ U d : ℝ, 0 < d ∧ ∀ᶠ M in atTop, ∀ h ≥ 0,
      torusPressure (D.side M) (mass M + ε) g h - torusPressure (D.side M) (mass M + ε) g 0 ≤ U * h ^ 2 ∧
      d * h - Real.log 2 / (D.side M : ℝ) ^ 4 ≤
        torusPressure (D.side M) (mass M - ε) g h - torusPressure (D.side M) (mass M - ε) g 0 := by
    have hplus := (scale_window_tendsto D hb hg).const_mul C
    rw [mul_zero] at hplus
    have hplus' := hplus.eventually (gt_mem_nhds hε)
    have hbelow := (scale_below_tendsto D hb hg hE.le (zero_le_one.trans hA)).eventually (gt_mem_nhds hε)
    obtain ⟨n, hn, hnplus, hnbelow⟩ := ((eventually_ge_atTop (1 : ℕ)).and (hplus'.and hbelow)).exists
    obtain ⟨M₀, hstop⟩ := hstops n hn
    have hell : 0 < D.ell n := pow_pos (Nat.cast_pos.mpr D.b_pos) _
    refine ⟨B * D.ell n ^ 2, c * (D.ell n)⁻¹ * (g⁻¹ + n) ^ (-(1 / 2 : ℝ)), by positivity, ?_⟩
    filter_upwards [eventually_ge_atTop n, eventually_ge_atTop M₀] with M hM hM₀
    obtain ⟨plus, minus, hclose, hclose', hp', hm'⟩ := hstop M hM
    intro h hh
    have hpMass : plus ≤ mass M + ε := by
      rw [← mul_assoc] at hnplus
      linarith only [(abs_le.mp hclose).2, hnplus]
    have hmMass : mass M - ε ≤ minus := by linarith only [hclose', hnbelow]
    have hmono := pressure_mass_antitone (N := D.side M) hd hGKS hg hh
    exact ⟨(hmono hpMass).trans (hp' h hh), (hm' hM₀ h hh).trans (hmono hmMass)⟩
  apply isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt hbounded
  intro a _ ha
  obtain ⟨σ, hσ, ht⟩ := ha.tendsto_subseq
  have hphase := phase_on_subsequence hd hGKS hext hp hg (side_tendsto D hb) hσ ht hcomp
  rcases lt_trichotomy a (criticalMass g) with hlt | heq | hgt
  · exfalso
    let m := (a + criticalMass g) / 2
    have hm : a < m := by dsimp [m]; linarith
    have hm' : m < criticalMass g := by dsimp [m]; linarith
    obtain ⟨μ, hμ, _⟩ := (hext g hg m).2.1
    have hright := ((hext g hg m).2.2.2.1 μ hμ).2.2
    have hs := tendsto_nhds_unique (right_slope_limit hright) (right_slope_limit ((hphase m).1 hm))
    exact (hmag m hm' μ hμ).ne' hs
  · exact heq
  · exfalso
    let m := (a + criticalMass g) / 2
    have hm : m < a := by dsimp [m]; linarith
    have hm' : criticalMass g ≤ m := by dsimp [m]; linarith
    obtain ⟨μ, hμ, _⟩ := (hext g hg m).2.1
    obtain ⟨ν, hν, _⟩ := (hext g hg m).2.2.1
    have hpos := (hphase m).2 hm μ hμ
    have heq := (huniq m hm').unique hμ.1 hν.1
    have hmeans := extremal_means hext hp hg hμ hν
    rw [← heq] at hmeans
    linarith only [hpos, hmeans]

private theorem eventually_of_subsequences {P : ℕ → Prop}
    (h : ∀ σ : ℕ → ℕ, StrictMono σ → ∃ τ : ℕ → ℕ, StrictMono τ ∧
      ∀ᶠ n in atTop, P (σ (τ n))) :
    ∀ᶠ n in atTop, P n := by
  by_contra he
  obtain ⟨σ, hσ, hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp he)
  obtain ⟨τ, _, hgood⟩ := h σ hσ
  obtain ⟨n, hn⟩ := hgood.exists
  exact hbad (τ n) hn

private theorem tuned_torus_limit (hmom : GibbsMoments.Stmt)
    (D : TunedSetup) (hb : 3 ≤ D.b) {g : ℝ} (hg : 0 < g)
    {mass : ℕ → ℝ} (hmass : Tendsto mass atTop (𝓝 (criticalMass g)))
    (huniq : ∃! μ, IsTemperedGibbs g (criticalMass g) 0 μ)
    (hlaw : IsTemperedGibbs g (criticalMass g) 0 (criticalLaw g)) :
    ConvergesLocallyWithMoments
      (fun M => torusLaw (D.side M) (torusGibbs (D.side M) (mass M) g)) (criticalLaw g) := by
  let μs (M : ℕ) := torusLaw (D.side M) (torusGibbs (D.side M) (mass M) g)
  have hsub (σ : ℕ → ℕ) (hσ : StrictMono σ) : ∃ τ : ℕ → ℕ, StrictMono τ ∧
      ConvergesLocallyWithMoments (fun n => μs (σ (τ n))) (criticalLaw g) := by
    let : ∀ n, NeZero ((D.side ∘ σ) n) := fun n => (inferInstance : NeZero (D.side (σ n)))
    obtain ⟨τ, ν, hτ, hν, hconv⟩ := torus_subsequence hmom hg
      ((side_tendsto D hb).comp hσ.tendsto_atTop) (hmass.comp hσ.tendsto_atTop)
    exact ⟨τ, hτ, (huniq.unique hν hlaw) ▸ hconv⟩
  intro s F hF hP
  let f (φ : Field) := F (restrictTo s φ)
  obtain ⟨_, _, hconv⟩ := hsub id strictMono_id
  refine ⟨(hconv s F hF hP).1, ?_, ?_⟩
  · apply eventually_of_subsequences (P := fun n => Integrable f (μs n))
    intro σ hσ
    obtain ⟨ρ, hρ, hlocal⟩ := hsub σ hσ
    exact ⟨ρ, hρ, (hlocal s F hF hP).2.1⟩
  · refine tendsto_def.2 fun U hU => eventually_of_subsequences ?_
    intro σ hσ
    obtain ⟨ρ, hρ, hlocal⟩ := hsub σ hσ
    exact ⟨ρ, hρ, (hlocal s F hF hP).2.2.eventually hU⟩

end Phi44.Proofs.Tori

namespace Phi44.Proofs

open Tori

/-- The tuned masses converge to the critical mass, and their tori converge locally with moments. -/
public theorem tunedTori_of (h1 : Phi44.CriticalPoint.Stmt) (h2 : Phi44.TwoMassesAtStop.Stmt)
    (h3 : Phi44.MovingStop.Stmt) (h4 : Phi44.BelowTunedMass.Stmt) (h5 : Phi44.TunedMass.Stmt)
    (h6 : Phi44.ExtremalMeasures.Stmt) (h7 : Phi44.PressureLimit.Stmt) (h8 : Phi44.GibbsMoments.Stmt)
    (h9 : Phi44.GriffithsGinibre.Stmt) (h10 : Phi44.DataGibbsIsProbability.Stmt) :
    Phi44.TunedTori.Stmt := by
  classical
  unfold TunedTori.Stmt TunedSetup.Eventually
  unfold TwoMassesAtStop.Stmt at h2
  unfold MovingStop.Stmt at h3
  unfold BelowTunedMass.Stmt at h4
  unfold TunedMass.Stmt at h5
  obtain ⟨g₀, hg₀, _, _, _, _, hcritical⟩ := h1
  obtain ⟨ϱ, h4, h5⟩ := (h4.and h5).exists
  obtain ⟨κ, h4, h5⟩ := (h4.and h5).exists
  obtain ⟨δ, h4, h5⟩ := (h4.and h5).exists
  obtain ⟨Λ, h4, h5⟩ := (h4.and h5).exists
  obtain ⟨ϱ', h4, h5⟩ := (h4.and h5).exists
  apply Eventually.of_forall
  intro kap
  filter_upwards [eventually_ge_atTop (3 : ℕ), h2, h3, h4, h5] with b hb h2 h3 h4 h5
  intro hbpos hodd
  let : NeZero b := ⟨hbpos.ne'⟩
  filter_upwards [h2 hodd, h3 hodd, h4 hodd, h5 hodd] with θ h2 h3 h4 h5
  intro Q hQpos hQ
  let : NeZero Q := ⟨hQpos.ne'⟩
  obtain ⟨Λ', h4, h5⟩ := (h4.and h5).exists
  obtain ⟨ς, h4, h5⟩ := (h4.and h5).exists
  obtain ⟨K, h4, h5⟩ := ((h4 Q hQ).and (h5 Q hQ)).exists
  obtain ⟨A, hA, h2⟩ := h2 Q hQ
  obtain ⟨_, _, E, hE, h4⟩ := h4
  obtain ⟨_, _, _, _, h5⟩ := h5
  filter_upwards [h2, h3 Q hQ, h4 A hA, h5] with Cbar h2 h3 h4 h5
  filter_upwards [h2, h3, h4, h5] with K' h2 h3 h4 h5
  obtain ⟨c, hc, B, _, h2⟩ := h2
  obtain ⟨C, hC, h3⟩ := h3
  have hgsmall : ∀ᶠ g : ℝ in 𝓝[>] 0, g ∈ Ioc 0 g₀ :=
    mem_nhdsGT_iff_exists_Ioc_subset.mpr ⟨g₀, hg₀, Subset.rfl⟩
  filter_upwards [h2, h3, h4, h5, hgsmall] with g h2 h3 h4 h5 hg
  intro mass hmass
  let D : TunedSetup := ⟨kap, b, θ, Q, Cbar, K', hbpos, hQpos⟩
  obtain ⟨_, _, _, _, huniq, hmag, _, hlaw, _⟩ := hcritical g hg.1 hg.2
  have hθI : θ ∈ Icc (θ / (b : ℝ) ^ 2) θ := by
    have hb' : (3 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    exact ⟨div_le_self hQ.1.le (by nlinarith), le_rfl⟩
  let stop (M n : ℕ) (hn : 1 ≤ n) (hnM : n ≤ M) (u : ℝ) (hu : u ∈ Icc (θ / (b : ℝ) ^ 2) θ) :
      Stop b θ M := ⟨n, u, hb, hodd, hQ.1, hn, hnM, hu.1, hu.2⟩
  have hex (M n : ℕ) (hn : 1 ≤ n) (hnM : n ≤ M) :
      ∃ Lam : ℝ → ℝ, ∀ u ∈ Icc (θ / (b : ℝ) ^ 2) θ,
        IsStopMass b Q M θ g n u Cbar K' (Lam u) := by
    let Lam (u : ℝ) := if hu : u ∈ Icc (θ / (b : ℝ) ^ 2) θ then
      (h5 M (stop M n hn hnM u hu)).1.exists.choose else 0
    refine ⟨Lam, fun u hu => ?_⟩
    simpa only [Lam, dite_eq_left hu, stop] using (h5 M (stop M n hn hnM u hu)).1.exists.choose_spec
  have hbare (M : ℕ) (hM : 1 ≤ M) :
      |mass M - -(3 * g * latticeGreen 0)| ≤ C * (g ^ 2 + (D.ell M ^ 2)⁻¹) := by
    obtain ⟨Lam, hLam⟩ := hex M M hM le_rfl
    have heq : Lam θ = mass M :=
      (h5 M (stop M M hM le_rfl θ hθI)).1.unique (hLam θ hθI) (hmass M hM)
    have hbound := ((h3 M M hM le_rfl Lam hLam (mass M) (hmass M hM)).2.1 θ hθI).2.2
    rwa [heq] at hbound
  have hlimit := tuned_mass_limit h10 h9 h6 h7 D hb hg.1 hA hC hE hc huniq
    (fun m hm => (hmag m hm).2) hbare (B := B) (by
      intro n hn
      obtain ⟨M₀, hpress⟩ := h2 n hn
      refine ⟨M₀, fun M hM => ?_⟩
      obtain ⟨Lam, hLam⟩ := hex M n hn hM
      obtain ⟨minus, hminus, _⟩ := (h4 M n hn hM).1
      have hu := hmass M (hn.trans hM)
      have hplus := hLam θ hθI
      have hab := ((h3 M n hn hM Lam hLam (mass M) hu).2.1 θ hθI).2.1
      have hbelow := (h4 M n hn hM).2 minus hminus (mass M) hu
      refine ⟨Lam θ, minus, hab, hbelow.2.1, ?_, ?_⟩
      · exact fun h hh => ((hpress M hM θ hθI h hh).1 (Lam θ) hplus).2.2.2.2.1
      · exact fun hM₀ h hh => ((hpress M hM θ hθI h hh).2 hM₀ minus hminus).2.2)
  exact ⟨hlimit, tuned_torus_limit h8 D hb hg.1 hlimit (huniq _ le_rfl) hlaw⟩

end Phi44.Proofs
