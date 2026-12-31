module

public import Phi44.Statements.S9.ExtremalMeasures
public import Phi44.Proofs.S9.Crit.Pressure
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Sequences

/-! Identification of the phase boundary from the two finite-volume pressure estimates
of paper lines 2875–2886. -/

open Filter MeasureTheory Set
open scoped Topology

namespace Phi44.Proofs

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
      critical_pressure_nonnegative (N := L (σ j)) hd hGKS hg m hh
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
      exact (critical_pressure_mass_antitone (N := L (σ j)) hd hGKS hg hh hmass).trans (hj h hh).1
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
      exact (hj h hh).2.trans (critical_pressure_mass_antitone (N := L (σ j)) hd hGKS hg hh hmass)
    have hpos : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
    exact hdpos.trans_le (ge_of_tendsto (right_slope_limit (hder γ hγ)) <|
      hpos.mono fun h hh => (le_div_iff₀ hh).2 (hq h hh.le))

/-- The two pressure bounds pick out a single limit of the tuned masses and determine
the phases strictly above and strictly below it. -/
public theorem critical_phase_limit (hd : DataGibbsIsProbability.Stmt)
    (hGKS : GriffithsGinibre.Stmt) (hext : ExtremalMeasures.Stmt) (hp : PressureLimit.Stmt)
    {g : ℝ} (hg : 0 < g)
    {L : ℕ → ℕ} [∀ M, NeZero (L M)] (hL : Tendsto L atTop atTop)
    {lam : ℕ → ℝ} {lo hi : ℝ} (hb : ∀ᶠ M in atTop, lam M ∈ Icc lo hi)
    (hcomp : ∀ ε > (0 : ℝ), ∃ B d : ℝ, 0 < d ∧ ∀ᶠ M in atTop, ∀ h : ℝ, 0 ≤ h →
      torusPressure (L M) (lam M + ε) g h - torusPressure (L M) (lam M + ε) g 0 ≤ B * h ^ 2 ∧
      d * h - Real.log 2 / (L M : ℝ) ^ 4 ≤
        torusPressure (L M) (lam M - ε) g h - torusPressure (L M) (lam M - ε) g 0) :
    ∃ a : ℝ, Tendsto lam atTop (𝓝 a) ∧
      (∀ m : ℝ, a < m → ∃! γ, IsTemperedGibbs g m 0 γ) ∧
      (∀ m : ℝ, m < a →
        (∃ γ, IsLargestTemperedGibbs g m γ) ∧
        ∀ γ, IsLargestTemperedGibbs g m γ → 0 < ∫ φ, φ 0 ∂γ) := by
  have hc : IsCompact (Icc lo hi) := isCompact_Icc
  obtain ⟨a, _, ha⟩ := hc.exists_mapClusterPt (le_principal_iff.mpr (mem_map.mpr hb))
  have hphase (b : ℝ) (hb : MapClusterPt b atTop lam) :
      ∀ m : ℝ, (b < m → HasDerivWithinAt (pressure g m) 0 (Ici 0) 0) ∧
        (m < b → ∀ γ, IsLargestTemperedGibbs g m γ → 0 < ∫ φ, φ 0 ∂γ) := by
    obtain ⟨σ, hσ, ht⟩ := hb.tendsto_subseq
    exact phase_on_subsequence hd hGKS hext hp hg hL hσ ht hcomp
  have haPhase := hphase a ha
  have hunique (b : ℝ) (hb : MapClusterPt b atTop lam) : a ≤ b := by
    by_contra! hlt
    let m := (a + b) / 2
    obtain ⟨γ, hγ, _⟩ := (hext g hg m).2.1
    have hγder := ((hext g hg m).2.2.2.1 γ hγ).2.2
    have hzero := (hphase b hb m).1 (show b < m by dsimp [m]; linarith)
    have hpos := (haPhase m).2 (show m < a by dsimp [m]; linarith) γ hγ
    have heq := tendsto_nhds_unique (right_slope_limit hγder) (right_slope_limit hzero)
    exact hpos.ne' heq
  have huniq (b : ℝ) (_ : b ∈ Icc lo hi) (hb : MapClusterPt b atTop lam) : b = a := by
    refine le_antisymm ?_ (hunique b hb)
    by_contra! hlt
    let m := (a + b) / 2
    obtain ⟨γ, hγ, _⟩ := (hext g hg m).2.1
    have hγder := ((hext g hg m).2.2.2.1 γ hγ).2.2
    have hzero := (haPhase m).1 (show a < m by dsimp [m]; linarith)
    have hpos := (hphase b hb m).2 (show m < b by dsimp [m]; linarith) γ hγ
    have heq := tendsto_nhds_unique (right_slope_limit hγder) (right_slope_limit hzero)
    exact hpos.ne' heq
  refine ⟨a, hc.tendsto_nhds_of_unique_mapClusterPt hb huniq, ?_, ?_⟩
  · intro m hm
    exact (hext g hg m).2.2.2.2.2 ((haPhase m).1 hm)
  · intro m hm
    exact ⟨(hext g hg m).2.1.exists, (haPhase m).2 hm⟩

end Phi44.Proofs
