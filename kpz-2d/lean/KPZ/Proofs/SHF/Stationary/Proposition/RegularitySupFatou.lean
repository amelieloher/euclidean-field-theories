module

public import KPZ.Defs.SHF.Flows
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import KPZ.Proofs.SHF.Stationary.Proposition.RegularityFatou
import Mathlib.Topology.Order.Lattice

/-!
# Proposition 4.1 of the SHF paper, Step 2: Fatou's lemma for a supremum of logarithms

`paper-shf/sections/04-stationary.tex:138`: "The maximum of `|F_1(ν^{(k)}_0, x)|` over a finite set
of points in `B_q` converges in law to that for `ν_0`, so its norm in `L^p` is at most
`C(p) q^{3/4}`, by (e.unif.S). … monotone convergence along finite sets with dense union gives the
supremum."

* `supCut m p v = max_{i ≤ m} logCut m p (v i)`, continuous on `ℝ^{m+1}`;
* `fatou_sup_log`: if a family `X_k(n)`, `n ∈ ℕ`, converges in finite-dimensional law to `Y(n)`,
  and eventually `0 < X_k(n)`, `|log X_k(n)| ≤ M_k` for all `n` with `‖M_k‖_p ≤ K`, then
  `∫ (sup_n |log Y(n)|)^p ≤ K^p`. Finite maxima and truncation levels are sent to infinity
  together (one application of Fatou's lemma).
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace KPZ.SHF.StationaryProof

/-- `max_{i ≤ m} logCut m p (v i)`. -/
public noncomputable def supCut (m : ℕ) (p : ℝ) (v : Fin (m + 1) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i => logCut m p (v i)

public theorem continuous_supCut (m : ℕ) {p : ℝ} (hp : 0 ≤ p) : Continuous (supCut m p) := by
  unfold supCut
  exact Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ =>
    (continuous_logCut _ hp).comp (continuous_apply i)

public theorem supCut_nonneg (m : ℕ) (p : ℝ) (v : Fin (m + 1) → ℝ) : 0 ≤ supCut m p v :=
  (logCut_nonneg (Nat.cast_nonneg m) (v 0)).trans
    (Finset.le_sup' (fun i => logCut m p (v i)) (Finset.mem_univ 0))

/-- The `L^p` norm bound as a bound on the integral of the `p`-th power. -/
public theorem lintegral_rpow_le_of_eLpNorm_le {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀}
    {Z : Ω₀ → ℝ} {p K : ℝ} (hp : 1 ≤ p)
    (hb : eLpNorm Z (ENNReal.ofReal p) μ ≤ ENNReal.ofReal K) :
    ∫⁻ ω, ‖Z ω‖ₑ ^ p ∂μ ≤ ENNReal.ofReal K ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hm : AEStronglyMeasurable Z μ :=
    aestronglyMeasurable_of_eLpNorm_ne_top (hb.trans_lt ENNReal.ofReal_lt_top).ne
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top hm,
    ENNReal.toReal_ofReal hp0.le] at hb
  calc ∫⁻ ω, ‖Z ω‖ₑ ^ p ∂μ = ((∫⁻ ω, ‖Z ω‖ₑ ^ p ∂μ) ^ (1 / p)) ^ p := by
        rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one]
    _ ≤ ENNReal.ofReal K ^ p := ENNReal.rpow_le_rpow hb hp0.le

section FatouSup

variable {Ωk : ℕ → Type*} [∀ k, MeasurableSpace (Ωk k)] {Pk : ∀ k, Measure (Ωk k)}
  [∀ k, IsProbabilityMeasure (Pk k)] {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'}
  [IsProbabilityMeasure Q] {X : ∀ k, ℕ → Ωk k → ℝ} {Y : ℕ → Ω' → ℝ}

/-- **Fatou's lemma for a supremum of logarithms under convergence in finite-dimensional law.** -/
public theorem fatou_sup_log (h : FddTendsto Pk X Q Y) {p K : ℝ} (hp : 1 ≤ p)
    (hb : ∀ᶠ k in atTop, ∃ Mk : Ωk k → ℝ,
      (∀ᵐ ω ∂Pk k, ∀ n, 0 < X k n ω ∧ |Real.log (X k n ω)| ≤ Mk ω) ∧
      eLpNorm Mk (ENNReal.ofReal p) (Pk k) ≤ ENNReal.ofReal K) :
    ∫⁻ ω, (⨆ n, ENNReal.ofReal |Real.log (Y n ω)|) ^ p ∂Q ≤ ENNReal.ofReal K ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  set L := ENNReal.ofReal K ^ p
  -- the truncated bound for each `m`
  have hcut : ∀ m : ℕ, ∫⁻ ω, ENNReal.ofReal (supCut m p fun i => Y i ω) ∂Q ≤ L := by
    intro m
    have hm := h (m + 1) fun i => (i : ℕ)
    refine (lintegral_le_liminf_of_tendstoInDistribution hm (continuous_supCut m hp0.le)
      (supCut_nonneg m p)).trans ?_
    refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
    filter_upwards [hb] with k ⟨Mk, hMk, hKk⟩
    refine (lintegral_mono_ae ?_).trans (lintegral_rpow_le_of_eLpNorm_le hp hKk)
    filter_upwards [hMk] with ω hω
    have hM0 : 0 ≤ Mk ω := (abs_nonneg _).trans (hω 0).2
    rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg hM0,
      ENNReal.ofReal_rpow_of_nonneg hM0 hp0.le]
    refine ENNReal.ofReal_le_ofReal (Finset.sup'_le _ _ fun i _ => ?_)
    exact (logCut_le (Nat.cast_nonneg m) hp0.le (hω i).1).trans
      (Real.rpow_le_rpow (abs_nonneg _) (hω i).2 hp0.le)
  have hmY : ∀ n, AEMeasurable (Y n) Q := fun n =>
    (measurable_pi_apply (0 : Fin 1)).comp_aemeasurable (h 1 fun _ => n).aemeasurable_limit
  have hmc : ∀ m : ℕ, AEMeasurable (fun ω => ENNReal.ofReal (supCut m p fun i => Y i ω)) Q :=
    fun m => ENNReal.measurable_ofReal.comp_aemeasurable
      ((continuous_supCut m hp0.le).measurable.comp_aemeasurable
        (AEMeasurable.of_eval fun i => hmY i))
  -- the supremum is below the lower limit of the truncations
  have hpt : ∀ ω, (⨆ n, ENNReal.ofReal |Real.log (Y n ω)|) ^ p ≤
      liminf (fun m : ℕ => ENNReal.ofReal (supCut m p fun i => Y i ω)) atTop := by
    intro ω
    set l := liminf (fun m : ℕ => ENNReal.ofReal (supCut m p fun i => Y i ω)) atTop
    have h1 : (⨆ n, ENNReal.ofReal |Real.log (Y n ω)|) ≤ l ^ p⁻¹ := by
      refine iSup_le fun n => ?_
      rw [ENNReal.le_rpow_inv_iff hp0, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
      refine le_liminf_of_le (by isBoundedDefault) ?_
      filter_upwards [eventually_ge_atTop n,
        eventually_ge_atTop (Nat.ceil |Real.log (Y n ω)|)] with m hmn hml
      refine ENNReal.ofReal_le_ofReal ((logCut_ge hp0.le ((Nat.le_ceil _).trans
        (Nat.cast_le.2 hml))).trans ?_)
      exact Finset.le_sup' (fun i : Fin (m + 1) => logCut m p (Y i ω))
        (Finset.mem_univ ⟨n, Nat.lt_succ_of_le hmn⟩)
    calc (⨆ n, ENNReal.ofReal |Real.log (Y n ω)|) ^ p ≤ (l ^ p⁻¹) ^ p :=
          ENNReal.rpow_le_rpow h1 hp0.le
      _ = l := by rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one]
  calc ∫⁻ ω, (⨆ n, ENNReal.ofReal |Real.log (Y n ω)|) ^ p ∂Q
      ≤ ∫⁻ ω, liminf (fun m : ℕ => ENNReal.ofReal (supCut m p fun i => Y i ω)) atTop ∂Q :=
        lintegral_mono hpt
    _ ≤ liminf (fun m : ℕ => ∫⁻ ω, ENNReal.ofReal (supCut m p fun i => Y i ω) ∂Q) atTop :=
        lintegral_liminf_le' (u := atTop) (f := fun (m : ℕ) ω =>
          ENNReal.ofReal (supCut m p fun i => Y i ω)) hmc
    _ ≤ L := liminf_le_of_frequently_le' (Frequently.of_forall hcut)

end FatouSup

end KPZ.SHF.StationaryProof
