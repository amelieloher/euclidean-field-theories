module

public import KPZ.Proofs.SHF.Transfer.Limits
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Logarithms of positive masses in the limit in law

Tools for the proof of Theorem C(e) (`paper-shf/sections/06-fluctuations.tex:150-178`): the masses
`M_k ≥ 0` of disks for the equation converge in law (`LawConv`) to the mass `M` of a limit point,
and the bounds on `log M_k` pass to `log M`:
* `ae_pos_of_lawConv`: `M > 0` a.s. if the `M_k` are uniformly not small ("By Lemma 6.2(i) the
  variables `D_T(d√T)` are bounded in every `L^p`. So the limit is positive", `06:152`);
* `le_measure_log_ge`, `measure_log_le_le`: lower bounds on upper tails, upper bounds on lower
  tails;
* `lintegral_log_le`: Fatou's lemma in law for `|log M - c|^p`.
-/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace KPZ.SHF.PartEProof

open Transfer

variable {Ωk : ℕ → Type*} [∀ k, MeasurableSpace (Ωk k)] {Pk : ∀ k, Measure (Ωk k)} {X : ∀ k, Ωk k → ℝ} {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ}

/-- **The limit mass is positive** if the masses are uniformly not small. -/
theorem ae_pos_of_lawConv (h : LawConv Pk X P Y) (hY : AEMeasurable Y P)
    (hY0 : ∀ᵐ ω ∂P, 0 ≤ Y ω)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ k in atTop, Pk k {ω | X k ω ≤ δ} ≤ ENNReal.ofReal ε) :
    ∀ᵐ ω ∂P, 0 < Y ω := by
  have hzero : P {ω | Y ω ∈ Icc (-1) 0} = 0 := by
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
    obtain ⟨δ, hδ, hk⟩ := hsmall ε (by exact_mod_cast hε)
    rw [zero_add, ← ENNReal.ofReal_coe_nnreal]
    refine h.measure_Icc_le hY hδ (hk.mono fun k hk => (measure_mono fun ω hω => ?_).trans hk)
    exact (show X k ω ≤ 0 + δ from hω.2).trans (by linarith)
  have hae : ∀ᵐ ω ∂P, ω ∉ {ω | Y ω ∈ Icc (-1) 0} := measure_eq_zero_iff_ae_notMem.1 hzero
  filter_upwards [hae, hY0] with ω h1 h2
  by_contra hc
  exact h1 ⟨by linarith, not_lt.1 hc⟩

/-- **Lower bounds on upper tails of `log` pass to the limit.** -/
theorem le_measure_log_ge [∀ k, IsProbabilityMeasure (Pk k)] (h : LawConv Pk X P Y) (hX : ∀ k, AEMeasurable (X k) (Pk k))
    (hY : AEMeasurable Y P) (hXpos : ∀ k, ∀ᵐ ω ∂Pk k, 0 < X k ω) (hYpos : ∀ᵐ ω ∂P, 0 < Y ω)
    {c lam : ℝ} (hlam : 0 < lam) {a : ℝ≥0∞}
    (ha : ∀ᶠ k in atTop, a ≤ Pk k {ω | c ≤ Real.log (X k ω)}) :
    a ≤ P {ω | c - lam ≤ Real.log (Y ω)} := by
  have hgap : 0 < Real.exp c - Real.exp (c - lam) := sub_pos.2 (Real.exp_lt_exp.2 (by linarith))
  have h1 := h.le_measure_Ici hX hY hgap (c := Real.exp c) (a := a) (ha.mono fun k hk => by
    refine hk.trans (measure_mono_ae ?_)
    filter_upwards [hXpos k] with ω hω h'
    have h' : c ≤ Real.log (X k ω) := h'
    show Real.exp c ≤ X k ω
    calc Real.exp c ≤ Real.exp (Real.log (X k ω)) := Real.exp_le_exp.2 h'
      _ = X k ω := Real.exp_log hω)
  refine h1.trans (measure_mono_ae ?_)
  filter_upwards [hYpos] with ω hω h'
  have h' : Real.exp c - (Real.exp c - Real.exp (c - lam)) ≤ Y ω := h'
  show c - lam ≤ Real.log (Y ω)
  rw [← Real.log_exp (c - lam)]
  exact Real.log_le_log (Real.exp_pos _) (by linarith)

/-- **Upper bounds on lower tails of `log` pass to the limit.** -/
theorem measure_log_le_le (h : LawConv Pk X P Y) (hY : AEMeasurable Y P)
    (hXpos : ∀ k, ∀ᵐ ω ∂Pk k, 0 < X k ω) (hYpos : ∀ᵐ ω ∂P, 0 < Y ω) {c lam : ℝ} (hlam : 0 < lam)
    {B : ℝ≥0∞} (hB : ∀ᶠ k in atTop, Pk k {ω | Real.log (X k ω) ≤ c + lam} ≤ B) :
    P {ω | Real.log (Y ω) ≤ c} ≤ B := by
  have hgap : 0 < Real.exp (c + lam) - Real.exp c := sub_pos.2 (Real.exp_lt_exp.2 (by linarith))
  have h1 := h.measure_Icc_le hY hgap (a := 0) (b := Real.exp c) (B := B) (hB.mono fun k hk => by
    refine (measure_mono_ae ?_).trans hk
    filter_upwards [hXpos k] with ω hω h'
    have h' : X k ω ∈ Icc (0 - (Real.exp (c + lam) - Real.exp c))
      (Real.exp c + (Real.exp (c + lam) - Real.exp c)) := h'
    show Real.log (X k ω) ≤ c + lam
    rw [← Real.log_exp (c + lam)]
    exact Real.log_le_log hω (by linarith [h'.2]))
  refine (measure_mono_ae ?_).trans h1
  filter_upwards [hYpos] with ω hω h'
  have h' : Real.log (Y ω) ≤ c := h'
  refine ⟨hω.le, ?_⟩
  calc Y ω = Real.exp (Real.log (Y ω)) := (Real.exp_log hω).symm
    _ ≤ Real.exp c := Real.exp_le_exp.2 h'

/-- The truncated function `|log(max m δ) - c|^p`. -/
noncomputable def truncLog (c p δ m : ℝ) : ℝ := |Real.log (max m δ) - c| ^ p

theorem continuous_truncLog (c : ℝ) {p δ : ℝ} (hp : 0 < p) (hδ : 0 < δ) :
    Continuous (truncLog c p δ) := by
  unfold truncLog
  have hl : Continuous fun m : ℝ => Real.log (max m δ) :=
    Real.continuousOn_log.comp_continuous (continuous_id.max continuous_const)
      fun m => ne_of_gt (lt_of_lt_of_le hδ (le_max_right _ _))
  exact ((hl.sub continuous_const).abs).rpow_const fun _ => Or.inr hp.le

theorem truncLog_le {c p δ m : ℝ} (hp : 0 < p) (hδ : 0 < δ) (hδc : δ ≤ Real.exp c) (hm : 0 < m) :
    truncLog c p δ m ≤ |Real.log m - c| ^ p := by
  unfold truncLog
  rcases le_total δ m with h | h
  · rw [max_eq_left h]
  · rw [max_eq_right h]
    refine Real.rpow_le_rpow (abs_nonneg _) ?_ hp.le
    have h1 : Real.log m ≤ Real.log δ := Real.log_le_log hm h
    have h2 : Real.log δ ≤ c := by rw [← Real.log_exp c]; exact Real.log_le_log hδ hδc
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith

/-- **Fatou's lemma in law for `|log M - c|^p`.** -/
theorem lintegral_log_le (h : LawConv Pk X P Y) (hY : AEMeasurable Y P)
    (hXpos : ∀ k, ∀ᵐ ω ∂Pk k, 0 < X k ω) (hYpos : ∀ᵐ ω ∂P, 0 < Y ω) {c p : ℝ} (hp : 0 < p)
    {B : ℝ≥0∞}
    (hB : ∀ᶠ k in atTop, ∫⁻ ω, ENNReal.ofReal (|Real.log (X k ω) - c| ^ p) ∂Pk k ≤ B) :
    ∫⁻ ω, ENNReal.ofReal (|Real.log (Y ω) - c| ^ p) ∂P ≤ B := by
  set δ : ℕ → ℝ := fun n => Real.exp c / (n + 1) with hδdef
  have hδ : ∀ n, 0 < δ n := fun n => by positivity
  have hδc : ∀ n, δ n ≤ Real.exp c := fun n =>
    div_le_self (Real.exp_pos _).le (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  -- each truncation
  have hn : ∀ n, ∫⁻ ω, ENNReal.ofReal (truncLog c p (δ n) (Y ω)) ∂P ≤ B := fun n =>
    h.lintegral_le hY (continuous_truncLog c hp (hδ n))
      (fun _ => Real.rpow_nonneg (abs_nonneg _) _) (hB.mono fun k hk => by
        refine le_trans (lintegral_mono_ae ?_) hk
        filter_upwards [hXpos k] with ω hω
        exact ENNReal.ofReal_le_ofReal (truncLog_le hp (hδ n) (hδc n) hω))
  -- the limit
  have hlim : ∀ᵐ ω ∂P, ENNReal.ofReal (|Real.log (Y ω) - c| ^ p) =
      liminf (fun n => ENNReal.ofReal (truncLog c p (δ n) (Y ω))) atTop := by
    filter_upwards [hYpos] with ω hω
    obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp c / Y ω)
    have hev : ∀ᶠ n in atTop, ENNReal.ofReal (truncLog c p (δ n) (Y ω)) =
        ENNReal.ofReal (|Real.log (Y ω) - c| ^ p) := by
      filter_upwards [eventually_ge_atTop N] with n hn
      have hle : δ n ≤ Y ω := by
        rw [hδdef, div_le_iff₀ (by positivity)]
        rw [div_lt_iff₀ hω] at hN
        have : (N : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith
      simp only [truncLog, max_eq_left hle]
    exact ((tendsto_const_nhds.congr' (hev.mono fun n hn => hn.symm)).liminf_eq).symm
  rw [lintegral_congr_ae hlim]
  refine (lintegral_liminf_le' fun n => ?_).trans
    (liminf_le_of_frequently_le' (Frequently.of_forall hn))
  exact (ENNReal.measurable_ofReal.comp
    (continuous_truncLog c hp (hδ n)).measurable).comp_aemeasurable hY

end KPZ.SHF.PartEProof
