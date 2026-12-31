module

public import SigmaModel.Proofs.Loc.Bonds.Closed.LocBondTail
public import SigmaModel.Proofs.Loc.Rough.Cap
public import SigmaModel.Proofs.Loc.Rough.Energy
public import SigmaModel.Proofs.Tools.Chain.Scales
import SigmaModel.Proofs.Exp.Invariant.MeasurableSmooth
import SigmaModel.Proofs.Reflection.Periods.Gibbs

/-! The short-chord restriction of LocPinUpper (L3157), including bounded bare rectangles. -/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace SigmaModel.LocPinUpperAux

theorem short_measurable {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ}
    (T : Periods G) (r : ℝ) :
    MeasurableSet {q : Config G n | ∀ e : EdgeOf G, ‖T.diff q e‖ ≤ r} := by
  classical
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun e =>
    measurableSet_le (by unfold Periods.diff; fun_prop) measurable_const

theorem short_tail_union {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ}
    (T : Periods G) (μ : Measure (Config G n)) (r p : ℝ)
    (h : ∀ e : EdgeOf G, μ {q | r < ‖T.diff q e‖} ≤ ENNReal.ofReal p) :
    μ {q | ¬ ∀ e : EdgeOf G, ‖T.diff q e‖ ≤ r} ≤
      ENNReal.ofReal (2 * Fintype.card G * p) := by
  classical
  have hset : {q : Config G n | ¬ ∀ e : EdgeOf G, ‖T.diff q e‖ ≤ r} =
      ⋃ e : EdgeOf G, {q | r < ‖T.diff q e‖} := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, not_forall, not_le]
  rw [hset]
  refine (measure_iUnion_le _).trans ?_
  rw [tsum_fintype]
  calc
    _ ≤ ∑ _ : EdgeOf G, ENNReal.ofReal p := Finset.sum_le_sum fun e _ => h e
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1
      rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
      ring

theorem bare_bad_bound {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ} (hn : 0 < n)
    (T : Periods G) (v : Sph n) {b D : ℝ} (hb : 1 ≤ b) (hlog : 1 ≤ Real.log b)
    (hm : Real.exp (-D * Fintype.card G * Real.log b) ≤
      (productUnif G n).real (LocRough.productCap v b)) :
    let Z := periodPartition T.proj n b
    let μ := (productUnif G n).withDensity
      (fun q => ENNReal.ofReal (Real.exp (-periodEnergy T.proj b q) / Z))
    μ {q | ¬ ∀ e : EdgeOf G, ‖T.diff q e‖ ≤ (√b)⁻¹ * Real.log b ^ 8} ≤
      ENNReal.ofReal (Real.exp ((D * Real.log b + 1) * Fintype.card G - Real.log b ^ 16 / 2)) := by
  classical
  intro Z μ
  let ρ := productUnif G n
  let : IsProbabilityMeasure (sphUnif n) := isProbabilityMeasure_sphUnif hn
  let : IsProbabilityMeasure ρ := by unfold ρ productUnif; infer_instance
  let f := fun q : Config G n => Real.exp (-periodEnergy T.proj b q)
  have hf : Continuous f := by unfold f periodEnergy; fun_prop
  have hfi : Integrable f ρ :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hZ : Real.exp (-(D * Real.log b + 1) * Fintype.card G) ≤ Z := by
    have hcap := LocRough.measurableSet_productCap (G := G) v b
    have hineq (q : Config G n) (hq : q ∈ LocRough.productCap v b) :
        Real.exp (-(Fintype.card G : ℝ)) ≤ f q :=
      Real.exp_le_exp.mpr (neg_le_neg (LocRough.bare_energy_on_cap T q hb
        (fun e => LocRough.productCap_chord hq (T.tip e) e.1)))
    calc
      _ = Real.exp (-(Fintype.card G : ℝ)) * Real.exp (-D * Fintype.card G * Real.log b) := by
        rw [← Real.exp_add]
        congr 1
        ring
      _ ≤ Real.exp (-(Fintype.card G : ℝ)) * ρ.real (LocRough.productCap v b) :=
        mul_le_mul_of_nonneg_left hm (Real.exp_nonneg _)
      _ = ∫ _ in LocRough.productCap v b, Real.exp (-(Fintype.card G : ℝ)) ∂ρ := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ q in LocRough.productCap v b, f q ∂ρ :=
        setIntegral_mono_on (integrable_const _) hfi.integrableOn hcap hineq
      _ ≤ Z := setIntegral_le_integral hfi (ae_of_all _ fun _ => Real.exp_nonneg _)
  have hZpos : 0 < Z := (Real.exp_pos _).trans_le hZ
  let E := {q : Config G n | ¬ ∀ e : EdgeOf G, ‖T.diff q e‖ ≤
    (√b)⁻¹ * Real.log b ^ 8}
  have hE : MeasurableSet E := (short_measurable T _).compl
  have hpoint (q : Config G n) (hq : q ∈ E) :
      f q ≤ Real.exp (-Real.log b ^ 16 / 2) := by
    obtain ⟨e, he⟩ := not_forall.mp hq
    have he' : (√b)⁻¹ * Real.log b ^ 8 < ‖T.diff q e‖ := lt_of_not_ge he
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (√b)⁻¹ * Real.log b ^ 8) he'.le 2
    rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity), ← pow_mul] at hsq
    have hsq' : Real.log b ^ 16 / 2 ≤ b / 2 * ‖T.diff q e‖ ^ 2 := by
      have h := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ b / 2)
      convert h using 1
      field_simp
    have henergy := Finset.single_le_sum (f := fun e : EdgeOf G =>
      b / 2 * ‖T.diff q e‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ e)
    unfold f
    rw [LocRough.bare_energy_eq]
    exact Real.exp_le_exp.mpr (by linarith)
  have hconst (q : Config G n) (hq : q ∈ E) :
      f q / Z ≤ Real.exp ((D * Real.log b + 1) * Fintype.card G - Real.log b ^ 16 / 2) := by
    refine (div_le_div_of_nonneg_right (hpoint q hq) hZpos.le).trans ?_
    refine (div_le_div_of_nonneg_left (Real.exp_nonneg _) (Real.exp_pos _) hZ).trans_eq ?_
    rw [← Real.exp_sub]
    congr 1
    ring
  unfold μ
  rw [withDensity_apply _ hE, ← lintegral_indicator hE]
  refine (lintegral_mono (g := fun _ => ENNReal.ofReal (Real.exp
    ((D * Real.log b + 1) * Fintype.card G - Real.log b ^ 16 / 2))) fun q => ?_).trans_eq ?_
  · by_cases hq : q ∈ E
    · rw [indicator_of_mem hq]
      exact ENNReal.ofReal_le_ofReal (hconst q hq)
    · rw [indicator_of_notMem hq]
      exact bot_le
  · rw [lintegral_const, measure_univ, mul_one]

theorem eventually_bare_tail (D : ℝ) (hD : 0 ≤ D) (bareMax : ℕ) :
    ∀ᶠ b : ℝ in atTop, ∀ a : ℕ, a ≤ bareMax ^ 2 →
      Real.exp ((D * Real.log b + 1) * a - Real.log b ^ 16 / 2) ≤ b⁻¹ := by
  let B := (D + 1) * (bareMax : ℝ) ^ 2 + 1
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (max 1 (2 * B)),
    eventually_ge_atTop (1 : ℝ)] with b hlog hb
  intro a ha
  have hs : 1 ≤ Real.log b := (le_max_left _ _).trans hlog
  have hB : 2 * B ≤ Real.log b := (le_max_right _ _).trans hlog
  have ha' : (a : ℝ) ≤ (bareMax : ℝ) ^ 2 := by exact_mod_cast ha
  rw [show b⁻¹ = Real.exp (-Real.log b) by rw [Real.exp_neg,
    Real.exp_log (zero_lt_one.trans_le hb)], Real.exp_le_exp]
  have hp : Real.log b ^ 2 ≤ Real.log b ^ 16 := pow_le_pow_right₀ hs (by decide)
  have h := mul_le_mul_of_nonneg_right hB (show 0 ≤ Real.log b by linarith)
  have hh : (D * Real.log b + 1) * a ≤ (D + 1) * (bareMax : ℝ) ^ 2 * Real.log b := by
    calc
      _ ≤ ((D + 1) * Real.log b) * (bareMax : ℝ) ^ 2 := by
        apply mul_le_mul (by linarith) ha' (by positivity) (by positivity)
      _ = _ := by ring
  dsimp [B] at h
  linarith

end SigmaModel.LocPinUpperAux
