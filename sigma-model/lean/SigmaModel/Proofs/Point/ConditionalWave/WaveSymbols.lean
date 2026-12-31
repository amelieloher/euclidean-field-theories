module

public import SigmaModel.Proofs.Point.ConditionalWave.Exactness
public import SigmaModel.Proofs.Bg.Oper.WaveCalculus.Calculus
public import SigmaModel.Proofs.Bg.Complex.Wave.Bound
public import SigmaModel.Proofs.Bg.Oper.Uniqueness.Average
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Scalar and potential symbols for the wave at L7402–L7423

The weak wave calculation adapts Bg/Oper/WaveCalculus/HeatWave.lean.
-/

public section

open MeasureTheory Filter
open scoped NNReal Topology InnerProductSpace

namespace SigmaModel.ConditionalWave

open Bg Spectrum

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]

local notation "V" => WithLp 2 (E × F)
local notation "pair" => WithLp.toLp 2

variable {G : Submodule ℂ (WithLp 2 (E × F))}
  {W : ℝ → WithLp 2 (E × F) →L[ℂ] WithLp 2 (E × F)}
  {P : (ℝ≥0 → ℂ) → E →L[ℂ] E}

private theorem symbol_inner_group (hW : FormCalc.IsWaveGroup G W) (s : ℝ) (u v : V) :
    ⟪W (-s) u, v⟫_ℂ = ⟪u, W s v⟫_ℂ := by
  let L : V →ₗᵢ[ℂ] V := ⟨(W s).toLinearMap, fun x => by
    change ‖W s x‖ = ‖x‖
    simpa only [map_zero, dist_zero_right] using (hW.isometry s).dist_eq x 0⟩
  have hinv : W s (W (-s) u) = u := by
    change (W s * W (-s)) u = u
    rw [← hW.add, add_neg_cancel, hW.zero]
    rfl
  have h := L.inner_map_map (W (-s) u) v
  change ⟪W s (W (-s) u), W s v⟫_ℂ = ⟪W (-s) u, v⟫_ℂ at h
  rwa [hinv, eq_comm] at h

private theorem symbol_weak_deriv (hW : FormCalc.IsWaveGroup G W)
    {f z : E} {a d : F} (hd : pair (f, d) ∈ G) (ha : GraphAdjoint G a z) (u : V) (s : ℝ) :
    HasDerivAt (fun t => ⟪pair (f, a), W t u⟫_ℂ) (Complex.I * ⟪pair (z, d), W s u⟫_ℂ) s := by
  have hneg : HasDerivAt (fun t : ℝ => -t) (-1) s := (hasDerivAt_id' s).fun_neg
  have h := ((hW.deriv f z a d hd ha (-s)).scomp s hneg).inner ℂ (hasDerivAt_const s u)
  have he : (fun t => ⟪W (-t) (pair (f, a)), u⟫_ℂ) =
      fun t => ⟪pair (f, a), W t u⟫_ℂ :=
    funext fun t => symbol_inner_group hW t _ _
  change HasDerivAt (fun t => ⟪W (-t) (pair (f, a)), u⟫_ℂ)
    (⟪W (-s) (pair (f, a)), (0 : V)⟫_ℂ +
      ⟪(-1 : ℝ) • (Complex.I • W (-s) (pair (z, d))), u⟫_ℂ) s at h
  rw [he] at h
  simpa only [inner_zero_right, zero_add, neg_smul, one_smul, inner_neg_left, inner_smul_left,
    Complex.conj_I, neg_mul, neg_neg, symbol_inner_group hW, map_zero, zero_add] using h

private theorem symbol_scalar_wave (hW : FormCalc.IsWaveGroup G W) (x : E) :
    IsWave G x 0 0 (fun s => (W s (pair (x, (0 : F)))).fst) := by
  let u : V := pair (x, 0)
  refine ⟨(WithLp.fstL 2 ℂ E F).continuous.comp (hW.continuous u), ?_⟩
  intro f h d hd hh
  refine ⟨fun s => Complex.I * ⟪pair ((0 : E), d), W s u⟫_ℂ, ?_, ?_, ?_, ?_⟩
  · intro s
    have htest := symbol_weak_deriv hW hd
      (show GraphAdjoint G 0 0 from by simp [GraphAdjoint]) u s
    simpa only [WithLp.prod_inner_apply, WithLp.fst, WithLp.snd, u, WithLp.ofLp_toLp,
      inner_zero_left, add_zero, zero_add] using htest
  · intro s
    have htest := (symbol_weak_deriv hW G.zero_mem hh u s).const_mul Complex.I
    simpa only [WithLp.prod_inner_apply, WithLp.fst, WithLp.snd, u, WithLp.ofLp_toLp,
      inner_zero_left, add_zero, zero_add, ← mul_assoc, Complex.I_mul_I, neg_one_mul,
      Pi.zero_apply, inner_zero_right, zero_sub] using htest
  · simp [hW.zero]
  · simp [hW.zero, u, WithLp.prod_inner_apply]

/-- The scalar component of the first-order orbit is the cosine of the form frequency. -/
theorem scalar_cosine [CompleteSpace E] [CompleteSpace F]
    (hP : IsFormCalculus G P) (hW : FormCalc.IsWaveGroup G W) (x : E) :
    (fun s => (W s (pair (x, (0 : F)))).fst) =
      fun s => P (fun r => (Real.cos (s * Real.sqrt r) : ℂ)) x := by
  have hc : IsWave G x 0 0 (fun s => P (fun r => (Real.cos (s * Real.sqrt r) : ℂ)) x) := by
    simpa only [map_zero, add_zero] using (WaveCalculus.proof E F G P hP).2 x 0
  exact (WaveBound.proof G hP.graph.closed hP.graph.dense_domain x 0 0
    (show Continuous (0 : ℝ → E) from continuous_const)).2 _ _ (symbol_scalar_wave hW x) hc

/-- The sine symbol is the time integral of the cosine symbol, including zero frequency. -/
theorem integral_cosine_symbol (r : ℝ≥0) (t : ℝ) :
    (∫ s in 0..t, (Real.cos (s * Real.sqrt r) : ℂ)) = (waveSine r t : ℂ) := by
  by_cases h : (r : ℝ) = 0
  · simp [h, waveSine]
  · have hz : Real.sqrt (r : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne r.2 (Ne.symm h))
    have hd (s : ℝ) : HasDerivAt (fun u : ℝ => Real.sin (u * Real.sqrt r) / Real.sqrt r)
        (Real.cos (s * Real.sqrt r)) s := by
      refine (((hasDerivAt_id s).mul_const (Real.sqrt r)).sin.div_const _).congr_deriv ?_
      simp only [id]
      field_simp
    have hC (s : ℝ) : HasDerivAt
        (fun u : ℝ => ((Real.sin (u * Real.sqrt r) / Real.sqrt r : ℝ) : ℂ))
        (Real.cos (s * Real.sqrt r) : ℂ) s := by
      exact (hd s).ofReal_comp
    have hcont : Continuous fun s : ℝ => (Real.cos (s * Real.sqrt r) : ℂ) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hC s)
      (hcont.intervalIntegrable 0 t)]
    simp [waveSine, h]

/-- The sine multiplier is continuous on the nonnegative spectrum. -/
theorem continuous_waveSine (t : ℝ) : Continuous fun r : ℝ≥0 => waveSine r t := by
  have he (r : ℝ≥0) : waveSine r t = t * Real.sinc (t * Real.sqrt r) := by
    by_cases hr : (r : ℝ) = 0
    · simp [waveSine, hr]
    by_cases ht : t = 0
    · simp [waveSine, ht]
    have hs : Real.sqrt (r : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne r.2 (Ne.symm hr))
    rw [waveSine, ite_eq_right hr, Real.sinc_of_ne_zero (mul_ne_zero ht hs)]
    field_simp
  simp_rw [he]
  fun_prop

private theorem average_cosine [CompleteSpace E] (hP : IsCalculus P)
    (x : E) (a b : ℝ) (hab : a ≤ b) :
    (∫ s in a..b, P (fun r => (Real.cos (s * Real.sqrt r) : ℂ)) x) =
      P (fun r => ∫ s in a..b, (Real.cos (s * Real.sqrt r) : ℂ)) x := by
  let ρ := volume.restrict (Set.Ioc a b)
  have hfin : IsFiniteMeasure ρ := by
    constructor
    simp [ρ, Real.volume_Ioc]
  have hm : Measurable (fun z : ℝ × ℝ≥0 => (Real.cos (z.1 * Real.sqrt z.2) : ℂ)) := by
    fun_prop
  have hB : Integrable (fun _ : ℝ => (1 : ℝ)) ρ := integrable_const _
  have he := SpectrumAverage.proof E P hP ℝ ρ
    (fun s r => (Real.cos (s * Real.sqrt r) : ℂ)) (fun _ => 1) hm hB
    (fun s r => by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact Real.abs_cos_le_one _)
  rw [intervalIntegral.integral_of_le hab]
  simp only [intervalIntegral.integral_of_le hab]
  exact (he.2 x).2.symm

/-- The integrated scalar orbit is the sine multiplier divided by frequency. -/
theorem potential_symbol [CompleteSpace E] [CompleteSpace F]
    (hP : IsFormCalculus G P) (hW : FormCalc.IsWaveGroup G W) (x : E) (t : ℝ) :
    (∫ s in 0..t, (W s (pair (x, (0 : F)))).fst) =
      P (fun r => (waveSine r t : ℂ)) x := by
  rw [scalar_cosine hP hW x]
  by_cases ht : 0 ≤ t
  · rw [average_cosine hP.calculus x 0 t ht]
    simp_rw [integral_cosine_symbol]
  · have ht' : t ≤ 0 := le_of_not_ge ht
    rw [intervalIntegral.integral_symm, average_cosine hP.calculus x t 0 ht']
    have hsym (r : ℝ≥0) : (∫ s in t..0, (Real.cos (s * Real.sqrt r) : ℂ)) =
        (-1 : ℂ) * (waveSine r t : ℂ) := by
      rw [intervalIntegral.integral_symm, integral_cosine_symbol]
      simp
    simp_rw [hsym]
    rw [hP.calculus.smul _ _ ((WaveCalculus.proof E F G P hP).1 t).2.1]
    simp

/-- The sine multiplier supplies the potential of the exact form component. -/
theorem sine_exact [CompleteSpace E] [CompleteSpace F]
    (hP : IsFormCalculus G P) (hW : FormCalc.IsWaveGroup G W) (x : E) (t : ℝ) :
    pair (Complex.I • P (fun r => (waveSine r t : ℂ)) x,
      (W t (pair (x, (0 : F)))).snd) ∈ G := by
  have h := exact_form hP.graph.closed hW x t
  rw [potential_symbol hP hW x t] at h
  exact h

end SigmaModel.ConditionalWave
