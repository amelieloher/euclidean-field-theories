module

public import YMFlow.M1.Statements.Volume
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import YMFlow.Lib.Haar.Haar01
import YMFlow.Lib.Misc.Misc04

/-!
# Marginal: the conditional density `Q(u, V)` as a continuous function on `SU(N)^Y × Fields(ℤ⁴)`

`Q β Y u V = e^{-βΣ̃(u,V)} / ∫ e^{-βΣ̃(u',V)} du'`, where `Σ̃(u,V)` is the sum of `ρ(V'(p))` over the
plaquettes around `Y`, `V'` equal to `u` on `Y` and to `V` elsewhere. It is continuous, with values in
`[e^{-2|β|P_Y}, e^{2|β|P_Y}]`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology

namespace YMFlow.M1.Marginal

open YMFlow YMFlow.Marginal YMFlow.InfVol

variable {N : ℕ}

/-- The field equal to `u` on `Y` and to `V` elsewhere. -/
def extY (Y : Finset (Link ℤ)) (u : ↥Y → SU N) (V : Field ℤ (SU N)) : Field ℤ (SU N) :=
  fun e => if h : e ∈ Y then u ⟨e, h⟩ else V e

/-- `Σ̃(u, V)`. -/
def sigmaT (Y : Finset (Link ℤ)) (u : ↥Y → SU N) (V : Field ℤ (SU N)) : ℝ :=
  ∑ p ∈ plaqAround Y, rho (hol (extY Y u V) p)

/-- The weight `e^{-βΣ̃(u,V)}`. -/
def wgt (β : ℝ) (Y : Finset (Link ℤ)) (u : ↥Y → SU N) (V : Field ℤ (SU N)) : ℝ :=
  Real.exp (-β * sigmaT Y u V)

/-- The normalisation `∫ e^{-βΣ̃(u',V)} du'`. -/
def Zt (N : ℕ) (β : ℝ) (Y : Finset (Link ℤ)) (V : Field ℤ (SU N)) : ℝ :=
  ∫ u, wgt β Y u V ∂haarY N Y

/-- The conditional density `Q(u, V)`. -/
def Q (N : ℕ) (β : ℝ) (Y : Finset (Link ℤ)) (u : ↥Y → SU N) (V : Field ℤ (SU N)) : ℝ :=
  wgt β Y u V / Zt N β Y V

theorem continuous_ext (Y : Finset (Link ℤ)) :
    Continuous fun x : (↥Y → SU N) × Field ℤ (SU N) => extY Y x.1 x.2 := by
  refine continuous_pi fun e => ?_
  by_cases h : e ∈ Y
  · simp only [extY, dif_pos h]
    exact (continuous_apply _).comp continuous_fst
  · simp only [extY, dif_neg h]
    exact (continuous_apply _).comp continuous_snd

theorem continuous_hol {R : Type} [CommRing R] (p : Plaq R) :
    Continuous fun V : Field R (SU N) => hol V p := by
  unfold hol
  fun_prop

theorem continuous_sigmaT (Y : Finset (Link ℤ)) :
    Continuous fun x : (↥Y → SU N) × Field ℤ (SU N) => sigmaT Y x.1 x.2 := by
  unfold sigmaT
  refine continuous_finsetSum _ fun p _ => (continuous_rho N).comp ?_
  exact (continuous_hol p).comp (continuous_ext Y)

theorem continuous_wgt (β : ℝ) (Y : Finset (Link ℤ)) :
    Continuous fun x : (↥Y → SU N) × Field ℤ (SU N) => wgt β Y x.1 x.2 :=
  Real.continuous_exp.comp (continuous_const.mul (continuous_sigmaT Y))

theorem sigmaT_mem (Y : Finset (Link ℤ)) (u : ↥Y → SU N) (V : Field ℤ (SU N)) :
    0 ≤ sigmaT Y u V ∧ sigmaT Y u V ≤ 2 * (plaqAround Y).card := by
  refine ⟨Finset.sum_nonneg fun p _ => (Lib.Misc.rho_mem_Icc' _).1, ?_⟩
  calc sigmaT Y u V ≤ ∑ _p ∈ plaqAround Y, (2 : ℝ) :=
        Finset.sum_le_sum fun p _ => (Lib.Misc.rho_mem_Icc' _).2
    _ = 2 * (plaqAround Y).card := by simp [mul_comm]

theorem wgt_pos (β : ℝ) (Y : Finset (Link ℤ)) (u : ↥Y → SU N) (V : Field ℤ (SU N)) :
    0 < wgt β Y u V := Real.exp_pos _

theorem wgt_le (β : ℝ) (Y : Finset (Link ℤ)) (u u' : ↥Y → SU N) (V : Field ℤ (SU N)) :
    wgt β Y u V ≤ Real.exp (2 * |β| * (plaqAround Y).card) * wgt β Y u' V := by
  unfold wgt
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  obtain ⟨a0, a1⟩ := sigmaT_mem Y u V
  obtain ⟨b0, b1⟩ := sigmaT_mem Y u' V
  have h1 : β * (sigmaT Y u' V - sigmaT Y u V) ≤ |β| * (2 * (plaqAround Y).card) := by
    calc _ ≤ |β * (sigmaT Y u' V - sigmaT Y u V)| := le_abs_self _
      _ = |β| * |sigmaT Y u' V - sigmaT Y u V| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _)
  nlinarith

theorem continuous_wgt' (β : ℝ) (Y : Finset (Link ℤ)) :
    Continuous (fun x : (Field ℤ (SU N)) × (↥Y → SU N) => wgt β Y x.2 x.1) :=
  Continuous.comp (g := fun x : (↥Y → SU N) × Field ℤ (SU N) => wgt β Y x.1 x.2)
    (f := fun x : Field ℤ (SU N) × (↥Y → SU N) => (x.2, x.1)) (continuous_wgt β Y)
    (continuous_snd.prodMk continuous_fst)

theorem continuous_Zt (β : ℝ) (Y : Finset (Link ℤ)) : Continuous (Zt N β Y) := by
  have h2 : Continuous fun V : Field ℤ (SU N) =>
      ∫ u in Set.univ, wgt β Y u V ∂haarY N Y :=
    continuous_parametric_integral_of_continuous (X := Field ℤ (SU N)) (Y := ↥Y → SU N)
      (E := ℝ) (μ := haarY N Y) (f := fun V u => wgt β Y u V) (continuous_wgt' β Y)
      isCompact_univ
  rw [Measure.restrict_univ] at h2
  exact h2

theorem integrable_wgt (β : ℝ) (Y : Finset (Link ℤ)) (V : Field ℤ (SU N)) :
    Integrable (fun u => wgt β Y u V) (haarY N Y) :=
  ((continuous_wgt β Y).comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem wgt_le_Zt (β : ℝ) (Y : Finset (Link ℤ)) (u : ↥Y → SU N) (V : Field ℤ (SU N)) :
    wgt β Y u V ≤ Real.exp (2 * |β| * (plaqAround Y).card) * Zt N β Y V := by
  have h := integral_mono (integrable_const (wgt β Y u V)) ((integrable_wgt β Y V).const_mul
    (Real.exp (2 * |β| * (plaqAround Y).card))) (fun u' => wgt_le β Y u u' V)
  simpa [Zt, integral_const_mul] using h

theorem Zt_le_wgt (β : ℝ) (Y : Finset (Link ℤ)) (u : ↥Y → SU N) (V : Field ℤ (SU N)) :
    Zt N β Y V ≤ Real.exp (2 * |β| * (plaqAround Y).card) * wgt β Y u V := by
  have h := integral_mono (integrable_wgt β Y V) (integrable_const
    (Real.exp (2 * |β| * (plaqAround Y).card) * wgt β Y u V))
    (fun u' => wgt_le β Y u' u V)
  simpa [Zt] using h

theorem Zt_pos (β : ℝ) (Y : Finset (Link ℤ)) (V : Field ℤ (SU N)) : 0 < Zt N β Y V := by
  have h := wgt_le_Zt β Y (fun _ => 1) V
  have := wgt_pos β Y (fun _ => (1 : SU N)) V
  by_contra hZ
  push Not at hZ
  have : 0 < Real.exp (2 * |β| * (plaqAround Y).card) * Zt N β Y V := lt_of_lt_of_le this h
  nlinarith [Real.exp_pos (2 * |β| * (plaqAround Y).card)]

theorem Q_le (β : ℝ) (Y : Finset (Link ℤ)) (u : ↥Y → SU N) (V : Field ℤ (SU N)) :
    Q N β Y u V ≤ Real.exp (2 * |β| * (plaqAround Y).card) := by
  unfold Q
  rw [div_le_iff₀ (Zt_pos β Y V)]
  exact wgt_le_Zt β Y u V

theorem le_Q (β : ℝ) (Y : Finset (Link ℤ)) (u : ↥Y → SU N) (V : Field ℤ (SU N)) :
    Real.exp (-(2 * |β| * (plaqAround Y).card)) ≤ Q N β Y u V := by
  unfold Q
  rw [le_div_iff₀ (Zt_pos β Y V), Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
  exact Zt_le_wgt β Y u V

theorem continuous_Q (β : ℝ) (Y : Finset (Link ℤ)) :
    Continuous fun x : (↥Y → SU N) × Field ℤ (SU N) => Q N β Y x.1 x.2 :=
  (continuous_wgt β Y).div ((continuous_Zt β Y).comp continuous_snd)
    fun x => (Zt_pos β Y x.2).ne'

theorem continuous_Q_right (β : ℝ) (Y : Finset (Link ℤ)) (u : ↥Y → SU N) :
    Continuous fun V : Field ℤ (SU N) => Q N β Y u V :=
  Continuous.comp (g := fun x : (↥Y → SU N) × Field ℤ (SU N) => Q N β Y x.1 x.2)
    (f := fun V : Field ℤ (SU N) => (u, V)) (continuous_Q β Y)
    (continuous_const.prodMk continuous_id)

/-- The functions `Q(·, V)` are equicontinuous, uniformly in `V` (compactness of the fields). -/
theorem Q_equicont (β : ℝ) (Y : Finset (Link ℤ)) (u₀ : ↥Y → SU N) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ u in 𝓝 u₀, ∀ V : Field ℤ (SU N), |Q N β Y u V - Q N β Y u₀ V| < ε := by
  have hc : Continuous fun z : (↥Y → SU N) × Field ℤ (SU N) =>
      |Q N β Y z.1 z.2 - Q N β Y u₀ z.2| :=
    ((continuous_Q β Y).sub ((continuous_Q β Y).comp (continuous_const.prodMk continuous_snd))).abs
  have := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := u₀) (K := Set.univ)
    (P := fun u V => |Q N β Y u V - Q N β Y u₀ V| < ε) fun V _ => by
      have h2 : ∀ᶠ z : (↥Y → SU N) × Field ℤ (SU N) in 𝓝 (u₀, V),
          |Q N β Y z.1 z.2 - Q N β Y u₀ z.2| < ε :=
        hc.continuousAt.eventually (Iio_mem_nhds (by simpa using hε))
      exact h2
  filter_upwards [this] with u hu V using hu V (Set.mem_univ _)

end YMFlow.M1.Marginal
