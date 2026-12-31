module

public import KPZ.Statements.Foundations.Killing
public import KPZ.Statements.Sec05.Stopped
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean

/-!
# Stopping at a fixed energy

Lemma 5.8. The two bounds follow from the three fixed-time
identities of `KillingBound`, using the square of a product-measure integral for the second bound.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace KPZ

private theorem stopped_test_integrable {n : ℕ} (μ : Measure Plane) [IsProbabilityMeasure μ]
    {f : (Fin n → Plane) → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ X, |f X| ≤ C) :
    Integrable f (Measure.pi fun _ : Fin n => μ) :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ fun X => by
    simpa only [Real.norm_eq_abs] using hC X)

private theorem stopped_tensor_integral {k : ℕ} (μ : Measure Plane) [IsProbabilityMeasure μ]
    {φ : (Fin k → Plane) → ℝ} (hφ : Measurable φ) {C : ℝ} (hC : ∀ X, |φ X| ≤ C) :
    (∫ X, tensorSquare φ X ∂Measure.pi (fun _ : Fin (k + k) => μ)) =
      (∫ X, φ X ∂Measure.pi (fun _ : Fin k => μ)) ^ 2 := by
  let e := (MeasurableEquiv.piCongrLeft (fun _ : Fin (k + k) => Plane)
    (finSumFinEquiv (m := k) (n := k))).symm.trans
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin k ⊕ Fin k => Plane))
  have he : MeasurePreserving e (Measure.pi (fun _ : Fin (k + k) => μ))
      ((Measure.pi (fun _ : Fin k => μ)).prod (Measure.pi (fun _ : Fin k => μ))) :=
    (measurePreserving_sumPiEquivProdPi (fun _ : Fin k ⊕ Fin k => μ)).comp
      ((measurePreserving_piCongrLeft (fun _ : Fin (k + k) => μ) finSumFinEquiv).symm _)
  have hφi := stopped_test_integrable μ hφ hC
  have hp : Integrable (fun p : (Fin k → Plane) × (Fin k → Plane) => φ p.1 * φ p.2)
      ((Measure.pi (fun _ : Fin k => μ)).prod (Measure.pi (fun _ : Fin k => μ))) :=
    hφi.mul_prod hφi
  calc
    _ = ∫ p : (Fin k → Plane) × (Fin k → Plane), φ p.1 * φ p.2
        ∂((Measure.pi (fun _ : Fin k => μ)).prod (Measure.pi (fun _ : Fin k => μ))) :=
      he.integral_comp' (fun p => φ p.1 * φ p.2)
    _ = _ := by
      rw [integral_prod _ hp]
      simp_rw [integral_const_mul, integral_mul_const, pow_two]

private theorem stopped_tensor_test {l : ℝ≥0∞} {k : ℕ} {φ : (Fin k → Plane) → ℝ}
    (hφ : Measurable φ) (hφp : IsPeriodicTest l φ) (hφb : ∃ C, ∀ X, |φ X| ≤ C) :
    Measurable (tensorSquare φ) ∧ (∃ C, ∀ X, |tensorSquare φ X| ≤ C) ∧
      IsPeriodicTest l (tensorSquare φ) := by
  obtain ⟨C, hC⟩ := hφb
  refine ⟨?_, ⟨C * C, ?_⟩, ?_⟩
  · exact (hφ.comp (measurable_pi_iff.mpr fun i => measurable_pi_apply (Fin.castAdd k i))).mul
      (hφ.comp (measurable_pi_iff.mpr fun i => measurable_pi_apply (Fin.natAdd k i)))
  · intro X
    rw [tensorSquare, abs_mul]
    have hC0 := (abs_nonneg (φ (fun i => X (Fin.castAdd k i)))).trans
      (hC (fun i => X (Fin.castAdd k i)))
    exact mul_le_mul (hC _) (hC _) (abs_nonneg _) hC0
  · intro β hβ X
    unfold tensorSquare
    rw [show (fun i => (X + β) (Fin.castAdd k i)) =
          (fun i => X (Fin.castAdd k i)) + (fun i => β (Fin.castAdd k i)) from rfl,
        show (fun i => (X + β) (Fin.natAdd k i)) =
          (fun i => X (Fin.natAdd k i)) + (fun i => β (Fin.natAdd k i)) from rfl,
        hφp _ (fun i => hβ (Fin.castAdd k i)), hφp _ (fun i => hβ (Fin.natAdd k i))]

private theorem stopped_half_le_exp {x : ℝ} (hx : -(1 / 2 : ℝ) ≤ x) :
    (1 / 2 : ℝ) ≤ Real.exp x := by
  have he : Real.exp (1 / 2) < 2 := by
    rw [Real.exp_half 1, Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)]
    exact Real.exp_one_lt_three.trans (by norm_num)
  refine le_trans ?_ (Real.exp_le_exp.mpr hx)
  rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
  exact he.le.trans_eq (by norm_num)

private theorem stopped_energy_weight {n : ℕ} (hn : 1 ≤ n) {I : ℝ}
    (hI : I < 1 / ((n : ℝ) * (n + 1))) :
    (n : ℝ) * (n + 1) / 2 * I ≤ 1 / 2 := by
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n from hn)
  have hp : 0 < (n : ℝ) * (n + 1) := by positivity
  have hi := (lt_div_iff₀ hp).mp hI
  linarith only [hi]

private theorem stopped_lintegral_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {E : Set Ω} {f g : Ω → ℝ} (hg : Integrable g P) (hg0 : ∀ ω, 0 ≤ g ω)
    (hfg : ∀ᵐ ω ∂P, ω ∈ E → f ω ≤ g ω) :
    ∫⁻ ω in E, ENNReal.ofReal (f ω) ∂P ≤ ENNReal.ofReal (∫ ω, g ω ∂P) := by
  calc
    _ ≤ ∫⁻ ω in E, ENNReal.ofReal (g ω) ∂P :=
      setLIntegral_mono_ae hg.aemeasurable.ennreal_ofReal.restrict
        (hfg.mono fun _ hω hE => ENNReal.ofReal_le_ofReal (hω hE))
    _ ≤ ∫⁻ ω, ENNReal.ofReal (g ω) ∂P := setLIntegral_le_lintegral _ _
    _ = _ := (ofReal_integral_eq_lintegral_ofReal hg (ae_of_all _ hg0)).symm

private theorem stopped_sqrt_product {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {A B : Ω → ℝ} (hA : Integrable A P) (hB : Integrable B P)
    (hA0 : ∀ ω, 0 ≤ A ω) (hB0 : ∀ ω, 0 ≤ B ω) :
    Integrable (fun ω => Real.sqrt (A ω) * Real.sqrt (B ω)) P ∧
      (∫ ω, Real.sqrt (A ω) * Real.sqrt (B ω) ∂P) ≤
        Real.sqrt (∫ ω, A ω ∂P) * Real.sqrt (∫ ω, B ω ∂P) := by
  have hAsq : (fun ω => Real.sqrt (A ω) ^ 2) = A :=
    funext fun ω => Real.sq_sqrt (hA0 ω)
  have hBsq : (fun ω => Real.sqrt (B ω) ^ 2) = B :=
    funext fun ω => Real.sq_sqrt (hB0 ω)
  have hAlp : MemLp (fun ω => Real.sqrt (A ω)) 2 P :=
    (memLp_two_iff_integrable_sq
      (Real.continuous_sqrt.measurable.comp_aemeasurable hA.aemeasurable).aestronglyMeasurable).mpr
      (hAsq.symm ▸ hA)
  have hBlp : MemLp (fun ω => Real.sqrt (B ω)) 2 P :=
    (memLp_two_iff_integrable_sq
      (Real.continuous_sqrt.measurable.comp_aemeasurable hB.aemeasurable).aestronglyMeasurable).mpr
      (hBsq.symm ▸ hB)
  refine ⟨hAlp.integrable_mul hBlp, ?_⟩
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all P fun ω => Real.sqrt_nonneg (A ω))
    (ae_of_all P fun ω => Real.sqrt_nonneg (B ω))
    (by simpa only [ENNReal.ofReal_ofNat] using hAlp)
    (by simpa only [ENNReal.ofReal_ofNat] using hBlp)
  simpa only [Real.rpow_two, hAsq, hBsq, ← Real.sqrt_eq_rpow] using hCS

private theorem stopped_sqrt_weight {a y c : ℝ} (hc : c ≤ 1 / 2) :
    |a| ≤ 2 * (Real.sqrt (Real.exp y * a ^ 2) * Real.sqrt (Real.exp (-y - c))) := by
  have he : (1 / 2 : ℝ) ≤ Real.exp (-c / 2) :=
    stopped_half_le_exp (by linarith only [hc])
  have heq : Real.sqrt (Real.exp y * a ^ 2) * Real.sqrt (Real.exp (-y - c)) =
      Real.exp (-c / 2) * |a| := by
    rw [Real.sqrt_mul (Real.exp_pos y).le, Real.sqrt_sq_eq_abs,
      ← Real.exp_half, ← Real.exp_half]
    rw [mul_right_comm, ← Real.exp_add, show y / 2 + (-y - c) / 2 = -c / 2 by ring]
  rw [heq]
  calc
    |a| = 2 * ((1 / 2) * |a|) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he (abs_nonneg _)) (by norm_num)

public theorem stoppedEnergy_of (h : Foundations.KillingBound.Stmt) : StoppedEnergy.Stmt := by
  intro η d v l hd hv hdl hlt Ω _ P _ ξ hξ H hH s T hs hT
  let I := fun ω => ∫ t in (0 : ℝ)..T,
    let m := maximiser (s + T - t) (flow η d v ξ 0 t H ω) 0
    pairing η d v l m m
  let Y := fun ω => valueAlong η d v ξ (s + T) T H 0 ω
  let μ := fun ω => maximiser s (flow η d v ξ 0 T H ω) 0
  let E := fun n : ℕ => {ω | I ω < 1 / ((n : ℝ) * (n + 1))}
  have htime : s + T - T = s := by ring
  obtain ⟨hweighted, hexp⟩ := h η d v l hd hv hdl hlt Ω P ξ hξ H hH s T hs hT.le
  simp only [htime] at hweighted
  have hprob : ∀ᵐ ω ∂P, IsProbabilityMeasure (μ ω) := by
    have hl : 0 < l := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
    have hflow := (Foundations.flowBasic η d v l hd hv hdl hlt Ω P ξ hξ 0 T hT.le).2.2.1
    filter_upwards [hflow] with ω hω
    let H' := flow η d v ξ 0 T H ω
    obtain ⟨C, hC⟩ := KPZ.Foundations.Tools.bounded_of_periodic hl hlt (h := H') (hω H hH).1
    exact Foundations.HeightHeat.maximiser_probability hs H'.continuous.measurable
      (fun x => (le_abs_self _).trans (hC x)) 0
  constructor
  · intro n hn f hf hfB hf0 hfP
    obtain ⟨C, hC⟩ := hfB
    have hfabs X : |f X| ≤ C := (abs_of_nonneg (hf0 X)).trans_le (hC X)
    let mean := fun ω => ∫ X, f X ∂Measure.pi (fun _ : Fin n => μ ω)
    let G := fun ω => Real.exp (-((n : ℝ) * (n + 1) / 2 * I ω)) * mean ω
    obtain ⟨⟨hG, hbound⟩, _⟩ := hweighted n f hf ⟨C, hfabs⟩ hfP
    change Integrable G P at hG
    let start := ∫ Z, attractedTransfer η d v l s (s + T) f Z
      ∂Measure.pi (fun _ : Fin n => maximiser (s + T) H 0)
    have hstart : (∫ ω, G ω ∂P) ≤ start := hbound hf0
    change ∫⁻ ω in E n, ENNReal.ofReal (mean ω) ∂P ≤ ENNReal.ofReal (2 * start)
    calc
      _ ≤ ENNReal.ofReal (∫ ω, 2 * G ω ∂P) := by
        refine stopped_lintegral_le (hG.const_mul 2) (fun ω => ?_) ?_
        · exact mul_nonneg (by norm_num)
            (mul_nonneg (Real.exp_pos _).le (integral_nonneg hf0))
        · filter_upwards [hprob] with ω hω hE
          let := hω
          have hm : 0 ≤ mean ω := by
            simpa only [integral_zero] using
              integral_mono (integrable_const 0) (stopped_test_integrable (μ ω) hf hfabs) hf0
          have he := stopped_half_le_exp (neg_le_neg (stopped_energy_weight hn hE))
          calc
            mean ω = 2 * ((1 / 2) * mean ω) := by ring
            _ ≤ 2 * G ω :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he hm) (by norm_num)
      _ ≤ _ := by
        rw [integral_const_mul]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hstart (by norm_num))
  · intro k hk φ hφ hφb hφp
    let n := k + k
    let mean := fun ω => ∫ X, φ X ∂Measure.pi (fun _ : Fin k => μ ω)
    let A := fun ω => Real.exp ((n : ℝ) * Y ω) * (mean ω) ^ 2
    let B := fun ω => Real.exp (-((n : ℝ) * Y ω) - (n : ℝ) * (n + 1) / 2 * I ω)
    let Q := ∫ Z, attractedTransfer η d v l s (s + T) (tensorSquare φ) Z
      ∂Measure.pi (fun _ : Fin n => maximiser (s + T) H 0)
    obtain ⟨htm, htb, htp⟩ := stopped_tensor_test hφ hφp hφb
    obtain ⟨_, hA', hQ'⟩ := hweighted n (tensorSquare φ) htm htb htp
    obtain ⟨C, hC⟩ := hφb
    have hfactor : (fun ω => Real.exp ((n : ℝ) * Y ω) *
        (∫ X, tensorSquare φ X ∂Measure.pi (fun _ : Fin n => μ ω))) =ᵐ[P] A := by
      filter_upwards [hprob] with ω hω
      let := hω
      exact congrArg (Real.exp ((n : ℝ) * Y ω) * ·) (stopped_tensor_integral (μ ω) hφ hC)
    have hA : Integrable A P := hA'.congr hfactor
    have hQ : (∫ ω, A ω ∂P) = Q := (integral_congr_ae hfactor).symm.trans hQ'
    have hA0 ω : 0 ≤ A ω := mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
    have hB0 ω : 0 ≤ B ω := (Real.exp_pos _).le
    obtain ⟨hB, hB1⟩ := hexp (n : ℝ)
    change Integrable B P at hB
    change (∫ ω, B ω ∂P) = 1 at hB1
    obtain ⟨hi, hCS⟩ := stopped_sqrt_product hA hB hA0 hB0
    rw [hQ, hB1, Real.sqrt_one, mul_one] at hCS
    have hn : 1 ≤ n := by omega
    have hnk : 2 * k = n := two_mul k
    change 0 ≤ Q ∧
      (∫⁻ ω in E (2 * k), ENNReal.ofReal |mean ω| ∂P) ≤ ENNReal.ofReal (2 * Real.sqrt Q)
    refine ⟨hQ ▸ integral_nonneg hA0, ?_⟩
    rw [hnk]
    calc
      _ ≤ ENNReal.ofReal (∫ ω, 2 * (Real.sqrt (A ω) * Real.sqrt (B ω)) ∂P) := by
        refine stopped_lintegral_le (hi.const_mul 2) (fun ω => by positivity) (ae_of_all _ ?_)
        intro ω hω
        exact stopped_sqrt_weight (stopped_energy_weight hn hω)
      _ ≤ _ := by
        rw [integral_const_mul]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hCS (by norm_num))

end KPZ
