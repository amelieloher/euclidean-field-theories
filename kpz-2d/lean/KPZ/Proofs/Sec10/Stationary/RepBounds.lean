module

public import KPZ.Proofs.Sec10.Stationary.Observables
public import KPZ.Statements.Window
import KPZ.Proofs.Sec10.Stationary.Endpoint
import KPZ.Proofs.Sec10.Stationary.Grid
import KPZ.Proofs.Sec10.Stationary.Moments
import KPZ.Proofs.Sec10.Stationary.Normalize
import KPZ.Proofs.Sec10.Represent
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Foundations.Flow.Stationary.Tools
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Calculus
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import KPZ.Proofs.Foundations.TwoEnded.Convex
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean

/-! Applying the stationary representation to the grid and the origin in
Steps 2 and 3 of the proof of Proposition 10.4. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.StationaryProof

open Foundations

public theorem stationary_rep_bounds (η : Mollifier) (Cw : ℝ) (hw₁ : 1 ≤ Cw) :
    ∃ C : ℝ, 0 < C ∧ ∀ {l : ℝ≥0∞}, 8 ≤ l → l < ⊤ →
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {ξ : NoiseSpace l → Ω → ℝ}, IsRegularWhiteNoise l ξ P →
      ∀ {d v : ℝ}, TwoSidedWindow Cw d v →
      ∀ {μ : Measure Height}, IsStationaryLaw η d v l μ →
      ∀ {H : Ω → Height}, Measurable H → P.map H = μ →
        Indep (MeasurableSpace.comap H inferInstance) (noiseSigma ξ (Ici 0 ×ˢ univ)) P →
      ∀ {t A r γ : ℝ}, 2 ≤ t → 1 ≤ A → 6 / 5 ≤ r → r ^ 2 = t * A →
      ∀ (X Θ : Ω → ℝ), (∀ ω, 0 ≤ X ω) → (∀ ω, 0 ≤ Θ ω) →
      (∀ᵐ ω ∂P, ∀ x : Plane, |smoothedHeight 1 (H ω) x - smoothedHeight 1 (H ω) 0| ≤
        A * X ω * (1 + ‖x‖ / r) ^ (9 / 10 : ℝ)) →
      (∀ᵐ ω ∂P, ∀ x y : Plane, |twoEndedHeight η d v ξ 1 (t + 1) x y ω - γ * t| ≤
        A * Θ ω * (1 + (‖x‖ + ‖y‖) / r) ^ (1 / 10 : ℝ)) →
      ∀ (p : ℝ), 1 ≤ p →
      ∃ M : Ω → ℝ, MemLp M (ENNReal.ofReal p) P ∧
        lpNorm M (ENNReal.ofReal p) P ≤ Real.log (1 + (2 * (⌈r⌉₊ + 1) + 1 : ℝ) ^ 2) +
          p * C ^ (1 / p) ∧
      ∀ᵐ ω ∂P,
        let V := flow η d v ξ 0 t (H ω) ω
        let L := (1152 * (1 + X ω + Θ ω)) ^ (10 / 11 : ℝ)
        diskOsc r 0 V ≤ ENNReal.ofReal (180 * A * (L + Θ ω ^ (10 / 9 : ℝ)) + 6 * M ω + 2) ∧
          |smoothedHeight 1 V 0 - smoothedHeight 1 (H ω) 0 - γ * t| ≤ 8 * A * L ^ 2 + M ω := by
  classical
  obtain ⟨C, hC, hrep⟩ := stationaryRepresentation η Cw hw₁ 1 one_pos
  refine ⟨C, hC, ?_⟩
  intro l hl₈ hlt Ω _ P _ ξ hξ d v hwin μ hμ H hH hmap hind t A r γ ht hA hr hrA
    X Θ hX hΘ hG hF p hp
  have hd := hwin.d_pos
  have hv := hwin.v_pos.le
  have hdl : ENNReal.ofReal d ≤ l := (ENNReal.ofReal_le_ofReal (hwin.d_le_one.trans
    (by norm_num : (1 : ℝ) ≤ 8))).trans (by simpa using hl₈)
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  have ht₀ : 0 < t := by linarith
  have hr₀ : 0 < r := by linarith
  let N := ⌈r⌉₊ + 1
  let J := Option (Fin 2 → Fin (2 * N + 1))
  let y (i : J) : Plane := i.elim 0 (stationaryGrid N)
  have hbound i : ‖y i‖ ≤ 4 * r := by
    cases i with
    | none => simpa only [y, Option.elim_none, norm_zero] using (show 0 ≤ 4 * r by positivity)
    | some u => exact stationaryGrid_norm hr u
  choose R hmR hmoment hidentity using fun i : J =>
    hrep l hl₈ hlt Ω P ξ hξ d v hwin μ hμ H hH hmap hind t ht (y i)
  have hmoment' (i : J) :
      ∫⁻ ω, ENNReal.ofReal (Real.exp |R i ω|) ∂P ≤ ENNReal.ofReal C := by
    refine (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal ?_).trans (hmoment i)
    by_cases h : 0 ≤ R i ω
    · rw [abs_of_nonneg h]
      exact (Real.exp_le_exp.mpr (by linarith)).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
    · rw [abs_of_neg (lt_of_not_ge h), neg_mul, one_mul]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
  obtain ⟨M, hM, hdom, hnorm⟩ := finite_exp_envelope R hmR hC.le hp hmoment'
  have hcard : (Fintype.card J : ℝ) = 1 + (2 * (⌈r⌉₊ + 1) + 1 : ℝ) ^ 2 := by
    simp only [J, Fintype.card_option, Fintype.card_fun, Fintype.card_fin, N, Nat.cast_add,
      Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_pow]
    ring
  refine ⟨M, hM, hnorm.trans_eq (by rw [hcard]), ?_⟩
  have hper := (StationaryProof.start_support hl hlt hμ hH hmap).mono fun _ h => h.1
  have hperiodic := (flowBasic η d v l hd hv hdl hlt Ω P ξ hξ 0 t ht₀.le).2.2.1
  have hcont := (twoEndedConvex η d v l hd hv hdl Ω P ξ hξ.toIsWhiteNoise 1 (t + 1)
    (by linarith)).2.2.2
  filter_upwards [hper, hperiodic, hG, hF, ae_all_iff.2 hidentity] with ω hpω hvω hgω hfω hrepω
  let V := flow η d v ξ 0 t (H ω) ω
  let G (x : Plane) := smoothedHeight 1 (H ω) x - smoothedHeight 1 (H ω) 0
  let F (x z : Plane) := twoEndedHeight η d v ξ 1 (t + 1) x z ω - γ * t
  let I (z : Plane) := ∫ x, heatKernel t (z - x) * Real.exp (G x + F x z)
  let L := (1152 * (1 + X ω + Θ ω)) ^ (10 / 11 : ℝ)
  have hb := KPZ.Foundations.Tools.bounded_of_periodic hl hlt (h := H ω) hpω
  have hGm : Measurable G :=
    ((smoothedHeightCalculus (H ω) hb 1 one_pos).2.1.continuous.sub continuous_const).measurable
  have hFm z : Measurable (fun x => F x z) :=
    (((hcont ω).comp (continuous_id.prodMk continuous_const)).sub continuous_const).measurable
  have he (i : J) : smoothedHeight 1 V (y i) - smoothedHeight 1 (H ω) 0 - γ * t =
      Real.log (I (y i)) + R i ω := by
    let g (x : Plane) := smoothedHeight 1 (H ω) x + twoEndedHeight η d v ξ 1 (t + 1) x (y i) ω
    let c := smoothedHeight 1 (H ω) 0 + γ * t
    have e (x : Plane) : G x + F x (y i) = g x - c := by dsimp only [G, F, g, c]; ring
    obtain ⟨hint, hval⟩ := hrepω i
    dsimp only [I]
    simp_rw [e]
    rw [normalize_heat_log ht₀ (y i) c g hint]
    dsimp only [c]
    linarith only [hval]
  have hg (x : Plane) : |G x| ≤ A * X ω * (1 + ‖x‖ / r) ^ (9 / 10 : ℝ) := by
    simpa only [G, sub_zero] using hgω x
  obtain ⟨hlog, hcmp⟩ := stationary_heat_comparison ht₀ hr₀ hA hrA (hX ω) (hΘ ω)
    G F hGm hFm hg hfω
  have hM₀ : 0 ≤ M ω := (abs_nonneg _).trans (hdom none ω)
  have hE (i : J) :
      |smoothedHeight 1 V (y i) - smoothedHeight 1 V 0| ≤
        60 * A * (L + Θ ω ^ (10 / 9 : ℝ)) + 2 * M ω := by
    have hi := he i
    have h₀ := he (none : J)
    change smoothedHeight 1 V 0 - smoothedHeight 1 (H ω) 0 - γ * t =
      Real.log (I 0) + R none ω at h₀
    rw [show smoothedHeight 1 V (y i) - smoothedHeight 1 V 0 =
      (Real.log (I (y i)) - Real.log (I 0)) + (R i ω - R none ω) by linarith only [hi, h₀]]
    refine (abs_add_le ..).trans (add_le_add (hcmp _ (hbound i)) ?_)
    exact (by simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (R i ω) 0 (R none ω) :
      |R i ω - R none ω| ≤ |R i ω| + |R none ω|).trans
      (by linarith only [hdom i ω, hdom none ω])
  refine ⟨?_, ?_⟩
  · have hbV := KPZ.Foundations.Tools.bounded_of_periodic hl hlt (h := V) (hvω _ hpω).1
    have hB : 0 ≤ 60 * A * (L + Θ ω ^ (10 / 9 : ℝ)) + 2 * M ω := by
      have hA₀ : 0 ≤ A := zero_le_one.trans hA
      have hL : 0 ≤ L := Real.rpow_nonneg (by
        have hx := hX ω
        have ht' := hΘ ω
        linarith) _
      exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hA₀)
        (add_nonneg hL (Real.rpow_nonneg (hΘ ω) _))) (mul_nonneg (by norm_num) hM₀)
    have hh := stationaryGrid_controls V (hbV.imp fun C hC' x => (le_abs_self _).trans (hC' x))
      0 hB (fun u => hE (some u))
    exact diskOsc_le 0 V fun x hx => (hh x (by simpa only [sub_zero] using hx)).trans (by linarith)
  · have hh := he (none : J)
    change smoothedHeight 1 V 0 - smoothedHeight 1 (H ω) 0 - γ * t =
      Real.log (I 0) + R none ω at hh
    change |smoothedHeight 1 V 0 - smoothedHeight 1 (H ω) 0 - γ * t| ≤ _
    rw [hh]
    exact (abs_add_le ..).trans (add_le_add hlog (hdom none ω))

end KPZ.StationaryProof
