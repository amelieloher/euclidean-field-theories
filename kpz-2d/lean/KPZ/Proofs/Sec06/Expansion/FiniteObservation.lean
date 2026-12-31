module

public import KPZ.Proofs.Sec06.Expansion.PolynomialData
import KPZ.Proofs.Sec06.Expansion.OutputAction
import KPZ.Proofs.Closed.StationarySampleOneStep
import KPZ.Proofs.Closed.ObservationFuturesExpansion
import KPZ.Proofs.Sec06.Expansion.Approximation
import KPZ.Proofs.Sec06.Expansion.FreeInvariants
import KPZ.Proofs.Sec06.Expansion.FreeTransfers
import KPZ.Proofs.Sec06.Expansion.TerminalWeight
import KPZ.Proofs.Sec06.Expansion.Terminal
import KPZ.Proofs.Sec06.Expansion.PolynomialGrowth
import KPZ.Proofs.Sec06.Expansion.Variation
import KPZ.Proofs.Sec06.Expansion.FiniteVariation
import KPZ.Proofs.Sec06.Expansion.CoefficientLimit
import KPZ.Proofs.Sec05.Interval.Constants
import KPZ.Proofs.Sec06.OneStep.Projected
import KPZ.Proofs.Foundations.TorusMeasures.StationaryMarginals
import KPZ.Proofs.Foundations.TorusMeasures.ProjectedVariation

/-! The finite observation polynomial and its approximation error for
observations with no short initial positions, the proof of Theorem 6.4. -/

open MeasureTheory
open scoped ENNReal

namespace KPZ.Expansion

open Foundations Trial Futures

private theorem nonnegative_coefficient_bound {C A x : ℝ} (hC : 0 ≤ C) (hA : C ≤ A)
    (hx : 1 ≤ x) : C * x ^ C ≤ A * x ^ A :=
  mul_le_mul hA (Real.rpow_le_rpow_of_exponent_le hx hA) (Real.rpow_nonneg (by positivity) _) (hC.trans hA)

private theorem freeChain_freeLaw {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    {T : ℝ} (hT : T ∈ Set.Icc (0 : ℝ) 1) {N n : ℕ}
    (F : ℕ → (m a : ℕ) → PositionMeasures (m + 2 * a) →ₗ[ℝ] PositionMeasures m)
    (hF : ∀ i m, i < N → m ≤ n → ∀ ν : PositionMeasures m, IsProjectedMeasure l ν →
      IsFreeTransfer l (smoothingSchedule l T i) (smoothingSchedule l T (i + 1)) ν (F i m 0 ν))
    (p : ℕ) (hp : p ≤ n) :
    freeChain F 0 p N (freePositions l (smoothingSchedule l T N) p) =
      freePositions l (1 + T) p := by
  have ht : 0 < 1 + T := by linarith only [hT.1]
  have hs : 0 < smoothingSchedule l T N :=
    zero_lt_one.trans_le (terminalSchedule_bounds hl hlt hT N).1
  have hNX : 1 + T ≤ smoothingSchedule l T N := by
    change smoothingSchedule l T 0 ≤ _
    apply monotone_nat_of_le_succ (fun i => by
      rw [smoothingSchedule]
      exact le_add_of_nonneg_right (le_min
        (zero_le_one.trans (terminalSchedule_bounds hl hlt hT i).1) (sq_nonneg _)))
    exact Nat.zero_le _
  have hh := freeChain_transfer hl hlt hT F hF hp (freePositions_projected hl hlt hs p) 0 N
    (by omega)
  exact freeTransfer_unique hl hlt
    (show IsFreeTransfer l (1 + T) (smoothingSchedule l T N) _ _ by simpa only [smoothingSchedule, zero_add] using hh)
    (freePositions_transfer hl hlt ht hNX p)

private theorem intervalCoefficient_degree_zero
    (F : ℕ → (m a : ℕ) → PositionMeasures (m + 2 * a) →ₗ[ℝ] PositionMeasures m)
    (B : (m : ℕ) → PositionMeasures m) (i N m : ℕ) :
    intervalCoefficient F B i N m 0 = freeChain F i m N (B m) := by
  rw [intervalCoefficient_firstInsertion]
  simp only [ite_true, positiveIntervalCoefficient, Finset.range_zero, Finset.sum_empty,
    map_zero, Finset.sum_const_zero, add_zero]

private theorem symmetric_sub {n : ℕ} {ν ρ : PositionMeasures n}
    (hν : IsSymmetricPositions ν) (hρ : IsSymmetricPositions ρ) : IsSymmetricPositions (ν - ρ) := by
  intro σ
  rw [sub_eq_add_neg, ← neg_one_smul ℝ ρ, VectorMeasure.map_add, VectorMeasure.map_smul, hν σ, hρ σ]

private theorem freePositions_apply_univ {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    {s : ℝ} (hs : 0 < s) (n : ℕ) : freePositions l s n Set.univ = 1 := by
  let ν := freePositions l s n
  let _ : IsFiniteMeasure ν.variation :=
    SignedMeasure.totalVariation_eq_variation ν ▸ inferInstance
  have h := integrate_freePositions hl hlt hs (fun _ : Fin n → Plane => (1 : ℝ))
  have hπ := (projectedPositionVariation.1 l hl hlt n).1
  let _ := freePositionLaw_probability hs
  have : IsProbabilityMeasure ((Measure.pi (fun _ : Fin n => freePositionLaw s)).map
      (projectPositions l)) := (Measure.isProbabilityMeasure_map_iff hπ.aemeasurable).2 inferInstance
  change ν.integral (fun _ => 1) (ContinuousLinearMap.mul ℝ ℝ) = _ at h
  rw [VectorMeasure.integral_const, integral_const, probReal_univ, one_smul] at h
  change 1 * ν Set.univ = 1 at h
  simpa only [one_mul] using h

/-- A finite polynomial of degree `K`, with coefficients chosen before `v`
and before the probability space, approximates a long-initial observation. -/
public theorem finiteObservationPolynomial (η : Mollifier) (K n : ℕ) :
    ∃ c₀ u₀ c D : ℝ, 0 < c₀ ∧ 0 < u₀ ∧ 0 < c ∧ 0 < D ∧
    ∃ (G : ℕ → ℝ) (A : ℝ) (αs : ℕ → ℕ → ℝ) (αo : ℕ → ℕ → ℕ → ℝ),
    (∀ N, 0 ≤ G N) ∧ 1 ≤ A ∧ (∀ m, 3 ≤ αs m 0 ∧ StrictMono (αs m)) ∧
    (∀ m r, 3 ≤ αo m r 0 ∧ StrictMono (αo m r)) ∧
    ∀ (d : ℝ), 0 < d → d ≤ 1 → ∀ l : ℝ≥0∞, 1 ≤ l → l < ⊤ →
    ∀ T ∈ Set.Icc (0 : ℝ) 1, ∀ N : ℕ, 1 ≤ N → ∀ n₀ n₁ n₂ r₁ r₂ : ℕ,
    let a : ObservationShape := ⟨n₀,0,n₁,n₂,r₁,r₂⟩
    a.size ≤ n →
    ∃ P : ℕ → PositionMeasures a.positions,
      Nonempty (PolynomialData η K n A αs αo d l T N n₀ n₁ n₂ r₁ r₂ P) ∧
      (∀ j ≤ K, IsProjectedMeasure l (P j) ∧
        weightedVariation 1 (P j) ≤ ENNReal.ofReal (G N)) ∧
      (∀ f : (Fin a.positions → Plane) → ℝ, Measurable f → IsPeriodicTest l f →
        (∀ X, |f X| ≤ 1) → integrateSigned (P 0) f = observationFreeIntegral l T a f) ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
        (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ Q →
        ∀ v, WeakCoupling η u₀ d v → referenceCoupling η d v * (1 + N) ≤ c₀ →
          ∀ μ, IsStationaryLaw η d v l μ → ∃ ν : PositionMeasures a.positions,
            IsObservation η d v μ Q ξ T a ν ∧
              weightedVariation 1 (ν - expansionPolynomial K (referenceCoupling η d v) P) ≤
                ENNReal.ofReal (D * (1 + (N : ℝ)) ^ D *
                  (referenceCoupling η d v ^ (K + 1) + Real.exp (-c * N))) := by
  classical
  let n' := n + 2 * K
  obtain ⟨cs,us,Cs,hcs,hus,hCs,αs,hαs,hS⟩ := stationarySampleOneStep η K n'
  obtain ⟨co,uo,Co,hco,huo,hCo,αo,hαo,hO⟩ := observationFuturesExpansion η K n
  obtain ⟨ut,Ct,hut,hCt,hterm⟩ := terminalDifference_bound η
  obtain ⟨c',hc',hmix⟩ := freeChain_mix
  let c := min c' 1
  let H := 2 + n' * Ct
  obtain ⟨C,hC,hfree⟩ := hmix n'
  let A := max 1 (max Cs Co)
  have hA : 1 ≤ A := le_max_left _ _
  have hc : 0 < c := lt_min hc' zero_lt_one
  have hπlog : 0 < Real.pi / Real.log 2 := div_pos Real.pi_pos (Real.log_pos (by norm_num))
  obtain ⟨D,hD,hgrowth⟩ := approximation_polynomial_growth K hA (zero_le_one.trans hC)
    (show 0 ≤ H by positivity) hc (min_le_right _ _)
  let G (N : ℕ) := (((K : ℝ) + 1) * (A * (1 + (N : ℝ)) ^ A)) ^ (N + 1)
  let c₀ := min (Real.pi / Real.log 2) (min cs co)
  let u₀ := min 1 (min ut (min us uo))
  refine ⟨c₀,u₀,c,D,lt_min hπlog (lt_min hcs hco),
    lt_min zero_lt_one (lt_min hut (lt_min hus huo)),hc,hD,G,A,αs,αo,fun _ => by positivity,hA,hαs,hαo,?_⟩
  intro d hd hd₁ l hl hlt T hT N hN n₀ n₁ n₂ r₁ r₂ a ha
  let m := n₀ + n₁ + n₂
  have hm : m + 2 * K ≤ n' := by
    change a.positions + 2 * K ≤ n + 2 * K
    have hsize : a.size = a.positions + a.firstPower + a.secondPower := rfl
    omega
  have hex (i p : ℕ) (hi : i < N) (hp : p ≤ n') :=
    hS d hd hd₁ l hl hlt T hT N hN i p hi hp
  choose b Fs hb hsc hmap hf₀ hstep using hex
  let F (i p a : ℕ) : PositionMeasures (p + 2 * a) →ₗ[ℝ] PositionMeasures p :=
    if h : i < N ∧ p ≤ n' then Fs i p h.1 h.2 a else 0
  have hFdef (i p : ℕ) (hi : i < N) (hp : p ≤ n') (j : ℕ) :
      F i p j = Fs i p hi hp j := by
    have h : i < N ∧ p ≤ n' := ⟨hi,hp⟩
    simp only [F, dite_eq_left h]
  have hF₀ (i p : ℕ) (hi : i < N) (hp : p ≤ n') (ρ : PositionMeasures p)
      (hρ : IsProjectedMeasure l ρ) :
      IsFreeTransfer l (smoothingSchedule l T i) (smoothingSchedule l T (i + 1)) ρ (F i p 0 ρ) := by
    rw [hFdef i p hi hp]
    exact hf₀ i p hi hp ρ hρ
  obtain ⟨bo,O,hbo,hsco,hOmap,hO₀,hOerr⟩ := hO d hd hd₁ l hl hlt T hT N hN n₀ n₁ n₂ r₁ r₂ ha
  let B := freePositions l (smoothingSchedule l T N)
  have hs (i : ℕ) : 0 < smoothingSchedule l T i :=
    zero_lt_one.trans_le (terminalSchedule_bounds hl hlt hT i).1
  let P := observationPolynomialCoefficient F O B N
  let M := A * (1 + (N : ℝ)) ^ A
  have hM : 0 ≤ M := by positivity
  have hMs : Cs * (1 + (N : ℝ)) ^ Cs ≤ M :=
    nonnegative_coefficient_bound hCs.le ((le_max_left _ _).trans (le_max_right _ _)) (by simp)
  have hMo : Co * (1 + (N : ℝ)) ^ Co ≤ M :=
    nonnegative_coefficient_bound hCo.le ((le_max_right _ _).trans (le_max_right _ _)) (by simp)
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · let β (i p q j : ℕ) :=
      if h : i < N ∧ p ≤ n' then b i p h.1 h.2 q j else 0
    have hβ (i p : ℕ) (hi : i < N) (hp : p ≤ n') (q j : ℕ) :
        β i p q j = b i p hi hp q j := by
      have h : i < N ∧ p ≤ n' := ⟨hi,hp⟩
      simp only [β, dite_eq_left h]
    refine ⟨⟨F,O,β,bo,rfl,?_,hF₀,?_⟩⟩
    · intro i p hi hp s S scale D j hj
      constructor
      · intro q hq
        rw [hβ i p hi hp]
        obtain ⟨hh,_,he⟩ := hb i p hi hp q j hj (hq.trans hj)
        exact ⟨hh.trans hMs,he⟩
      · intro ρ hρ
        rw [hFdef i p hi hp]
        obtain ⟨hh,_,_,_,haction⟩ := hmap i p hi hp j hj ρ hρ
        refine ⟨hh, fun f hf => ?_⟩
        simp_rw [hβ i p hi hp]
        exact haction f hf.1 hf.2.1 hf.2.2
    · intro D₁ D₂ j hj
      constructor
      · intro q₁ q₂ hq
        obtain ⟨hh,_,he⟩ := hbo q₁ q₂ j hj (hq.trans hj)
        exact ⟨hh.trans hMo,he⟩
      · intro ρ hρ
        obtain ⟨hh,_,haction⟩ := hOmap j hj ρ hρ
        refine ⟨hh, ?_⟩
        have hCut (p r q : ℕ) : Real.exp (-(αo p r q * N)) ∈ Set.Ioc (0 : ℝ) 1 :=
          ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr
            (mul_nonneg ((by norm_num : (0:ℝ) ≤ 3).trans
              ((hαo p r).1.trans ((hαo p r).2.monotone (Nat.zero_le q)))) (Nat.cast_nonneg N)))⟩
        apply outputAction_of_blockAction η hd hd₁ hl hlt D₁ D₂ (hCut n₁ r₁) (hCut n₂ r₂) hT.1
          n₀ n₁ n₂ r₁ r₂ j bo ρ _ hh
        intro f₀ hf₀ f₁ hf₁ f₂ hf₂
        have hprod := integrate_futureCoefficientRow_blockTest η hd hd₁
          (zero_lt_one.trans_le hl) hlt D₁ D₂ (hCut n₁ r₁) (hCut n₂ r₂) hT.1
          (r₁ := r₁) (r₂ := r₂) bo ρ hf₀ hf₁ hf₂
        rw [hprod]
        unfold blockTest Futures.block
        simpa only [Nat.zero_add,D₁,D₂] using haction f₀ f₁ f₂ hf₀.1 hf₀.2.1 hf₀.2.2 hf₁.1 hf₁.2.1 hf₁.2.2 hf₂.1 hf₂.2.1 hf₂.2.2
  · apply observationPolynomialCoefficient_variation hM hm F O B
    · intro p _
      exact ⟨freePositions_projected hl hlt (hs N) p, ordinaryVariation_mass _ ▸
        (freePositions_mass hl hlt (hs N) p).le⟩
    · intro i p q hi hp hq ρ hρ
      rw [hFdef i p hi (by omega)]
      obtain ⟨hh,hvar,_⟩ := hmap i p hi (by omega) q hq ρ hρ
      exact ⟨hh,hvar.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hMs) le_rfl)⟩
    · intro j hj ρ hρ
      obtain ⟨hh,hvar,_⟩ := hOmap j hj ρ hρ
      exact ⟨hh,hvar.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hMo) le_rfl)⟩
  · intro f hf hp hb₁
    change integrateSigned (observationPolynomialCoefficient F O B N 0) f = _
    rw [observationPolynomialCoefficient_zero, intervalCoefficient_degree_zero]
    have hm' : m ≤ n' := by omega
    change integrateSigned (O 0 (freeChain F 0 m N (freePositions l (smoothingSchedule l T N) m)))
      f = _
    rw [freeChain_freeLaw hl hlt hT F hF₀ m hm']
    have ht : 0 < 1 + T := hs 0
    apply hO₀ (freePositions l (1 + T) m) (freePositions_projected hl hlt ht m) _ f hf hp hb₁
    intro g hg hgp _
    rw [integrate_freePositions hl hlt ht,
      integral_map (projectedPositionVariation.1 l hl hlt m).1.aemeasurable hg.aestronglyMeasurable]
    apply integral_congr_ae
    exact ae_of_all _ (OneStep.projection_test projectedPositionVariation hl hlt hgp)
  intro Ω _ Q _ ξ hξ v hw hweak μ hμ
  let u := referenceCoupling η d v
  have hu : 0 < u := hw.coupling_pos
  have hu₁ : u ≤ 1 := hw.coupling_le.trans (min_le_left _ _)
  have hws := Interval.weakCoupling_mono hw
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hwo := Interval.weakCoupling_mono hw
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hwt := Interval.weakCoupling_mono hw ((min_le_right _ _).trans (min_le_left _ _))
  have hcs' := hweak.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hco' := hweak.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hexA (i : ℕ) :=
    stationarySampleMarginals η d v l hd hd₁ hw.v_pos hl hlt μ hμ (smoothingSchedule l T i) (hs i)
  choose samples hsamples hmarg using hexA
  obtain ⟨ν,hν,herr⟩ := hOerr Ω Q ξ hξ v hwo hco' μ hμ
    (fun j => samples 0 (m + 2 * j)) (fun j _ => (hsamples 0 _).1)
  refine ⟨ν, hν, ?_⟩
  refine (approximation_error (K := K) (c := c) hl hlt hT hm hu.le hu₁ hM
    (show 0 ≤ u * Real.exp (-(N : ℝ)) by positivity) hC (show 0 ≤ H by positivity)
    F O samples B ν (fun i p => (hsamples i p).1.1) ?_ ?_ hF₀ ?_ ?_ ?_ ?_ ?_).trans
    (ENNReal.ofReal_le_ofReal (hgrowth N u M hu.le hu₁ hM le_rfl))
  · intro p hp
    obtain ⟨hsample, hsym, hmass, hpos⟩ := hsamples N p
    refine ⟨projected_sub hsample.1 (freePositions_projected hl hlt (hs N) p),
      symmetric_sub hsym (freePositions_symmetric hl hlt (hs N) p), ?_, ?_⟩
    · change samples N p Set.univ - B p Set.univ = 0
      rw [hmass, freePositions_apply_univ hl hlt (hs N), sub_self]
    · refine (hterm hl hlt hT hwt (hweak.trans (min_le_left _ _)) hμ _ hsample hpos hmass).trans ?_
      apply ENNReal.ofReal_le_ofReal
      dsimp only [H]
      gcongr
  · intro i p a' hi hp ha' ρ hρ
    by_cases hz : a' = 0
    · subst a'
      have h := hF₀ i p hi (by omega) ρ hρ
      refine ⟨h.1, ?_⟩
      simp only [ite_true, ENNReal.ofReal_one, one_mul]
      exact freeTransfer_variation_le hl hlt (hs i)
        (by
          rw [smoothingSchedule]
          exact le_add_of_nonneg_right (le_min (hs i).le (sq_nonneg _))) h
    · rw [hFdef i p hi (by omega), ite_eq_right hz]
      obtain ⟨hp',hh,_⟩ := hmap i p hi (by omega) a' ha' ρ hρ
      exact ⟨hp', hh.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hMs) le_rfl)⟩
  · intro i p a' hi hp ha₀ ha' ρ hρ hsym
    rw [hFdef i p hi (by omega)]
    obtain ⟨hp',_,hh,hsym',_⟩ := hmap i p hi (by omega) a' ha' ρ hρ
    exact ⟨hp', (hsym' ha₀ hsym).1, (hsym' ha₀ hsym).2,
      hh.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hMs) le_rfl)⟩
  · intro i L p hi hp ρ hρ hmass
    refine (hfree hl hlt hT N F hF₀ i L p hi hp ρ hρ hmass).trans ?_
    apply mul_le_mul' _ le_rfl
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hC)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg (min_le_left c' 1)) (Nat.cast_nonneg L))
  · intro i p J hi hp hJ
    have hh := hstep i p hi (show p ≤ n' by omega) v hws hcs' μ hμ
      (samples i p) (fun j => samples (i + 1) (p + 2 * j))
      (hsamples i p).1 (fun j _ => (hsamples (i + 1) _).1) J hJ
    simp_rw [hFdef i p hi (show p ≤ n' by omega)]
    exact hh.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hMs (by positivity)))
  · intro j hj ρ hρ
    exact (hOmap j hj ρ hρ).2.1.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hMo) le_rfl)
  · exact herr.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hMo (by positivity)))

end KPZ.Expansion
