module

public import Phi44.Proofs.P1.Couple.TorusStationary
public import Phi44.Proofs.P1.Couple.TestWeight
public import Phi44.Defs.S9.TunedFlow
public import Phi44.Defs.S9.FiniteVolume
public import Phi44.Defs.P1.GaussianCoupling
import Phi44.Proofs.P1.Couple.CriticalCovarianceLimit
import Phi44.Proofs.P1.Couple.PairLimitMoments
import Phi44.Proofs.P1.Couple.PeriodicCost

/-! Lift the tuned torus couplings and their wave budgets to the lattice,
and take the weak limit in paper lines 3348–3354. -/

namespace Phi44.Proofs

open Matrix MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

private theorem coordinate_gaussian_L2 {X : Type*} [Fintype X] [DecidableEq X]
    (C : Matrix X X ℝ) (hC : C.PosSemidef) (x : X) :
    MemLp (fun φ => φ x) 2 (centredGaussian C) := by
  have he : (fun φ : X → ℝ => Pi.single x 1 ⬝ᵥ φ) = fun φ => φ x := by
    funext φ
    simp [dotProduct, Pi.single_apply, ite_mul]
  have h := centredGaussian_dotProduct C hC (Pi.single x 1)
  rw [he] at h
  have hm : MemLp (id : ℝ → ℝ) 2 ((centredGaussian C).map fun φ => φ x) := by
    rw [h]
    exact memLp_id_gaussianReal 2
  exact (memLp_map_measure_iff aestronglyMeasurable_id (measurable_pi_apply x).aemeasurable).mp hm

private theorem difference_measurable {N : ℕ} :
    Measurable (fun z : TorusField N × TorusField N => z.1 - z.2) :=
  measurable_fst.sub measurable_snd

private theorem difference_moment {N : ℕ} [NeZero N]
    (P : Measure (TorusField N × TorusField N)) {mass g : ℝ}
    (hμ : P.map Prod.fst = torusGibbs N mass g)
    (hG : P.map Prod.snd = centredGaussian (covariance_secondMoments (torusGibbs N mass g)))
    (hC : (covariance_secondMoments (torusGibbs N mass g)).PosSemidef)
    (hL : ∀ i, MemLp (fun φ : TorusField N => φ i) 2 (torusGibbs N mass g)) (i : TorusSite N) :
    MemLp (fun φ => φ i) 2 (P.map fun z => z.1 - z.2) := by
  apply (memLp_map_measure_iff (measurable_pi_apply i).aestronglyMeasurable difference_measurable.aemeasurable).mpr
  have h₁ : MemLp (fun z : TorusField N × TorusField N => z.1 i) 2 P := by
    apply (memLp_map_measure_iff (measurable_pi_apply i).aestronglyMeasurable measurable_fst.aemeasurable).mp
    rw [hμ]
    exact hL i
  have h₂ : MemLp (fun z : TorusField N × TorusField N => z.2 i) 2 P := by
    apply (memLp_map_measure_iff (measurable_pi_apply i).aestronglyMeasurable measurable_snd.aemeasurable).mp
    rw [hG]
    exact coordinate_gaussian_L2 _ hC i
  exact h₁.sub h₂

private theorem difference_stationary {N : ℕ} (P : Measure (TorusField N × TorusField N))
    (hSta : ∀ a, P.map (couplingTorusShift a) = P) (x y : TorusSite N) :
    let μ := P.map (fun z => z.1 - z.2)
    (∫ φ, φ x * φ (y + x) ∂μ) = ∫ φ, φ 0 * φ y ∂μ := by
  intro μ
  have hs : Measurable (couplingTorusShift x) := by
    unfold couplingTorusShift
    exact (Measurable.of_eval fun i => (measurable_pi_apply (i + x)).comp measurable_fst).prodMk
      (Measurable.of_eval fun i => (measurable_pi_apply (i + x)).comp measurable_snd)
  have ht (i j : TorusSite N) : Measurable (fun z : TorusField N => z i * z j) :=
    (measurable_pi_apply i).mul (measurable_pi_apply j)
  rw [show μ = P.map (fun z => z.1 - z.2) from rfl,
    integral_map difference_measurable.aemeasurable (ht x (y + x)).aestronglyMeasurable,
    integral_map difference_measurable.aemeasurable (ht 0 y).aestronglyMeasurable]
  have h := integral_map (μ := P) hs.aemeasurable
    ((ht 0 y).comp difference_measurable).aestronglyMeasurable
  rw [hSta] at h
  simpa only [Function.comp_apply, couplingTorusShift, Pi.sub_apply, zero_add] using h.symm

private theorem wave_bound_real {N : ℕ} [NeZero N] {P : Measure (TorusField N × TorusField N)}
    (hL : ∀ x : TorusSite N, MemLp (fun φ : TorusField N => φ x) 2 (P.map fun z => z.1 - z.2))
    (j : TorusSite N) {a : ℝ} (ha : 0 ≤ a)
    (h : (∫⁻ z, ENNReal.ofReal (‖wave j (z.1 - z.2)‖ ^ 2) ∂P) ≤ ENNReal.ofReal a) :
    (∫ z, ‖wave j z‖ ^ 2 ∂P.map (fun z => z.1 - z.2)) ≤ a := by
  have hf : MemLp (wave j) 2 (P.map fun z => z.1 - z.2) := by
    unfold wave
    exact memLp_finsetSum _ fun i _ => (hL i).ofReal.const_mul _
  have hw : Measurable (fun φ : TorusField N => ENNReal.ofReal (‖wave j φ‖ ^ 2)) := by
    unfold wave
    fun_prop
  rw [← lintegral_map hw difference_measurable,
    ← ofReal_integral_eq_lintegral_ofReal hf.norm.integrable_sq
      (Eventually.of_forall fun _ => sq_nonneg _)] at h
  exact (ENNReal.ofReal_le_ofReal_iff ha).mp h

/-- Turn the stationary tuned-torus wave estimate into a stationary
critical-field coupling with its covariance-matched Gaussian. -/
public theorem coupling_tuned_periodic_limit {D : TunedSetup} (hb : 3 ≤ D.b) (hQ : Even D.Q)
    {g U : ℝ} (hg : 0 < g) (hg₁ : g ≤ 1) (hU : 0 ≤ U) (T : TunedFlow D g)
    [IsProbabilityMeasure (criticalLaw g)] (hSta : IsTranslationInvariant (criticalLaw g))
    (hT : ConvergesLocallyWithMoments (fun M => torusLaw (D.side M) (T.gibbs M)) (criticalLaw g))
    (hInv : IntegrableOn (fun p => (latticeSymbol p)⁻¹) brillouinZone)
    (hP : ∀ M : ℕ, 1 ≤ M → let N := D.side M
      let C := covariance_secondMoments (T.gibbs M)
      ∃ P : Measure (TorusField N × TorusField N), IsProbabilityMeasure P ∧
        P.map Prod.fst = T.gibbs M ∧ P.map Prod.snd = centredGaussian C ∧ C.PosDef ∧
        (∀ x, MemLp (fun φ => φ x) 2 (T.gibbs M)) ∧
        (∀ a, P.map (couplingTorusShift a) = P) ∧
        ∀ j : TorusSite N,
          let ρ := (Real.sqrt (omegaSymbol (torusMomentum j) + ((D.b : ℝ) ^ M)⁻¹ ^ 2))⁻¹
          (∫⁻ z, ENNReal.ofReal (‖wave j (z.1 - z.2)‖ ^ 2) ∂P) ≤
            ENNReal.ofReal (U * (ρ / (g⁻¹ + Real.log (2 + ρ))) ^ 2)) :
    let B := U * (1 + Real.log (1 + (D.Q : ℝ))) ^ 2 * (2 * Real.pi)⁻¹ ^ 4
    (∀ x y, criticalCovariance g x y = twoPoint g (x - y)) ∧
      ∃ Q : Measure (Field × Field × Field), IsProbabilityMeasure Q ∧ IsShiftInvariant Q ∧
        Q.map Prod.fst = criticalLaw g ∧
        IsCenteredGaussianField (Q.map (fun t => t.2.2)) (fun x y => twoPoint g (x - y)) ∧
        ∀ v, (∫⁻ t, ENNReal.ofReal (finsuppPairing v (t.1 - t.2.2) ^ 2) ∂Q) ≤
          ENNReal.ofReal B * ∫⁻ p in brillouinZone, ENNReal.ofReal (coupling_testWeight g v p) := by
  intro B
  classical
  choose P hPp hPμ hPG hPC hPL hPS hPW using hP
  let N := D.side
  let σ (M : ℕ) (x : Site) : TorusSite (N M) := fun i => (x i : ZMod (N M))
  let C (M : ℕ) := covariance_secondMoments (T.gibbs M)
  let K (M : ℕ) (x y : Site) := C M (σ M x) (σ M y)
  let E (M : ℕ) (z : TorusField (N M) × TorusField (N M)) : Field × Field :=
    (periodize (N M) z.1, periodize (N M) z.2)
  have hper (M : ℕ) : Measurable (periodize (N M)) :=
    Measurable.of_eval fun x => measurable_pi_apply (σ M x)
  have hE (M : ℕ) : Measurable (E M) := ((hper M).comp measurable_fst).prodMk ((hper M).comp measurable_snd)
  let p (n : ℕ) : ProbabilityMeasure (Field × Field) :=
    ⟨(P (n + 1) (by omega)).map (E (n + 1)),
      (Measure.isProbabilityMeasure_map_iff (hE (n + 1)).aemeasurable).2 (hPp (n + 1) (by omega))⟩
  have hfst (n : ℕ) : (p n).toMeasure.map Prod.fst = torusLaw (N (n + 1)) (T.gibbs (n + 1)) := by
    change ((P (n + 1) _).map (E (n + 1))).map Prod.fst = _
    rw [Measure.map_map measurable_fst (hE _)]
    change (P (n + 1) _).map (periodize (N (n + 1)) ∘ Prod.fst) = _
    rw [← Measure.map_map (hper _) measurable_fst, hPμ]
    rfl
  have hsnd (n : ℕ) : (p n).toMeasure.map Prod.snd =
      (centredGaussian (C (n + 1))).map (periodize (N (n + 1))) := by
    change ((P (n + 1) _).map (E (n + 1))).map Prod.snd = _
    rw [Measure.map_map measurable_snd (hE _)]
    change (P (n + 1) _).map (periodize (N (n + 1)) ∘ Prod.snd) = _
    rw [← Measure.map_map (hper _) measurable_snd, hPG]
  have hG (n : ℕ) : IsCenteredGaussianField ((p n).toMeasure.map Prod.snd) (K (n + 1)) := by
    rw [hsnd]
    exact centredGaussian_field _ (hPC (n + 1) (by omega)).posSemidef (σ (n + 1))
  have hs : Tendsto (fun n : ℕ => n + 1) atTop atTop := tendsto_add_atTop_nat 1
  have hSpin : ConvergesLocallyWithMoments (fun n => (p n).toMeasure.map Prod.fst) (criticalLaw g) := by
    intro I F hF hFb
    simp only [hfst]
    obtain ⟨hi, hI, hlim⟩ := hT I F hF hFb
    exact ⟨hi, hs.eventually hI, hlim.comp hs⟩
  obtain ⟨hCov, hK⟩ := coupling_tuned_covariance_limit hT hSta
  have hK' (x y : Site) : Tendsto (fun n => K (n + 1) x y) atTop (𝓝 (twoPoint g (x - y))) := by
    rw [← hCov]
    exact (hK x y).comp hs
  have hShift (n : ℕ) (y : Site) : (p n).toMeasure.map
      (fun z => (shiftField y z.1, shiftField y z.2)) = (p n).toMeasure := by
    let m := n + 1
    have hm : Measurable (shiftField y) := Measurable.of_eval fun x => measurable_pi_apply (x + y)
    have htor : Measurable (couplingTorusShift (σ m y)) := by
      unfold couplingTorusShift
      exact (Measurable.of_eval fun i => (measurable_pi_apply _).comp measurable_fst).prodMk
        (Measurable.of_eval fun i => (measurable_pi_apply _).comp measurable_snd)
    change ((P m _).map (E m)).map _ = _
    have hm' : Measurable (fun z : Field × Field => (shiftField y z.1, shiftField y z.2)) :=
      (hm.comp measurable_fst).prodMk (hm.comp measurable_snd)
    rw [Measure.map_map hm' (hE m)]
    have he : (fun z : Field × Field => (shiftField y z.1, shiftField y z.2)) ∘ E m =
        E m ∘ couplingTorusShift (σ m y) := by
      funext z
      apply Prod.ext <;> funext x <;>
        simp only [Function.comp_apply, E, periodize, couplingTorusShift, shiftField, σ, Pi.add_apply, Int.cast_add] <;> rfl
    rw [he, ← Measure.map_map (hE m) htor, hPS]
    rfl
  have hsq (n : ℕ) (x : Site) :
      Integrable (fun z : Field × Field => z.1 x ^ 2) (p n).toMeasure ∧
        (∫ z, z.1 x ^ 2 ∂(p n).toMeasure) = K (n + 1) x x := by
    have hf : Measurable (fun φ : Field => φ x ^ 2) := (measurable_pi_apply x).pow_const 2
    have hm := (memLp_map_measure_iff (measurable_pi_apply x).aestronglyMeasurable (hper (n + 1)).aemeasurable).mpr
      (hPL (n + 1) (by omega) (σ (n + 1) x))
    change MemLp (fun φ : Field => φ x) 2 (torusLaw (N (n + 1)) (T.gibbs (n + 1))) at hm
    rw [← hfst] at hm
    refine ⟨(integrable_map_measure hf.aestronglyMeasurable measurable_fst.aemeasurable).mp hm.integrable_sq, ?_⟩
    rw [← integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable, hfst, torusLaw,
      integral_map (hper _).aemeasurable hf.aestronglyMeasurable]
    change (∫ z, z (σ (n + 1) x) ^ 2 ∂T.gibbs (n + 1)) = _
    simp only [K, C, covariance_secondMoments, pow_two]
  let Δ (M : ℕ) : Measure (TorusField (N M)) := if h : 1 ≤ M then
    (P M h).map (fun z => z.1 - z.2) else 0
  have hL : ∀ᶠ M in atTop, ∀ x, MemLp (fun z => z x) 2 (Δ M) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with M hM
    simp only [Δ, dite_eq_left hM]
    exact difference_moment (P M hM) (hPμ M hM) (hPG M hM) (hPC M hM).posSemidef (hPL M hM)
  have hΔS : ∀ᶠ M in atTop, ∀ x y, (∫ z, z x * z (y + x) ∂Δ M) = ∫ z, z 0 * z y ∂Δ M := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with M hM
    simp only [Δ, dite_eq_left hM]
    exact difference_stationary (P M hM) (hPS M hM)
  have hΔW : ∀ᶠ M in atTop, ∀ j : TorusSite (N M),
      let ρ := (Real.sqrt (omegaSymbol (torusMomentum j) + (((D.b ^ M : ℕ) : ℝ)⁻¹) ^ 2))⁻¹
      (∫ z, ‖wave j z‖ ^ 2 ∂Δ M) ≤ U * (ρ / (g⁻¹ + Real.log (2 + ρ))) ^ 2 := by
    filter_upwards [hL, eventually_ge_atTop (1 : ℕ)] with M hL hM
    intro j ρ
    simp only [Δ, dite_eq_left hM] at hL ⊢
    exact wave_bound_real hL j (by positivity) (by simpa only [Nat.cast_pow, ρ] using hPW M hM j)
  refine ⟨hCov, coupling_pair_limit_of_second_moments p (criticalLaw g) (fun n => K (n + 1)) _
    hSpin hG hK' hShift hsq _ fun v ε hε => ?_⟩
  have hPCost := coupling_periodic_cost_upper (show 1 < D.b by omega) hQ hg hg₁ hU hInv Δ hL hΔS hΔW v ε hε
  filter_upwards [hs.eventually hPCost] with n hn
  let F (φ : Field) := ENNReal.ofReal (finsuppPairing v φ ^ 2)
  have hF : Measurable F := by unfold F finsuppPairing Finsupp.sum; fun_prop
  have hP' : Measurable (fun z : Field × Field => z.1 - z.2) := measurable_fst.sub measurable_snd
  change (∫⁻ z, (F ∘ fun z : Field × Field => z.1 - z.2) z ∂(P (n + 1) _).map (E (n + 1))) ≤ _
  rw [lintegral_map (hF.comp hP') (hE _)]
  change (∫⁻ φ, (F ∘ periodize (N (n + 1))) φ ∂Δ (n + 1)) ≤ _ at hn
  simp only [Δ, dite_eq_left (show 1 ≤ n + 1 by omega)] at hn
  rw [lintegral_map (hF.comp (hper (n + 1))) difference_measurable] at hn
  exact hn

end Phi44.Proofs
