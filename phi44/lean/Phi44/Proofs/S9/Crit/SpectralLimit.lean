module

public import Phi44.Proofs.S9.Crit.WeightedSpectrum
public import Phi44.Proofs.S9.Crit.SpectrumAtom
public import Phi44.Proofs.S9.Crit.TorusModes
public import Phi44.Proofs.S9.Crit.LocalLimit
import Phi44.Proofs.S7.Ref.Form
import Mathlib.Topology.Ultrafilter

/-! Spectral representation of a local limit of the tuned tori,
paper lines 2890–2896. -/

open Filter MeasureTheory Complex Set
open scoped ENNReal NNReal Topology

namespace Phi44.Proofs

private theorem centered_phase {N : ℕ} [NeZero N] (j : TorusSite N) (x : Site) :
    exp (I * (momentumDot (criticalCenteredMomentum j) x : ℂ)) =
      exp (wavePhase j (fun k => (x k : ZMod N)) * I) := by
  let z : ℤ := ∑ k, criticalCenteredIndex (j k) * x k
  have he : momentumDot (criticalCenteredMomentum j) x = 2 * Real.pi * (z : ℝ) / N := by
    simp only [momentumDot, criticalCenteredMomentum, z, Int.cast_sum, Int.cast_mul, Finset.mul_sum,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  change _ = formWave j _
  rw [he, formWave_char, ← show (z : ZMod N) = ∑ k, j k * (x k : ZMod N) by
    simp only [z, Int.cast_sum, Int.cast_mul, criticalCenteredIndex_cast], ZMod.stdAddChar_coe]
  push_cast
  congr 1
  ring

private noncomputable def phaseTest (x : Site) : BoundedContinuousFunction (Fin 4 → ℝ) ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun p => exp (I * (momentumDot p x : ℂ)))
    (by unfold momentumDot; fun_prop) 1
    (fun p => by rw [mul_comm, norm_exp_ofReal_mul_I])

private theorem atomic_phase_integral {N : ℕ} [NeZero N] {m g : ℝ} (hg : 0 < g)
    (hd : DataGibbsIsProbability.Stmt) (hf : TorusFourier.Stmt) (x : Site) :
    (∫ p, phaseTest x p ∂(criticalAtomicSpectrum N (fun j => ∫ φ, ‖wave j φ‖ ^ 2 ∂torusGibbs N m g) :
      Measure (Fin 4 → ℝ))) =
      ((∫ φ, φ 0 * φ x ∂torusLaw N (torusGibbs N m g) : ℝ) : ℂ) := by
  let w (j : TorusSite N) := ∫ φ, ‖wave j φ‖ ^ 2 ∂torusGibbs N m g
  let t (k : Fin 4) : ZMod N := (x k : ZMod N)
  have hw (j : TorusSite N) : 0 ≤ w j := integral_nonneg fun _ => sq_nonneg _
  have hper : Measurable (periodize N) := by unfold periodize; fun_prop
  rw [torusLaw, integral_map hper.aemeasurable (by fun_prop)]
  simp only [periodize, Pi.zero_apply, Int.cast_zero]
  change (∫ p, phaseTest x p ∂Measure.sum (fun j : TorusSite N => ENNReal.ofReal ((N : ℝ)⁻¹ ^ 4 * w j) •
      Measure.dirac (criticalCenteredMomentum j))) = ((∫ φ, φ 0 * φ t ∂torusGibbs N m g : ℝ) : ℂ)
  have hi (j : TorusSite N) : Integrable (phaseTest x)
      (ENNReal.ofReal ((N : ℝ)⁻¹ ^ 4 * w j) • Measure.dirac (criticalCenteredMomentum j)) :=
    ((phaseTest x).integrable _).smul_measure ENNReal.ofReal_ne_top
  rw [Measure.sum_fintype, integral_finsetSum_measure (fun j _ => hi j)]
  have he : (∫ φ, φ 0 * φ t ∂torusGibbs N m g) = ∫ φ, φ t * φ 0 ∂torusGibbs N m g :=
    integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)
  rw [he, critical_spin_fourier hd hf hg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (mul_nonneg (by positivity) (hw j)),
    Complex.real_smul, ofReal_mul, ofReal_pow, ofReal_inv, ofReal_natCast, inv_pow, mul_assoc]
  congr 2
  exact centered_phase j x

private theorem positive_symbol_on_zone {p : Fin 4 → ℝ} (hp : p ∈ brillouinZone) (h0 : p ≠ 0) :
    0 < latticeSymbol p := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp h0
  have h1 : -(2 * Real.pi) < p k := by linarith only [hp.1 k, Real.pi_pos]
  have h2 : p k < 2 * Real.pi := by linarith only [hp.2 k, Real.pi_pos]
  have hcos : 0 < 1 - Real.cos (p k) := sub_pos.mpr <|
    (Real.cos_le_one _).lt_of_ne (fun he => hk ((Real.cos_eq_one_iff_of_lt_of_lt h1 h2).mp he))
  apply mul_pos two_pos
  exact hcos.trans_le (Finset.single_le_sum (fun i _ => sub_nonneg.mpr (Real.cos_le_one (p i))) (Finset.mem_univ k))

private theorem zone_nonzero {μ : Measure (Fin 4 → ℝ)}
    (hs : μ brillouinZoneᶜ = 0) (hμ0 : μ {0} = 0) :
    ∀ᵐ p ∂μ, 0 < latticeSymbol p := by
  have hh : ∀ᵐ p ∂μ, p ∈ brillouinZone := hs
  have h0 : ∀ᵐ p ∂μ, p ≠ 0 := by
    simpa only [ae_iff, mem_ofPred_eq, not_not, ofPred_eq_eq_singleton] using hμ0
  filter_upwards [hh, h0] with p hp hp0
  exact positive_symbol_on_zone hp hp0

/-- Spectral representation and reciprocal-dispersion bounds on one Brillouin zone.
The discrete bounds are the two-sided wave estimates and the vanishing normalized
zero mode at the chosen subsequence. -/
public theorem critical_local_spectral_density
    (hd : DataGibbsIsProbability.Stmt) (hf : TorusFourier.Stmt) (hR : RiemannSum.ofCellOscillation.Stmt)
    {g : ℝ} (hg : 0 < g) {L : ℕ → ℕ} [∀ n, NeZero (L n)] (hL : Tendsto L atTop atTop)
    (hEven : ∀ n, Even (L n)) {mass : ℕ → ℝ} {μ : Measure Field}
    (hconv : ConvergesLocallyWithMoments (fun n => torusLaw (L n) (torusGibbs (L n) (mass n) g)) μ)
    {c : ℝ} (hc : 0 < c) {τ : ℕ → ℝ} (hτ : ∀ n, 0 ≤ τ n) (hτlim : Tendsto τ atTop (𝓝 0))
    (hlo : ∀ᶠ n in atTop, ∀ j : TorusSite (L n),
      c ≤ (latticeSymbol (criticalCenteredMomentum j) + τ n) *
        ∫ φ, ‖wave j φ‖ ^ 2 ∂torusGibbs (L n) (mass n) g)
    (hIR : InfraredBound.Stmt)
    (hz : Tendsto (fun n => (L n : ℝ)⁻¹ ^ 4 *
      ∫ φ, ‖wave (0 : TorusSite (L n)) φ‖ ^ 2 ∂torusGibbs (L n) (mass n) g) atTop (𝓝 0)) :
    ∃ G : (Fin 4 → ℝ) → ℝ, IntegrableOn G brillouinZone ∧
      (∀ᵐ p ∂volume.restrict brillouinZone, c / latticeSymbol p ≤ G p ∧ G p ≤ 1 / latticeSymbol p) ∧
      ∀ x : Site, ((∫ φ, φ 0 * φ x ∂μ : ℝ) : ℂ) =
        ((2 * Real.pi)⁻¹ ^ 4 : ℝ) * ∫ p in brillouinZone, exp (I * (momentumDot p x : ℂ)) * (G p : ℂ) := by
  let w (n : ℕ) (j : TorusSite (L n)) := ∫ φ, ‖wave j φ‖ ^ 2 ∂torusGibbs (L n) (mass n) g
  let μs (n : ℕ) := criticalAtomicSpectrum (L n) (w n)
  let a := (2 * Real.pi)⁻¹ ^ 4
  have ha : 0 < a := by dsimp [a]; positivity
  have hw (n : ℕ) (j : TorusSite (L n)) : 0 ≤ w n j := integral_nonneg fun _ => sq_nonneg _
  have hmass' : Tendsto (fun n => (L n : ℝ)⁻¹ ^ 4 * ∑ j, w n j) atTop
      (𝓝 (∫ φ, φ 0 * φ 0 ∂μ)) := by
    have hm (n : ℕ) : (L n : ℝ)⁻¹ ^ 4 * ∑ j, w n j =
        ∫ φ, φ 0 * φ 0 ∂torusLaw (L n) (torusGibbs (L n) (mass n) g) := by
      have hh := congrArg Complex.re (atomic_phase_integral (N := L n) (m := mass n) hg hd hf 0)
      have ht : phaseTest 0 = 1 := by
        ext p
        simp only [phaseTest, BoundedContinuousFunction.coe_ofNormedAddCommGroup, momentumDot,
          Pi.zero_apply, Int.cast_zero, mul_zero, Finset.sum_const_zero, ofReal_zero, exp_zero,
          BoundedContinuousFunction.coe_one, Pi.one_apply]
      rw [ht] at hh
      have h := critical_atomic_integral (w n) (hw n) 1
      simp only [BoundedContinuousFunction.coe_one, Pi.one_apply, mul_one, integral_const, smul_eq_mul] at h hh
      have hh' : (μs n : Measure (Fin 4 → ℝ)).real Set.univ =
          ∫ φ, φ 0 * φ 0 ∂torusLaw (L n) (torusGibbs (L n) (mass n) g) := by
        simpa only [real_smul, mul_one, ofReal_re] using hh
      exact h.symm.trans hh' 
    simpa only [hm] using (critical_two_point_limit hconv 0 0).2.2
  let C := Real.toNNReal ((∫ φ, φ 0 * φ 0 ∂μ) + 1)
  have hC : ∀ᶠ n in atTop, (L n : ℝ)⁻¹ ^ 4 * ∑ j, w n j ≤ (C : ℝ) :=
    (hmass'.eventually_le_const (lt_add_one _)).mono fun _ hn => hn.trans (Real.le_coe_toNNReal _)
  obtain ⟨ν, hs, hcluster⟩ := critical_atomic_cluster hw hC
  obtain ⟨l, hl, hlim⟩ := mapClusterPt_iff_ultrafilter.mp hcluster
  have hu (n : ℕ) (j : TorusSite (L n)) (hj : j ≠ 0) :
      w n j ≤ (latticeSymbol (criticalCenteredMomentum j))⁻¹ := by
    rw [criticalCenteredMomentum_symbol]
    exact critical_infrared_modes hd hIR hg (hEven n) hj
  have hhi (n : ℕ) (j : TorusSite (L n)) : latticeSymbol (criticalCenteredMomentum j) * w n j ≤ 1 := by
    by_cases hj : j = 0
    · subst j
      simp [latticeSymbol, criticalCenteredMomentum, criticalCenteredIndex]
    · have hp := positive_symbol_on_zone (criticalCenteredMomentum_mem j) (fun he => by
        apply hj
        funext k
        have h := congrFun he k
        have hzero : (criticalCenteredIndex (j k) : ℝ) = 0 := by
          simpa only [criticalCenteredMomentum, Pi.zero_apply, div_eq_zero_iff, mul_eq_zero,
            Real.two_pi_pos.ne', Nat.cast_ne_zero.mpr (NeZero.ne _), or_false, false_or] using h
        have hzero' : criticalCenteredIndex (j k) = 0 := by exact_mod_cast hzero
        change j k = (0 : ZMod (L n))
        rw [← criticalCenteredIndex_cast (j k), hzero', Int.cast_zero])
      exact (mul_le_mul_of_nonneg_left (hu n j hj) hp.le).trans_eq (mul_inv_cancel₀ hp.ne')
  have h0 := critical_spectrum_zero_atom hw (Eventually.of_forall hu) hz hl hlim
  have hb := critical_weightedSpectrum_bounds hR hL hEven hw hτ hτlim hc.le hlo
    (Eventually.of_forall hhi) hl hlim
  have hω : Measurable (fun p : Fin 4 → ℝ => ENNReal.ofReal (latticeSymbol p)) := by
    unfold latticeSymbol
    fun_prop
  obtain ⟨D, hD, hν, hDbd⟩ := critical_density_of_weighted_bounds hω
    ((zone_nonzero hs h0).mono fun _ hp => ENNReal.ofReal_ne_zero_iff.mpr hp)
    (ae_of_all _ fun _ => ENNReal.ofReal_ne_top) (ENNReal.ofReal c) hb.1 hb.2
  let G (p : Fin 4 → ℝ) := (D p).toReal
  have hDfin : ∫⁻ p, D p ∂(criticalBrillouinMeasure : Measure (Fin 4 → ℝ)) ≠ ∞ := by
    have he := withDensity_apply (μ := (criticalBrillouinMeasure : Measure (Fin 4 → ℝ))) D MeasurableSet.univ
    rw [Measure.restrict_univ, ← hν] at he
    rw [← he]
    exact measure_ne_top _ _
  have hGi : Integrable G (volume.restrict brillouinZone) := by
    have h := integrable_toReal_of_lintegral_ne_top hD.aemeasurable hDfin
    change Integrable G (ENNReal.ofReal a • volume.restrict brillouinZone) at h
    exact (integrable_smul_measure (ENNReal.ofReal_ne_zero_iff.mpr ha) ENNReal.ofReal_ne_top).mp h
  have hDb : ∀ᵐ p ∂volume.restrict brillouinZone,
      ENNReal.ofReal c * (ENNReal.ofReal (latticeSymbol p))⁻¹ ≤ D p ∧
        D p ≤ (ENNReal.ofReal (latticeSymbol p))⁻¹ := by
    change ∀ᵐ p ∂ENNReal.ofReal a • volume.restrict brillouinZone, _ at hDbd
    exact (Measure.ae_ennreal_smul_measure_iff (ENNReal.ofReal_ne_zero_iff.mpr ha)).mp hDbd
  have hρ0 : (volume.restrict brillouinZone : Measure (Fin 4 → ℝ)) {0} = 0 := by simp
  have hρs : (volume.restrict brillouinZone : Measure (Fin 4 → ℝ)) brillouinZoneᶜ = 0 :=
    by rw [Measure.restrict_apply (show MeasurableSet brillouinZoneᶜ from measurableSet_Icc.compl),
      compl_inter_self, measure_empty]
  refine ⟨G, hGi, ?_, ?_⟩
  · filter_upwards [hDb, zone_nonzero hρs hρ0] with p hp hωp
    rw [← ENNReal.ofReal_inv_of_pos hωp, ← ENNReal.ofReal_mul hc.le] at hp
    have hpfin : D p ≠ ∞ := (hp.2.trans_lt ENNReal.ofReal_lt_top).ne
    exact ⟨by simpa only [ENNReal.toReal_ofReal (mul_nonneg hc.le (inv_nonneg.mpr hωp.le)), div_eq_mul_inv]
        using ENNReal.toReal_mono hpfin hp.1,
      by simpa only [ENNReal.toReal_ofReal (inv_nonneg.mpr hωp.le), one_div] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hp.2⟩
  · intro x
    have hνtest := (FiniteMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hlim (phaseTest x)
    have hγtest := (Complex.continuous_ofReal.continuousAt.tendsto).comp
      (((critical_two_point_limit hconv 0 x).2.2).mono_left hl)
    have he := tendsto_nhds_unique
      (hνtest.congr fun n => atomic_phase_integral (m := mass n) hg hd hf x) hγtest
    rw [← he, hν, integral_withDensity_eq_integral_toReal_smul hD
      (ae_lt_top hD hDfin)]
    change (∫ p, (D p).toReal • phaseTest x p ∂ENNReal.ofReal a • volume.restrict brillouinZone) = _
    rw [integral_smul_measure, ENNReal.toReal_ofReal ha.le, Complex.real_smul]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun p => by
      simp only [phaseTest, BoundedContinuousFunction.coe_ofNormedAddCommGroup, Complex.real_smul, G, mul_comm])

end Phi44.Proofs
