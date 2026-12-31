module

public import KPZ.Statements.Foundations.Interpolation
import KPZ.Proofs.Foundations.Flow.InterpolationMain.RunningNoise
import KPZ.Proofs.Foundations.Flow.InterpolationMain.KillingStep
import KPZ.Proofs.Foundations.Flow.InterpolationMain.TestTimeStep
import KPZ.Proofs.Foundations.Flow.InterpolationMain.AdaptedKilling
import KPZ.Proofs.Foundations.Flow.Adapted.JointTime
import KPZ.Proofs.Foundations.Flow.Interpolation.Partition
import KPZ.Proofs.Foundations.Profile.Gaussian
import KPZ.Proofs.Sec08.MomentKernels.Potential

/-!
# Interpolation for path-law masses and tuple tests

The frozen product expansion, the variation of the deterministic test and
the increment of the killing factor give an integrated drift on each step
with error of order `(t - s)^(3/2)`. Summing the steps proves the identity
for the expected mass functional, which implements the expectation identities used in
the proof of Lemma 5.2, the proof of Lemma 5.8 and Steps 1 to 4 of the proof of Proposition 5.15.
-/

open Filter MeasureTheory ProbabilityTheory Set Asymptotics
open scoped ENNReal Interval

namespace KPZ.Foundations

open InterpolationMain

/-- The expected mass functional evolves by its integrated covariance drift. -/
public theorem interpolation : Interpolation.Stmt := by
  intro η d v l hd hv hdl Ω _ P _ ξ hξ k n μ hμ Λ _ T hT F B hmF hmB hFb hF Φ hf hΦ θ
  let : ∀ a, IsProbabilityMeasure (μ a) := hμ
  let : ∀ a, IsFiniteMeasure (μ a) := fun _ => inferInstance
  let M := massVector η d v ξ μ
  let E := killing η d v ξ μ θ
  let Q := killingRate η d v ξ μ θ
  let V (t : ℝ) (ω : Ω) := valueCoefficient Φ (M t ω)
  let A (t : ℝ) := testAt η d v ξ t Λ (F t)
  let X (t : ℝ) (ω : Ω) := V t ω * A t ω
  let c := torusPotential η d v l
  let Lₙ := runningNoiseDrift η d v ξ μ Λ Φ F E
  let Lᵦ (t : ℝ) (ω : Ω) := (E t ω * V t ω) * testAt η d v ξ t Λ (B t) ω
  let Lₖ (t : ℝ) (ω : Ω) := Q t ω * (E t ω * X t ω)
  let L (t : ℝ) (ω : Ω) := Lₙ t ω - Lᵦ t ω - Lₖ t ω
  let R : Measure ℝ := volume.restrict (Icc 0 T)
  let f (t : ℝ) := ∫ ω, E t ω * X t ω ∂P
  let g (t : ℝ) := ∫ ω, L t ω ∂P
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  have hc : Continuous c := moments_continuous_periodized_pairPotential η hd hl
  let K := v * rescale d η.autocorr 0
  have hb (x : Plane) : 0 ≤ c x ∧ c x ≤ K :=
    moments_periodized_pairPotential_bounds η hd hv hl hdl x
  have hK : 0 ≤ K := (hb 0).1.trans (hb 0).2
  have hK' (x : Plane) : ‖c x‖ ≤ K := (Real.norm_of_nonneg (hb x).1).trans_le (hb x).2
  have hw := (jointTime η d v l hd hv hdl Ω ξ hξ.measurable_uncurry 0).1
  obtain ⟨C₀, hC₀⟩ := hFb
  let C := max C₀ 0
  have hC : 0 ≤ C := le_max_right _ _
  have hB (r : ℝ) (hr : r ∈ Icc 0 T) (X : Fin n → Path) :
      ‖F r X‖ ≤ C ∧ ‖B r X‖ ≤ C :=
    ⟨(hC₀ r hr X).1.trans (le_max_left _ _), (hC₀ r hr X).2.trans (le_max_left _ _)⟩
  let D := C * Real.sqrt T
  have hD : 0 ≤ D := mul_nonneg hC (Real.sqrt_nonneg _)
  have hΔ (q : TimeStep T) (X : Fin n → Path) :
      ‖F q.finish X - F q.start X‖ ≤ D * Real.sqrt q.length := by
    refine (backward_integral_increment_bound hmB (fun r hr X => (hB r hr X).2) hF
      q.start_nonneg q.ordered q.finish_le X).trans ?_
    dsimp only [D, TimeStep.length]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (length_le_sqrt q.start_nonneg q.ordered q.finish_le) hC
  obtain ⟨CΦ, N, hCΦ⟩ := hΦ
  let C' := max CΦ 0
  have hC' : 0 ≤ C' := le_max_right _ _
  have hg (j : ℕ) (hj : j ≤ 3) (z : Fin k → ℝ) (hz : z ∈ positiveOrthant k) :
      ‖iteratedFDeriv ℝ j Φ z‖ ≤ C' * (1 + ∑ p, (z p + (z p)⁻¹)) ^ N := by
    have h : 0 ≤ 1 + ∑ p, (z p + (z p)⁻¹) :=
      add_nonneg zero_le_one (Finset.sum_nonneg fun p _ =>
        add_nonneg (hz p).le (inv_nonneg.mpr (hz p).le))
    exact (hCΦ j hj z hz).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg h _))
  have hE : TimeMoments P T E := killing_timeMoments μ θ hw hc.measurable hK hb
  have hV : TimeMoments P T V := massCoefficient_timeMoments hξ hd hv hdl hT hw μ hf hC' hg
    (show 0 < 3 by decide) (fun i : Fin 0 => i.elim0) (fun i => i.elim0)
  have hA : TimeMoments P T A := test_timeMoments hξ hd hv hdl hT hw Λ hmF hC hD
    (fun r hr X => (hB r hr X).1) hΔ
  have hX : TimeMoments P T X := hV.mul hA
  have hEX := hE.mul hX
  have hPast (q : TimeStep T) : HasPastVersion P ξ q.start (E q.start) :=
    adapted_killing hξ hd hv hdl μ θ q.start_nonneg hw hc.measurable hK'
  obtain ⟨iₙ, eₙ⟩ := running_noise_step hξ hd hv hdl hT hw hc hK hb μ Λ hf hC' hg hmF hC hD
    (fun r hr X => (hB r hr X).1) hΔ hE hPast
  obtain ⟨iᵦ, eᵦ⟩ := test_time_step hξ hd hv hdl hT hw Λ hmF hmB hC hB hF hE hV
  have eₖ := killing_step μ θ hw hc.measurable hK hb hX
  have iₖ : Integrable (Function.uncurry Lₖ) (R.prod P) := by
    have hmQ : Measurable (Function.uncurry Q) := measurable_killingRate μ θ hw hc.measurable
    have hQ : MomentBound P (fun r : Icc (0 : ℝ) T => Q r) (fun _ => 1) :=
      (killing_moment_family μ θ hw hc.measurable hK hb (s := fun r : Icc 0 T => r)
        (t := fun r : Icc 0 T => r) (fun r => r.2.1) (fun _ => le_rfl) (fun r => r.2.2)).2.1
    have h : MomentBound P (fun (r : Icc (0 : ℝ) T) ω => Lₖ r ω) (fun _ => 1) := by
      simpa only [one_mul, Lₖ] using hQ.mul hEX.size
    exact integrable_slices measurableSet_Icc (hmQ.mul hEX.measurable) h
  have iL : Integrable (Function.uncurry L) (R.prod P) := (iₙ.sub iᵦ).sub iₖ
  have hgI : IntervalIntegrable g volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).2 iL.integral_prod_left
  have eStep : (fun q : TimeStep T => f q.finish - f q.start - ∫ r in q.start..q.finish, g r)
      =O[⊤] TimeStep.errorRate := by
    refine ((eₙ.add eᵦ).add eₖ).congr_left fun q => ?_
    let s := q.start
    let t := q.finish
    have hsI (q : TimeStep T) : q.start ∈ Icc 0 T := ⟨q.start_nonneg, q.ordered.trans q.finish_le⟩
    have htI (q : TimeStep T) : q.finish ∈ Icc 0 T := ⟨q.start_nonneg.trans q.ordered, q.finish_le⟩
    let A₀ := fun r => testAt η d v ξ r Λ (F s)
    let U₀ (ω : Ω) := E s ω * (V t ω * A₀ t ω - V s ω * A₀ s ω)
    let U₁ (ω : Ω) := (E s ω * V t ω) * (A t ω - A₀ t ω)
    let U₂ (ω : Ω) := (E t ω - E s ω) * X t ω
    have hm : Measurable (F s) := by
      change Measurable (Function.uncurry F ∘ Prod.mk s)
      exact hmF.comp measurable_prodMk_left
    have hA₀ (r : Icc 0 T) : MomentBound P (fun (_ : Unit) => A₀ r) (fun _ => 1) := by
      have h := (test_moment_family (η := η) (I := Unit) hξ hd hv hdl Λ hT
        (s := fun _ => (r : ℝ)) (t := fun _ => (r : ℝ)) (fun _ => r.2.1) (fun _ => le_rfl)
        (fun _ => r.2.2) (fun _ => hm) (D := fun _ => C) (fun _ => hC)
        (fun _ X => (hB s (hsI q) X).1)).1
      exact h.scale_rate (D := C.toNNReal) fun _ => by rw [ENNReal.ofNNReal_toNNReal, mul_one]
    have hEₛ := hE.size_at (fun _ : Unit => hsI q)
    have hEₜ := hE.size_at (fun _ : Unit => htI q)
    have hVₛ := hV.size_at (fun _ : Unit => hsI q)
    have hVₜ := hV.size_at (fun _ : Unit => htI q)
    have hAₜ := hA.size_at (fun _ : Unit => htI q)
    have hXₜ := hX.size_at (fun _ : Unit => htI q)
    have i₀ : Integrable U₀ P :=
      (hEₛ.mul ((hVₜ.mul (hA₀ ⟨t, htI q⟩)).sub (hVₛ.mul (hA₀ ⟨s, hsI q⟩)))).integrable_at
        (i := ()) (by simp)
    have i₁ : Integrable U₁ P :=
      ((hEₛ.mul hVₜ).mul (hAₜ.sub (hA₀ ⟨t, htI q⟩))).integrable_at (i := ()) (by simp)
    have i₂ : Integrable U₂ P :=
      ((hEₜ.sub hEₛ).mul hXₜ).integrable_at (i := ()) (by simp)
    have eA : f t - f s = (∫ ω, U₀ ω ∂P) + (∫ ω, U₁ ω ∂P) + ∫ ω, U₂ ω ∂P := by
      have i (u : Icc 0 T) : Integrable (fun ω => E u ω * X u ω) P :=
        hEX.size.integrable_at (i := u) ENNReal.one_ne_top
      calc
        f t - f s = ∫ ω, E t ω * X t ω - E s ω * X s ω ∂P :=
          (integral_sub (i ⟨t, htI q⟩) (i ⟨s, hsI q⟩)).symm
        _ = ∫ ω, U₀ ω + U₁ ω + U₂ ω ∂P := by
          apply integral_congr_ae
          refine ae_of_all _ fun ω => ?_
          dsimp only [U₀, U₁, U₂, X]
          have h : A₀ s ω = A s ω := rfl
          rw [h]
          ring
        _ = (∫ ω, U₀ ω + U₁ ω ∂P) + ∫ ω, U₂ ω ∂P :=
          integral_add (i₀.add i₁) i₂
        _ = _ := by rw [integral_add i₀ i₁]
    let Q' : Measure ℝ := volume.restrict (Ioc s t)
    have hle : Q'.prod P ≤ R.prod P := Measure.prod_mono
      (Measure.restrict_mono (Ioc_subset_Icc_self.trans
        (Icc_subset_Icc q.start_nonneg q.finish_le)) le_rfl) le_rfl
    have eL : (∫ r in s..t, g r) = (∫ r in s..t, ∫ ω, Lₙ r ω ∂P) -
        (∫ r in s..t, ∫ ω, Lᵦ r ω ∂P) - ∫ r in s..t, ∫ ω, Lₖ r ω ∂P := by
      have hst : s ≤ t := q.ordered
      simp only [intervalIntegral.integral_of_le hst]
      have i₀' := iₙ.mono_measure hle
      have i₁' := iᵦ.mono_measure hle
      have i₂' := iₖ.mono_measure hle
      let g₀ (r : ℝ) := ∫ ω, Lₙ r ω ∂P
      let g₁ (r : ℝ) := ∫ ω, Lᵦ r ω ∂P
      let g₂ (r : ℝ) := ∫ ω, Lₖ r ω ∂P
      have ig₀ : Integrable g₀ Q' := i₀'.integral_prod_left
      have ig₁ : Integrable g₁ Q' := i₁'.integral_prod_left
      have ig₂ : Integrable g₂ Q' := i₂'.integral_prod_left
      calc
        _ = ∫ r, g₀ r - g₁ r - g₂ r ∂Q' := by
          apply integral_congr_ae
          filter_upwards [i₀'.prod_right_ae, i₁'.prod_right_ae, i₂'.prod_right_ae] with r h₀ h₁ h₂
          have h₀' : Integrable (Lₙ r) P := h₀
          have h₁' : Integrable (Lᵦ r) P := h₁
          have h₂' : Integrable (Lₖ r) P := h₂
          change (∫ ω, Lₙ r ω - Lᵦ r ω - Lₖ r ω ∂P) = _
          exact (integral_sub (h₀'.sub h₁') h₂').trans
            (congrArg (· - g₂ r) (integral_sub h₀' h₁'))
        _ = (∫ r, g₀ r - g₁ r ∂Q') - ∫ r, g₂ r ∂Q' :=
          integral_sub (ig₀.sub ig₁) ig₂
        _ = ((∫ r, g₀ r ∂Q') - (∫ r, g₁ r ∂Q')) - ∫ r, g₂ r ∂Q' := by
          rw [integral_sub ig₀ ig₁]
    change ((∫ ω, U₀ ω ∂P) - ∫ r in s..t, ∫ ω, Lₙ r ω ∂P) +
      ((∫ ω, U₁ ω ∂P) + ∫ r in s..t, ∫ ω, Lᵦ r ω ∂P) +
      ((∫ ω, U₂ ω ∂P) + ∫ r in s..t, ∫ ω, Lₖ r ω ∂P) =
      f t - f s - ∫ r in s..t, g r
    rw [eA, eL]
    ring
  obtain ⟨U, hU⟩ := isBigO_iff.1 eStep
  have hEq : f T = f 0 + ∫ r in (0 : ℝ)..T, g r := by
    apply InterpolationProof.partition_identity hT f g hgI U
    intro s t hs hst ht
    let q : TimeStep T := ⟨s, t, hs, hst, ht⟩
    have h := (eventually_top.1 hU) q
    rwa [Real.norm_of_nonneg q.errorRate_nonneg, TimeStep.errorRate, TimeStep.length, ← mul_assoc] at h
  have f₀ : f 0 = Φ 1 * ∫ X, F 0 X ∂Λ := by
    have e : (fun ω => E 0 ω * X 0 ω) =ᵐ[P] fun _ => Φ 1 * ∫ X, F 0 X ∂Λ := by
      filter_upwards [weight_zero_ae (η := η) hξ hd hv hl] with ω hω
      have hM : M 0 ω = 1 := by
        funext a
        simp only [M, massVector, massAt, hω, integral_const, probReal_univ, smul_eq_mul, one_mul, Pi.one_apply]
      have hPos : (1 : Fin k → ℝ) ∈ positiveOrthant k := fun _ => zero_lt_one
      simp only [E, killing, intervalIntegral.integral_same, mul_zero, Finset.sum_const_zero,
        neg_zero, Real.exp_zero, one_mul, X, V, hM, valueCoefficient_eq hPos, A, testAt, hω,
        Finset.prod_const_one, mul_one]
    unfold f
    rw [integral_congr_ae e, integral_const, probReal_univ, one_smul]
  -- Return from the measurable coefficients and path-tuple tests to the fixed statement.
  let Whole (t : ℝ) (ω : Ω) :=
    Φ (M t ω) * testAt η d v ξ t Λ (fun X => -B t X + tupleCovariance c t X * F t X) ω
    + ∑ a, fderiv ℝ Φ (M t ω) (Pi.single a 1) * crossAt η d v ξ t Λ (μ a) (F t) ω
    + (∑ a, ∑ b, iteratedFDeriv ℝ 2 Φ (M t ω) ![Pi.single a 1, Pi.single b 1] *
        pairAt η d v ξ t (μ a) (μ b) ω) / 2 * A t ω
    - Q t ω * (Φ (M t ω) * A t ω)
  have hpos (t : ℝ) (ht : t ∈ Icc 0 T) : ∀ᵐ ω ∂P, M t ω ∈ positiveOrthant k :=
    (coordinate_moment_family (η := η) (I := Unit) hξ hd hv hdl μ hT
      (s := fun _ => t) (t := fun _ => t) (fun _ => ht.1) (fun _ => le_rfl) (fun _ => ht.2)).1 ()
  have hTerminal : (fun ω => E T ω * X T ω) =ᵐ[P] fun ω => E T ω * Φ (M T ω) * A T ω := by
    filter_upwards [hpos T ⟨hT, le_rfl⟩] with ω hω
    simp only [X, V, valueCoefficient_eq hω, mul_assoc]
  have iTerminal := hEX.size.integrable_at (i := ⟨T, ⟨hT, le_rfl⟩⟩) ENNReal.one_ne_top
  let Good : Set (ℝ × Ω) := {p | p.1 ∈ Icc 0 T ∧ M p.1 p.2 ∈ positiveOrthant k ∧
    (∫⁻ X, ‖tupleWeight η d v ξ p.1 X p.2‖ₑ ∂Λ) < ⊤}
  let W (p : (ℝ × Ω) × (Fin n → Path)) := tupleWeight η d v ξ p.1.1 p.2 p.1.2
  have hmW : Measurable W :=
    measurable_tupleWeight hw measurable_fst.fst measurable_snd measurable_fst.snd
  have hGood : MeasurableSet Good :=
    (measurable_fst measurableSet_Icc).inter
      (((measurable_massVector μ hw) (isOpen_positiveOrthant k).measurableSet).inter
      (measurableSet_lt (Measurable.lintegral_prod_right' hmW.enorm) measurable_const))
  have hAE : ∀ᵐ p ∂R.prod P, p ∈ Good := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem hGood).2
    filter_upwards [ae_restrict_mem (μ := volume) (s := Icc 0 T) measurableSet_Icc] with t ht
    filter_upwards [hpos t ht, (integrable_tupleWeight_prod hξ hd hv hdl Λ ht.1).prod_left_ae]
      with ω h₁ h₂
    exact ⟨ht, h₁, h₂.hasFiniteIntegral⟩
  have hDrift : Function.uncurry L =ᵐ[R.prod P] (fun p => E p.1 p.2 * Whole p.1 p.2) := by
    filter_upwards [hAE] with p hp
    obtain ⟨t, ω⟩ := p
    have hpM : M t ω ∈ positiveOrthant k := hp.2.1
    have hiΛ : Integrable (fun X => tupleWeight η d v ξ t X ω) Λ := by
      have hm : Measurable (fun X => W ((t, ω), X)) := hmW.comp measurable_prodMk_left
      exact ⟨hm.aestronglyMeasurable, hp.2.2⟩
    have hμI (a : Fin k) : Integrable (fun X => weight η d v ξ (Icc 0 t) X ω) (μ a) := by
      by_contra hn
      exact (hpM a).ne' (integral_undef hn)
    have hmF₀ : Measurable (F t) := by
      change Measurable (Function.uncurry F ∘ Prod.mk t)
      exact hmF.comp measurable_prodMk_left
    have hmB₀ : Measurable (B t) := by
      change Measurable (Function.uncurry B ∘ Prod.mk t)
      exact hmB.comp measurable_prodMk_left
    have ht : t ∈ Icc 0 T := hp.1
    have hCross (a : Fin k) : testAt η d v ξ t (appendLaw Λ (μ a))
        (fun X => F t (Fin.init X) * appendCovariance c t (Fin.init X) (X (Fin.last n))) ω =
        crossAt η d v ξ t Λ (μ a) (F t) ω := by
      simp only [mul_comm (F t _)]
      exact cross_as_pathTest Λ (μ a) hmF₀ (fun X => (hB t ht X).1)
        hc.measurable hK hb hiΛ (hμI a)
    have hPair (a b : Fin k) : testAt η d v ξ t (pairLaw (μ a) (μ b))
        (fun X => c (X 0 t - X 1 t)) ω = pairAt η d v ξ t (μ a) (μ b) ω :=
      pair_as_pathTest (μ a) (μ b) hc.measurable hK' (hμI a) (hμI b)
    have hTest : testAt η d v ξ t Λ (fun X => F t X * tupleCovariance c t X) ω -
        testAt η d v ξ t Λ (B t) ω =
        testAt η d v ξ t Λ (fun X => -B t X + tupleCovariance c t X * F t X) ω := by
      have hm : Measurable (fun X => F t X * tupleCovariance c t X) :=
        hmF₀.mul (measurable_tupleCovariance hc.measurable measurable_const measurable_id)
      have hb₁ (X : Fin n → Path) : ‖F t X * tupleCovariance c t X‖ ≤ C * (n ^ 2 * K) := by
        obtain ⟨h₁, h₂⟩ := tupleCovariance_bounds hK hb t X
        rw [norm_mul, Real.norm_of_nonneg h₁]
        exact mul_le_mul (hB t ht X).1 h₂ h₁ hC
      rw [← test_sub hiΛ hm hmB₀ (fun X => (hb₁ X).trans (le_max_left _ _))
        (fun X => (hB t ht X).2.trans (le_max_right _ _))]
      congr 1
      funext X
      ring
    simp only [Function.uncurry, L, Lₙ, Lᵦ, Lₖ, Whole, runningNoiseDrift, X, A, V, M, c,
      hCross, hPair, valueCoefficient_eq hpM, gradientCoefficient_eq hpM, hessianCoefficient,
      massCoefficient_eq _ hpM]
    have h := hTest
    dsimp only [c] at h
    rw [← h]
    simp only [Finset.mul_sum, mul_add, mul_sub, mul_assoc]
    ring_nf
    simp_rw [Finset.mul_sum]
    simp only [mul_assoc, mul_comm, mul_left_comm]
    ac_rfl
  have heDrift := Measure.ae_ae_eq_curry_of_prod
    (μ := volume.restrict (Ioc 0 T)) (ν := P) (hDrift.filter_mono
      (ae_mono (Measure.prod_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) le_rfl)))
  have eFinal : (∫ r in (0 : ℝ)..T, g r) =
      ∫ r in (0 : ℝ)..T, ∫ ω, E r ω * Whole r ω ∂P := by
    simp only [intervalIntegral.integral_of_le hT]
    exact integral_congr_ae (heDrift.mono fun r hr => integral_congr_ae hr)
  change Integrable (fun ω => E T ω * Φ (M T ω) * A T ω) P ∧
    Integrable (fun p : ℝ × Ω => E p.1 p.2 * Whole p.1 p.2) (R.prod P) ∧ _
  refine ⟨iTerminal.congr hTerminal, iL.congr hDrift, ?_⟩
  change (∫ ω, E T ω * Φ (M T ω) * A T ω ∂P) =
    Φ 1 * (∫ X, F 0 X ∂Λ) + ∫ r in (0 : ℝ)..T, ∫ ω, E r ω * Whole r ω ∂P
  calc
    _ = f T := (integral_congr_ae hTerminal).symm
    _ = _ := hEq.trans (by rw [f₀, eFinal])

end KPZ.Foundations
