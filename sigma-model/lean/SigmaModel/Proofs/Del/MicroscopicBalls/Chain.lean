module

public import SigmaModel.Proofs.Del.MicroscopicBalls.Balls
import SigmaModel.Proofs.Join.PathCalculus.SphereArc
import Mathlib.Algebra.Order.Chebyshev

/-!
# Following a joining path by ball averages, for l.del.balls (P2:L3929–3944)

The pointwise estimate along one joining path, and the integrals of the two quantities in it:
the end terms and the fibre Dirichlet integral divided by the Boltzmann weight.
-/

public section

namespace SigmaModel.DelMicroscopicBalls

open Compact Del Grad MeasureTheory Set InnerProductGeometry
open scoped ENNReal

variable {R : ℕ} [NeZero R]

/-- The unnormalized density of the torus law. -/
@[expose] noncomputable def boltz (β : ℝ) (q : Spins R 3) : ℝ := Real.exp (-(β * energy q))

theorem boltz_pos (β : ℝ) (q : Spins R 3) : 0 < boltz β q := Real.exp_pos _

theorem continuous_boltz (β : ℝ) : Continuous (boltz (R := R) β) :=
  Real.continuous_exp.comp (continuous_const.mul continuous_energy).neg

theorem integrable_of_cont {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {F : X → ℝ} (hF : Continuous F) : Integrable F μ :=
  hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Integrals against the torus law are weighted uniform integrals. -/
theorem exists_integral_torusLaw (β : ℝ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ F : Spins R 3 → ℝ,
    ∫ q, F q ∂torusLaw β R R 3 = c * ∫ q, boltz β q * F q ∂productUnif (Site R R) 3 := by
  have hρ : (fun q : Spins R 3 => ENNReal.ofReal (Real.exp (-torusEnergy β q))) =
      fun q => ENNReal.ofReal (boltz β q) := by
    funext q
    rw [boltz, torusEnergy_eq]
  refine ⟨(((productUnif (Site R R) 3).withDensity
    (fun q => ENNReal.ofReal (boltz β q))) univ)⁻¹.toReal, ENNReal.toReal_nonneg, fun F => ?_⟩
  rw [torusLaw, hρ, SigmaModel.normalize, integral_smul_measure, smul_eq_mul,
    integral_withDensity_eq_integral_toReal_smul (continuous_boltz β).measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  congr 2
  funext q
  rw [ENNReal.toReal_ofReal (boltz_pos β q).le, smul_eq_mul]

variable (P : Finset (Site R R)) (g : Spins R 3 → ℝ) (β : ℝ)

/-- The Dirichlet integral over the fibre with the exterior of `e`. -/
@[expose] noncomputable def fibreEnergy (e : Spins R 3) : ℝ :=
  ∫ w, siteSum P g (att P w e) * boltz β (att P w e) ∂productUnif P 3

/-- The average over the ball about `v` in the fibre of `e`. -/
@[expose] noncomputable def fibreAvg (r : ℝ) (v : Config P 3) (e : Spins R 3) : ℝ :=
  avg (fun w => g (att P w e)) v r

/-- The difference of `g` and the average, on the configurations near the net point `a`. -/
@[expose] noncomputable def endTerm (r : ℝ) (a : Config P 3) : Spins R 3 → ℝ :=
  {q : Spins R 3 | dist (fun i : P => q i) a < r}.indicator
    fun q => (g q - fibreAvg P g r a q) ^ 2

/-- The fibre Dirichlet integral divided by the Boltzmann weight. -/
@[expose] noncomputable def weighted (q : Spins R 3) : ℝ :=
  (boltz β q)⁻¹ * fibreEnergy P g β q

theorem fibreEnergy_nonneg (e : Spins R 3) : 0 ≤ fibreEnergy P g β e :=
  integral_nonneg fun _ => mul_nonneg (siteSum_nonneg _ _ _) (boltz_pos _ _).le

theorem fibreEnergy_congr {e e' : Spins R 3} (h : agreesOff P e e') :
    fibreEnergy P g β e = fibreEnergy P g β e' := by
  simp only [fibreEnergy, att_congr P _ h]

omit [NeZero R] in
theorem fibreAvg_congr (r : ℝ) (v : Config P 3) {e e' : Spins R 3} (h : agreesOff P e e') :
    fibreAvg P g r v e = fibreAvg P g r v e' := by
  simp only [fibreAvg, att_congr P _ h]

omit [NeZero R] in
theorem endTerm_nonneg (r : ℝ) (a : Config P 3) (q : Spins R 3) : 0 ≤ endTerm P g r a q :=
  indicator_nonneg (fun _ _ => sq_nonneg _) q

theorem weighted_nonneg (q : Spins R 3) : 0 ≤ weighted P g β q :=
  mul_nonneg (inv_nonneg.2 (boltz_pos _ _).le) (fibreEnergy_nonneg _ _ _ _)

omit [NeZero R] in
private theorem measurableSet_near (r : ℝ) (a : Config P 3) :
    MeasurableSet {q : Spins R 3 | dist (fun i : P => q i) a < r} := by
  have hres : Continuous (fun (q : Spins R 3) (i : P) => q i) :=
    continuous_pi fun i => continuous_apply i.val
  exact (isOpen_lt (hres.dist continuous_const) continuous_const).measurableSet

variable {g}

theorem continuous_fibreEnergy (hg : Smooth g) : Continuous (fibreEnergy P g β) := by
  have h := continuous_parametric_integral_of_continuous (μ := productUnif P 3)
    (f := fun (e : Spins R 3) (w : Config P 3) =>
      siteSum P g (att P w e) * boltz β (att P w e))
    ((((hg.continuous_siteSum P).mul (continuous_boltz β)).comp
      ((continuous_att P).comp continuous_swap))) isCompact_univ
  simp only [Measure.restrict_univ] at h
  exact h

theorem continuous_weighted (hg : Smooth g) : Continuous (weighted P g β) :=
  ((continuous_boltz β).inv₀ fun q => (boltz_pos β q).ne').mul (continuous_fibreEnergy P β hg)

private theorem continuous_fibreAvg (hg : Smooth g) (r : ℝ) (v : Config P 3) :
    Continuous (fibreAvg P g r v) := by
  have hgc : Continuous g := hg.continuous
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hgc.continuousOn
  refine continuous_const.mul ?_
  refine continuous_of_dominated (bound := fun _ => M)
    (fun e => (hgc.comp ((continuous_att P).comp
      (continuous_id.prodMk continuous_const))).aestronglyMeasurable)
    (fun e => ae_of_all _ fun w => hM _ (mem_univ _)) (integrable_const M)
    (ae_of_all _ fun w => ?_)
  exact hgc.comp ((continuous_att P).comp (continuous_const.prodMk continuous_id))

theorem integrable_endTerm (hg : Smooth g) (r : ℝ) (a : Config P 3) (ν : Measure (Spins R 3))
    [IsFiniteMeasure ν] : Integrable (endTerm P g r a) ν :=
  (integrable_of_cont ((hg.continuous.sub (continuous_fibreAvg P hg r a)).pow 2)).indicator
    (measurableSet_near P r a)

theorem measurable_endTerm (hg : Smooth g) (r : ℝ) (a : Config P 3) :
    Measurable (endTerm P g r a) :=
  (((hg.continuous.sub (continuous_fibreAvg P hg r a)).pow 2).measurable).indicator
    (measurableSet_near P r a)

/-- The integral of the weighted fibre energy is the Dirichlet integral. -/
theorem integral_weighted_and_fibre (hg : Smooth g) {c : ℝ}
    (hlaw : ∀ F : Spins R 3 → ℝ,
      ∫ q, F q ∂torusLaw β R R 3 = c * ∫ q, boltz β q * F q ∂productUnif (Site R R) 3) :
    ∫ q, weighted P g β q ∂torusLaw β R R 3 = ∫ q, siteSum P g q ∂torusLaw β R R 3 ∧
      c * ∫ e, fibreEnergy P g β e ∂productUnif (Site R R) 3 =
        ∫ q, siteSum P g q ∂torusLaw β R R 3 := by
  have hD : c * ∫ e, fibreEnergy P g β e ∂productUnif (Site R R) 3 =
      ∫ q, siteSum P g q ∂torusLaw β R R 3 := by
    have h := (integral_att P (integrable_of_cont (μ := productUnif (Site R R) 3)
      ((hg.continuous_siteSum P).mul (continuous_boltz β)))).2
    rw [hlaw]
    refine congrArg (c * ·) (h.symm.trans ?_)
    exact integral_congr_ae (ae_of_all _ fun q => mul_comm _ _)
  refine ⟨?_, hD⟩
  rw [hlaw, ← hD]
  refine congrArg (c * ·) (integral_congr_ae (ae_of_all _ fun q => ?_))
  change boltz β q * ((boltz β q)⁻¹ * _) = _
  rw [← mul_assoc, mul_inv_cancel₀ (boltz_pos β q).ne', one_mul]

variable {eps r : ℝ}

/-- The Boltzmann weight varies little over a small ball of the fibre. -/
theorem boltz_le (hβ : 0 ≤ β) (hsmall : 96 * P.card * r ≤ eps) (e : Spins R 3)
    (w v : Config P 3) (hwv : dist w v ≤ 6 * r) :
    boltz β (att P w e) ≤ Real.exp (β * eps) * boltz β (att P v e) := by
  have h := abs_energy_sub_le P (att_agrees P w v e) ((dist_att_le P w v e).trans hwv)
  have h' : 16 * P.card * (6 * r) ≤ eps := by linarith
  have h'' := mul_le_mul_of_nonneg_left (abs_le.1 (h.trans h')).1 hβ
  unfold boltz
  rw [← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith)

private theorem setIntegral_siteSum_le (hg : Smooth g) (hβ : 0 ≤ β)
    (hsmall : 96 * P.card * r ≤ eps) (e : Spins R 3) (v : Config P 3) {s : ℝ}
    (hs : s ≤ 6 * r) :
    ∫ w in Metric.ball v s, siteSum P g (att P w e) ∂productUnif P 3 ≤
      Real.exp (β * eps) * (boltz β (att P v e))⁻¹ * fibreEnergy P g β e := by
  have hatt : Continuous (fun w : Config P 3 => att P w e) :=
    (continuous_att P).comp (continuous_id.prodMk continuous_const)
  have hSc := hg.continuous_siteSum P
  have hi : Integrable (fun w => siteSum P g (att P w e) * boltz β (att P w e))
      (productUnif P 3) := integrable_of_cont ((hSc.mul (continuous_boltz β)).comp hatt)
  have hC : 0 ≤ Real.exp (β * eps) * (boltz β (att P v e))⁻¹ :=
    mul_nonneg (Real.exp_nonneg _) (inv_nonneg.2 (boltz_pos _ _).le)
  refine le_trans (b := ∫ w in Metric.ball v s, Real.exp (β * eps) * (boltz β (att P v e))⁻¹ *
    (siteSum P g (att P w e) * boltz β (att P w e)) ∂productUnif P 3) ?_ ?_
  · refine setIntegral_mono_on (integrable_of_cont (hSc.comp hatt)).integrableOn
      (hi.const_mul _).integrableOn measurableSet_ball fun w hw => ?_
    have h := boltz_le P β hβ hsmall e v w (by
      rw [dist_comm]
      exact (Metric.mem_ball.1 hw).le.trans hs)
    have h1 : 1 ≤ Real.exp (β * eps) * (boltz β (att P v e))⁻¹ * boltz β (att P w e) := by
      rw [mul_right_comm, ← div_eq_mul_inv, one_le_div (boltz_pos _ _)]
      exact h
    refine (le_mul_of_one_le_left (siteSum_nonneg P g (att P w e)) h1).trans_eq ?_
    ring
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (setIntegral_le_integral hi
      (ae_of_all _ fun w => mul_nonneg (siteSum_nonneg _ _ _) (boltz_pos _ _).le)) hC

/-- On each fibre the weighted end term is bounded by the fibre Dirichlet integral. -/
private theorem fibre_endTerm_le (hg : Smooth g) (hβ : 0 ≤ β) (hr : 0 < r)
    (hsmall : 96 * P.card * r ≤ eps) {A : ℝ} (hA : 0 ≤ A) (e : Spins R 3) (a : Config P 3)
    (hest : ∫ w in Metric.ball a r, (g (att P w e) - fibreAvg P g r a e) ^ 2 ∂productUnif P 3 ≤
      A * ∫ w in Metric.ball a (3 * r), siteSum P g (att P w e) ∂productUnif P 3) :
    ∫ w, boltz β (att P w e) * endTerm P g r a (att P w e) ∂productUnif P 3 ≤
      Real.exp (2 * eps * β) * A * fibreEnergy P g β e := by
  have hatt : Continuous (fun w : Config P 3 => att P w e) :=
    (continuous_att P).comp (continuous_id.prodMk continuous_const)
  have hgc := hg.continuous
  have he : (fun w => boltz β (att P w e) * endTerm P g r a (att P w e)) =
      (Metric.ball a r).indicator
        (fun w => boltz β (att P w e) * (g (att P w e) - fibreAvg P g r a e) ^ 2) := by
    funext w
    have h1 : fibreAvg P g r a (att P w e) = fibreAvg P g r a e :=
      fibreAvg_congr _ _ _ _ (att_agrees_left P w e)
    have h2 : att P w e ∈ {q : Spins R 3 | dist (fun i : P => q i) a < r} ↔
        w ∈ Metric.ball a r := by
      rw [mem_ofPred_eq, att_restrict, Metric.mem_ball]
    unfold endTerm
    by_cases hw : w ∈ Metric.ball a r
    · rw [indicator_of_mem (h2.2 hw), indicator_of_mem hw, h1]
    · rw [indicator_of_notMem (mt h2.1 hw), indicator_of_notMem hw, mul_zero]
  rw [he, integral_indicator measurableSet_ball]
  have hsq : Continuous (fun w => (g (att P w e) - fibreAvg P g r a e) ^ 2) :=
    ((hgc.comp hatt).sub continuous_const).pow 2
  have hbound : ∫ w in Metric.ball a r, boltz β (att P w e) *
        (g (att P w e) - fibreAvg P g r a e) ^ 2 ∂productUnif P 3 ≤
      Real.exp (β * eps) * boltz β (att P a e) *
        ∫ w in Metric.ball a r, (g (att P w e) - fibreAvg P g r a e) ^ 2 ∂productUnif P 3 := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on
      (integrable_of_cont (((continuous_boltz β).comp hatt).mul hsq)).integrableOn
      (integrable_of_cont (continuous_const.mul hsq)).integrableOn
      measurableSet_ball fun w hw => ?_
    refine mul_le_mul_of_nonneg_right (boltz_le P β hβ hsmall e w a ?_) (sq_nonneg _)
    exact (Metric.mem_ball.1 hw).le.trans (by linarith)
  have hw := setIntegral_siteSum_le P β hg hβ hsmall e a (s := 3 * r) (by linarith)
  have hfac : 0 ≤ Real.exp (β * eps) * boltz β (att P a e) :=
    mul_nonneg (Real.exp_nonneg _) (boltz_pos _ _).le
  refine hbound.trans ((mul_le_mul_of_nonneg_left
    (hest.trans (mul_le_mul_of_nonneg_left hw hA)) hfac).trans_eq ?_)
  have h2 : Real.exp (2 * eps * β) = Real.exp (β * eps) * Real.exp (β * eps) := by
    rw [← Real.exp_add]
    ring_nf
  have h3 := (boltz_pos β (att P a e)).ne'
  rw [h2]
  field_simp

/-- The integral of one end term. -/
theorem integral_endTerm_le (hg : Smooth g) (hβ : 0 ≤ β) (hr : 0 < r)
    (hsmall : 96 * P.card * r ≤ eps) {A : ℝ} (hA : 0 ≤ A) (a : Config P 3)
    (hest : ∀ e, ∫ w in Metric.ball a r,
        (g (att P w e) - fibreAvg P g r a e) ^ 2 ∂productUnif P 3 ≤
      A * ∫ w in Metric.ball a (3 * r), siteSum P g (att P w e) ∂productUnif P 3) :
    ∫ q, endTerm P g r a q ∂torusLaw β R R 3 ≤
      Real.exp (2 * eps * β) * A * ∫ q, siteSum P g q ∂torusLaw β R R 3 := by
  obtain ⟨c, hc, hlaw⟩ := exists_integral_torusLaw (R := R) β
  have hD := (integral_weighted_and_fibre P β hg hlaw).2
  have hi : Integrable (fun q => boltz β q * endTerm P g r a q) (productUnif (Site R R) 3) := by
    have he : (fun q => boltz β q * endTerm P g r a q) =
        {q : Spins R 3 | dist (fun i : P => q i) a < r}.indicator
          (fun q => boltz β q * (g q - fibreAvg P g r a q) ^ 2) := by
      funext q
      simp only [endTerm, indicator_apply, mul_ite, mul_zero]
    rw [he]
    exact (integrable_of_cont ((continuous_boltz β).mul
      ((hg.continuous.sub (continuous_fibreAvg P hg r a)).pow 2))).indicator
      (measurableSet_near P r a)
  obtain ⟨hi', heq⟩ := integral_att P hi
  rw [hlaw, heq, ← hD]
  refine (mul_le_mul_of_nonneg_left (integral_mono hi'
    ((integrable_of_cont (continuous_fibreEnergy P β hg)).const_mul _)
    (fun e => fibre_endTerm_le P β hg hβ hr hsmall hA e a (hest e))) hc).trans_eq ?_
  rw [integral_const_mul]
  ring

/-- The pointwise estimate along one joining path. -/
theorem sq_sub_le_of_joinPath (hg : Smooth g) (hβ : 0 ≤ β) (hr : 0 < r)
    (hsmall : 96 * P.card * r ≤ eps) {A : ℝ} (hA : 0 ≤ A)
    (hest : ∀ (e : Spins R 3) (v v' : Config P 3), dist v v' ≤ r →
      (fibreAvg P g r v e - fibreAvg P g r v' e) ^ 2 ≤
        A * ∫ w in Metric.ball v (6 * r), siteSum P g (att P w e) ∂productUnif P 3)
    {length : ℝ} (hlength : 0 ≤ length) {K : ℕ} (hK : 0 < K) (hstep : length / K ≤ r)
    (net : Finset (Config P 3)) (hnet : ∀ p : Config P 3, ∃ a ∈ net, dist p a < r)
    {z₁ z₂ : Spins R 3}
    (hz : JoinPath Finset.univ P z₁ z₂ length (max (energy z₁) (energy z₂) + 4 * eps)) :
    (g z₁ - g z₂) ^ 2 ≤ (K + 4) *
      (((∑ a ∈ net, endTerm P g r a z₁) +
          (K + 2) * A * Real.exp (5 * eps * β) * weighted P g β z₁) +
        ((∑ a ∈ net, endTerm P g r a z₂) +
          (K + 2) * A * Real.exp (5 * eps * β) * weighted P g β z₂)) := by
  obtain ⟨-, v, v0, v1, hfix, hang, hen⟩ := hz
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  set M := max (energy z₁) (energy z₂) with hM
  set t : ℕ → ℝ := fun k => k * (length / K) with ht
  set p : ℕ → Config P 3 := fun k i => v (t k) i with hp
  set m : Config P 3 → ℝ := fun u => fibreAvg P g r u z₁ with hm
  have htK : t K = length := mul_div_cancel₀ _ hK0.ne'
  have htI : ∀ k ≤ K, t k ∈ Icc 0 length := by
    intro k hk
    refine ⟨mul_nonneg (Nat.cast_nonneg _) (div_nonneg hlength hK0.le), ?_⟩
    refine (mul_le_mul_of_nonneg_right (by exact_mod_cast hk)
      (div_nonneg hlength hK0.le)).trans_eq htK
  have h12 : agreesOff P z₁ z₂ := by
    intro x hx
    rw [← v1, hfix length ⟨hlength, le_rfl⟩ x hx]
  have hpatt : ∀ k ≤ K, att P (p k) z₁ = v (t k) := fun k hk =>
    att_of_agreesOff P (hfix (t k) (htI k hk))
  have hp0 : p 0 = fun i : P => z₁ i := by
    funext i
    simp [hp, ht, v0]
  have hpK : p K = fun i : P => z₂ i := by
    funext i
    simp only [hp, htK, v1]
  have hdist : ∀ k < K, dist (p k) (p (k + 1)) ≤ r := by
    intro k hk
    refine (dist_pi_le_iff hr.le).2 fun i => ?_
    have h1 := hang (t k) (htI k hk.le) (t (k + 1)) (htI (k + 1) hk) i.val
    have h2 : |t k - t (k + 1)| = length / K := by
      have : t k - t (k + 1) = -(length / K) := by
        simp only [ht, Nat.cast_add, Nat.cast_one]
        ring
      rw [this, abs_neg, abs_of_nonneg (div_nonneg hlength hK0.le)]
    change dist (v (t k) i.val : Amb 3) (v (t (k + 1)) i.val : Amb 3) ≤ r
    rw [dist_eq_norm]
    exact ((JoinPathCalculus.unit_chord_le_angle (by simp) (by simp)).trans h1).trans
      (h2.trans_le hstep)
  obtain ⟨a, ha, haz⟩ := hnet (p 0)
  obtain ⟨b, hb, hbz⟩ := hnet (p K)
  set E := A * Real.exp (β * (M + 5 * eps)) * fibreEnergy P g β z₁ with hE
  have hpair : ∀ k ≤ K, ∀ u : Config P 3, dist (p k) u ≤ r → (m (p k) - m u) ^ 2 ≤ E := by
    intro k hk u hu
    refine (hest z₁ (p k) u hu).trans ?_
    refine (mul_le_mul_of_nonneg_left
      (setIntegral_siteSum_le P β hg hβ hsmall z₁ (p k) le_rfl) hA).trans ?_
    have hbk : (boltz β (att P (p k) z₁))⁻¹ ≤ Real.exp (β * (M + 4 * eps)) := by
      rw [hpatt k hk, boltz, ← Real.exp_neg, neg_neg]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hen _ (htI k hk)) hβ)
    have h5 : Real.exp (β * eps) * Real.exp (β * (M + 4 * eps)) =
        Real.exp (β * (M + 5 * eps)) := by
      rw [← Real.exp_add]
      ring_nf
    rw [hE, mul_assoc A, ← h5]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hbk (Real.exp_nonneg _)) (fibreEnergy_nonneg _ _ _ _)) hA
  have hEW : (K + 2 : ℝ) * E ≤
      (K + 2) * A * Real.exp (5 * eps * β) * weighted P g β z₁ +
        (K + 2) * A * Real.exp (5 * eps * β) * weighted P g β z₂ := by
    have hinv : ∀ q : Spins R 3, (boltz β q)⁻¹ = Real.exp (β * energy q) := fun q => by
      rw [boltz, ← Real.exp_neg, neg_neg]
    have hmax : Real.exp (β * M) * fibreEnergy P g β z₁ ≤
        weighted P g β z₁ + weighted P g β z₂ := by
      rw [weighted, weighted, ← fibreEnergy_congr P g β h12, hinv, hinv, ← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ (fibreEnergy_nonneg _ _ _ _)
      rcases max_choice (energy z₁) (energy z₂) with h | h <;> rw [hM, h]
      · exact le_add_of_nonneg_right (Real.exp_nonneg _)
      · exact le_add_of_nonneg_left (Real.exp_nonneg _)
    have h5 : Real.exp (β * (M + 5 * eps)) =
        Real.exp (5 * eps * β) * Real.exp (β * M) := by
      rw [← Real.exp_add]
      ring_nf
    have h := mul_le_mul_of_nonneg_left hmax
      (show 0 ≤ (K + 2 : ℝ) * A * Real.exp (5 * eps * β) by positivity)
    rw [mul_add] at h
    refine le_trans (le_of_eq ?_) h
    rw [hE, h5]
    ring
  -- the chain of averages
  set u : Fin 4 → ℝ := ![g z₁ - m a, m a - m (p 0), m (p K) - m b, m b - g z₂] with hu
  set d : Fin K → ℝ := fun k => m (p k) - m (p (k + 1)) with hd
  have hsum : g z₁ - g z₂ = ∑ i, Sum.elim u d i := by
    have h : ∑ k, d k = m (p 0) - m (p K) := by
      rw [hd, Fin.sum_univ_eq_sum_range (fun k => m (p k) - m (p (k + 1)))]
      exact Finset.sum_range_sub' (fun k => m (p k)) K
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, h, Fin.sum_univ_four, hu, Matrix.cons_val]
    ring
  have hcs : (g z₁ - g z₂) ^ 2 ≤ (K + 4) * (∑ i, u i ^ 2 + ∑ k, d k ^ 2) := by
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := Sum.elim u d)
    rw [← hsum, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
      Fintype.sum_sum_type] at h
    simpa only [Sum.elim_inl, Sum.elim_inr, Nat.cast_add, Nat.cast_ofNat,
      add_comm (4 : ℝ)] using h
  have hu0 : u 0 ^ 2 ≤ ∑ a ∈ net, endTerm P g r a z₁ := by
    refine le_trans (le_of_eq ?_)
      (Finset.single_le_sum (fun a _ => endTerm_nonneg P g r a z₁) ha)
    rw [hp0] at haz
    rw [endTerm, indicator_of_mem (by exact haz)]
    rfl
  have hu3 : u 3 ^ 2 ≤ ∑ a ∈ net, endTerm P g r a z₂ := by
    refine le_trans (le_of_eq ?_)
      (Finset.single_le_sum (fun a _ => endTerm_nonneg P g r a z₂) hb)
    rw [hpK] at hbz
    rw [endTerm, indicator_of_mem (by exact hbz), ← fibreAvg_congr P g r b h12]
    change (m b - g z₂) ^ 2 = (g z₂ - m b) ^ 2
    ring
  have hu1 : u 1 ^ 2 ≤ E := by
    have h := hpair 0 (Nat.zero_le _) a haz.le
    have he : u 1 ^ 2 = (m (p 0) - m a) ^ 2 := by
      change (m a - m (p 0)) ^ 2 = _
      ring
    exact he.trans_le h
  have hu2 : u 2 ^ 2 ≤ E := hpair K le_rfl b hbz.le
  have hds : ∑ k, d k ^ 2 ≤ K * E := by
    refine (Finset.sum_le_sum (g := fun _ => E) fun k _ => ?_).trans_eq (by simp)
    exact hpair k k.isLt.le _ (hdist k k.isLt)
  refine hcs.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [Fin.sum_univ_four]
  linarith

end SigmaModel.DelMicroscopicBalls
