module

public import Phi44Eps.Statements.S1314.GrowthRate
public import Phi44Eps.Statements.S1314.ResponseSources
import Phi44Eps.Proofs.S1314.Exits.Main
import Phi44Eps.Proofs.S1314.MassDerivative.Start
import Phi44Eps.Proofs.S1314.SpecificHeat.Gronwall
import Phi44Eps.Proofs.S1314.SpecificHeat.HeatIntegral
import Phi44Eps.Proofs.S1314.SpecificHeat.Pressure
import Phi44Eps.Proofs.S1314.SpecificHeat.RateBounds
import Phi44Eps.Proofs.S1314.SpecificHeat.RateIntegral
import Phi44Eps.Proofs.S1314.SpecificHeat.Start
import Phi44Eps.Proofs.S1314.SpecificHeat.TorusData
import Phi44Eps.Proofs.S1314.SpecificHeat.Variance
import Phi44Eps.Proofs.S15.Poincare.Mixture
import Phi44Eps.Proofs.S15.Poincare.Scales
import Phi44Eps.Proofs.S18A.ToIsing.ShortLength

/-!
# The specific heat

Paper `paper/phi44eps.tex`, Proposition 14.5 (p.therm.heat, lines 5314–5422): for `0 < t ≤ t₀` the second derivative of the pressure in the mass at `λ_t` is between two multiples of `∫_{R_*}^{R_t} R^{-3} θ_R² dR/R`.

* `torus_facts`: on a torus the variance of the energy is the conditional variance at `R_*` and the integral of the rates, and by Gronwall's lemma the lengths beyond `R_t` contribute a bounded factor.
* `specificHeatBounds_of`: the target, from the four statements on the functionals with sources.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace SpecificHeat

/-- The variance per volume on the torus of side `n + 1`. -/
private noncomputable def vol (n : ℕ) : ℝ := (((n + 1 : ℕ) : ℝ) ^ 3)⁻¹

private theorem vol_pos (n : ℕ) : 0 < vol n := by unfold vol; positivity

private theorem torus_facts {ε : ℝ} {g : ℝ≥0∞} {lam : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 5) (hg : IsFerroParam g (-lam)) (n : ℕ) {r T : ℝ} (hr : 0 < r) (hrT : r < T) :
    let E := energy (n + 1) ε g lam
    let V := vol n * Var[E; torusCutLawTop (n + 1) ε g lam ⊤ 0]
    let I := vol n * meanCondCov (n + 1) ε g lam r ⊤ 0 E E
    IntegrableOn (torusRate ε g lam n) (Ioo r T) ∧ ∫ R in Ioo r T, torusRate ε g lam n R ≤ V ∧
      V ≤ Real.exp ((∑ x, twoPoint (torusCutLawTop (n + 1) ε g lam ⊤ 0) x) * cutMass ε T) * (I + ∫ R in Ioo r T, torusRate ε g lam n R) := by
  intro E V I
  have hε' : ε ∈ Icc (0 : ℝ) (1 / 5) := ⟨hε.le, hε1⟩
  have hT : 0 < T := hr.trans hrT
  have hE : Measurable E := (continuous_energy ε g lam).measurable
  have hc : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ 3 := by positivity
  have hL : MemLp E 2 (torusCutLawTop (n + 1) ε g lam ⊤ 0) := memLp_of_growth hε' hg ENNReal.zero_lt_top 0 (continuous_energy ε g lam) (growth_energy ε g lam)
  have hrate (t : ℝ) : vol n * (alphaExp ε * cutMass ε t / t * (((n + 1 : ℕ) : ℝ) ^ 3 * ∫ k, rowCov (n + 1) ε g lam E t k ^ 2 ∂torusObsLaw (n + 1) ε g lam t ⊤ 0)) = torusRate ε g lam n t := by
    rw [torusRate, meanSq, vol]
    change _ = alphaExp ε * cutMass ε t / t * ∫ k, rowCov (n + 1) ε g lam E t k ^ 2 ∂torusObsLaw (n + 1) ε g lam t ⊤ 0
    rw [mul_left_comm, inv_mul_cancel_left₀ hc.ne']
  have key {s : ℝ} (hs : 0 < s) : IntegrableOn (torusRate ε g lam n) (Ici s) ∧ V = vol n * meanCondCov (n + 1) ε g lam s ⊤ 0 E E + ∫ R in Ici s, torusRate ε g lam n R := by
    obtain ⟨-, a2, a3⟩ := variance_top hε' hg (continuous_energy ε g lam) (growth_energy ε g lam) (fun a φ => energy_translate (N := n + 1) ε g lam a φ) hs
    refine ⟨(a2.const_mul (vol n)).congr (ae_of_all _ hrate), ?_⟩
    change vol n * Var[E; torusCutLawTop (n + 1) ε g lam ⊤ 0] = _
    rw [a3, mul_add, ← integral_const_mul]
    exact congrArg _ (integral_congr_ae (ae_of_all _ hrate))
  obtain ⟨k1, k2⟩ := key hr
  obtain ⟨k3, k4⟩ := key hT
  have hsplit : ∫ R in Ici r, torusRate ε g lam n R = (∫ R in Ioo r T, torusRate ε g lam n R) + ∫ R in Ici T, torusRate ε g lam n R := by
    have hdisj : Disjoint (Ico r T) (Ici T) := disjoint_left.2 fun R h1 h2 => absurd h1.2 (not_lt.2 h2)
    rw [← Ico_union_Ici_eq_Ici hrT.le, setIntegral_union hdisj measurableSet_Ici (k1.mono_set Ico_subset_Ici_self) k3, integral_Ico_eq_integral_Ioo]
  have hrate0 : 0 ≤ ∫ R in Ici T, torusRate ε g lam n R := by
    refine setIntegral_nonneg measurableSet_Ici fun R hR => ?_
    have hR0 : 0 < R := hT.trans_le hR
    exact mul_nonneg (div_nonneg (mul_nonneg (by rw [alphaExp]; linarith) (Poincare.cutMass_pos hε1 hR0).le) hR0.le) (meanSq_nonneg ε g lam R n)
  have hI0 {s : ℝ} : 0 ≤ vol n * meanCondCov (n + 1) ε g lam s ⊤ 0 E E := mul_nonneg (vol_pos n).le (Poincare.meanCondCov_nonneg hE)
  have hmid : vol n * meanCondCov (n + 1) ε g lam T ⊤ 0 E E = I + ∫ R in Ioo r T, torusRate ε g lam n R := by
    change _ = vol n * meanCondCov (n + 1) ε g lam r ⊤ 0 E E + _
    linarith
  refine ⟨k1.mono_set fun R hR => hR.1.le, ?_, ?_⟩
  · have := hI0 (s := r)
    linarith
  · rw [← hmid]
    calc V ≤ vol n * (Real.exp ((∑ x, twoPoint (torusCutLawTop (n + 1) ε g lam ⊤ 0) x) * cutMass ε T) * meanCondCov (n + 1) ε g lam T ⊤ 0 E E) :=
          mul_le_mul_of_nonneg_left (variance_top_le hε' hg hE hL hε hT).2 (vol_pos n).le
      _ = _ := by ring

private theorem torusRate_nonneg {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) (g : ℝ≥0∞) (lam : ℝ) (n : ℕ) {R : ℝ} (hR : 0 < R) : 0 ≤ torusRate ε g lam n R :=
  mul_nonneg (div_nonneg (mul_nonneg (by rw [alphaExp]; linarith) (Poincare.cutMass_pos hε1 hR).le) hR.le) (meanSq_nonneg ε g lam R n)

private theorem torusRate_le {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) {g : ℝ≥0∞} {lam : ℝ} {n : ℕ} {R B : ℝ} (hR : 1 ≤ R) (h : meanSq ε g lam R n ≤ B) : torusRate ε g lam n R ≤ 2 * B := by
  have hR0 : 0 < R := by linarith
  have hd0 := (Poincare.cutMass_pos hε1 hR0).le
  have hα : 3 / 2 ≤ alphaExp ε ∧ alphaExp ε ≤ 2 := by rw [alphaExp]; constructor <;> linarith
  have hd1 : cutMass ε R ≤ 1 := (ToIsing.cutMass_le ⟨hε, hε1⟩ hR0).trans (Real.rpow_le_one_of_one_le_of_nonpos hR (by linarith))
  have h1 : alphaExp ε * cutMass ε R / R ≤ 2 := by
    rw [div_le_iff₀ hR0]
    nlinarith
  exact mul_le_mul h1 h (meanSq_nonneg ε g lam R n) (by norm_num)

/-- The exponent in Gronwall's lemma at the exit length. -/
private theorem exponent_le {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) {g : ℝ≥0∞} {lam T C σ : ℝ} (hT : 1 ≤ T) (hχ : (susceptibility ε g lam 0).toReal ≤ C * T ^ alphaExp ε)
    (hσ : σ ≤ (chiTop ε g lam ⊤).toReal + 1) : σ * cutMass ε T ≤ |C| + 1 := by
  have hT0 : 0 < T := by linarith
  have hd0 := (Poincare.cutMass_pos hε.2 hT0).le
  have hd := ToIsing.cutMass_le hε hT0
  have hα : 0 < alphaExp ε := by rw [alphaExp]; linarith [hε.1]
  have hd1 : cutMass ε T ≤ 1 := hd.trans (Real.rpow_le_one_of_one_le_of_nonpos hT (by linarith))
  have hpp : T ^ alphaExp ε * T ^ (-alphaExp ε) = 1 := by rw [← Real.rpow_add hT0, add_neg_cancel, Real.rpow_zero]
  have hp0 : 0 ≤ T ^ alphaExp ε := Real.rpow_nonneg hT0.le _
  have e5 : chiTop ε g lam ⊤ = susceptibility ε g lam 0 := by rw [chiTop, cutKernelTop, ite_eq_left rfl]
  rw [e5] at hσ
  have hχ3 := hχ.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hp0)
  calc σ * cutMass ε T ≤ (|C| * T ^ alphaExp ε + 1) * cutMass ε T := mul_le_mul_of_nonneg_right (hσ.trans (by linarith)) hd0
    _ = |C| * (T ^ alphaExp ε * cutMass ε T) + cutMass ε T := by ring
    _ ≤ |C| * 1 + 1 := add_le_add (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hd hp0).trans_eq hpp) (abs_nonneg _)) hd1
    _ = |C| + 1 := by ring

end SpecificHeat

open SpecificHeat in
/-- **Proposition 14.5, The specific heat** (`Phi44Eps.SpecificHeatBounds.Stmt`; p.therm.heat, line 5314), from the statements on the functionals with sources. -/
theorem specificHeatBounds_of (h1 : Phi44Eps.LossOfMemory.Stmt) (h2 : Phi44Eps.SourceFunctionals.Stmt) (h3 : Phi44Eps.MassJetAtStart.Stmt) (h4 : Phi44Eps.ResponseAtSources.Stmt) :
    Phi44Eps.SpecificHeatBounds.Stmt := by
  obtain ⟨_, _, _, _, HM⟩ := exists_meanSq
  filter_upwards [exists_rates h1 h2 h3 h4, exists_heat_integral, nearCriticalExitLength, nearCriticalExitTiming, nearCriticalExitObservables] with Cw k1 k2 k3 k4 k5
  refine ((((k1.and k2).and (k3.and k4)).and k5).and (forStaticConstants_bounds Cw (δ₀ := 1 / 10) (by norm_num) (G := fun _ => 1) (fun _ _ => one_pos) fun _ _ => 2)).mono ?_
  intro K _ ⟨⟨⟨⟨⟨A, hA, ε₁, hε₁, H1⟩, _, ε₂, hε₂, H2⟩, ⟨t₃, ht₃, ε₃, hε₃, H3⟩, t₄, ht₄, c₄, hc₄, _, ε₄, hε₄, H4⟩, t₅, ht₅, _, _, C₅, ε₅, hε₅, H5⟩, ⟨hδ, hδ'⟩, _, hR2⟩
  have hR0 : 0 < K.Rstar := by linarith
  refine ⟨min (1 / 10) (min (min ε₁ ε₂) (min (min ε₃ ε₄) ε₅)), by positivity, fun g hg => ?_⟩
  obtain ⟨a, ha, Cg, hCg, H1⟩ := H1 g hg
  obtain ⟨B, hB, HB⟩ := exists_start (R₀ := K.Rstar) (by linarith) hg
  set x := Cg * K.Rstar with hx
  have hxR : K.Rstar ≤ x := by nlinarith
  have hx0 : 0 < x := by linarith
  obtain ⟨b, hb, U, hU, H2⟩ := H2 x hxR
  -- the side condition `2 C_g R_* ≤ R_t`
  obtain ⟨t₆, ht₆, H6⟩ : ∃ t₆ > (0 : ℝ), ∀ t : ℝ, 0 < t → t ≤ t₆ → 2 * x ≤ c₄ * t ^ (-(1 / 2 : ℝ)) := by
    refine ⟨(c₄ / (2 * x)) ^ 2, by positivity, fun t ht ht' => ?_⟩
    have e1 : √t ≤ c₄ / (2 * x) := (Real.sqrt_le_sqrt ht').trans_eq (Real.sqrt_sq (by positivity))
    rw [Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv, le_div_iff₀ (Real.sqrt_pos.2 ht)]
    rw [le_div_iff₀ (by positivity)] at e1
    linarith
  set X := Real.exp (|C₅| + 1) with hX
  have hX0 : 0 < X := Real.exp_pos _
  set C := max (X * ((B + 1) / b + A)) (a⁻¹ * (U / b + 1)) with hC
  have hC0 : 0 < C := lt_max_of_lt_left (by positivity)
  refine ⟨min (min t₃ t₄) (min t₅ t₆), by positivity, C, hC0, fun ε hε hε' t ht ht' lam Rt hlam hRt => ?_⟩
  simp only [lt_min_iff] at hε'
  obtain ⟨hε1, ⟨hε2, hε3⟩, ⟨hε4, hε5⟩, hε6⟩ := hε'
  simp only [le_min_iff] at ht'
  obtain ⟨⟨ht1, ht2⟩, ht3, ht4⟩ := ht'
  have hε8 : ε ∈ Icc (0 : ℝ) (1 / 5) := ⟨hε.le, by linarith⟩
  have habs : |t| = t := abs_of_pos ht
  obtain ⟨-, hlt, -, hweak⟩ := H3 ε hε hε4 g hg t ht.ne' (by rwa [habs])
  obtain ⟨hlen, -⟩ := H4 ε hε hε5 g hg t ht.ne' (by rwa [habs]) Rt hRt
  obtain ⟨hχ1, -, hχ2⟩ := (H5 ε hε hε6 g hg t ht.ne' (by rwa [habs]) Rt hRt).1 ht
  have hw := hweak t right_mem_uIcc
  rw [← hRt] at hlt hw
  rw [← hlam] at hw hχ1 hχ2
  rw [habs] at hlen
  have hxT : 2 * x ≤ Rt := (H6 t ht ht4).trans hlen
  have hT0 : 0 < Rt := hR0.trans hlt
  have hcrit : criticalMass ε g < lam := by
    rw [hlam, nearCriticalMass]
    have : 0 < (open Classical in if g = ⊤ then (1 : ℝ) else 1 + g.toReal) := by split_ifs <;> positivity
    nlinarith [mul_pos this ht]
  have hy : |runningMass ε g lam K.Rstar - 1| ≤ 1 / 10 := (hw K.Rstar ⟨le_rfl, hlt.le⟩).mass.trans hδ'
  have hgp : IsFerroParam g (-lam) := ⟨hg, fun h => by
    subst h
    exact neg_pos.2 (MassDerivative.neg_of_strip (by norm_num) hy)⟩
  obtain ⟨p1, p2, hχ, p4⟩ := tendsto_variance_specificHeat hε8 hgp hcrit
  obtain ⟨q1, q2, q3⟩ := H2 ε hε hε3 g lam hgp Rt hxT hw
  have hII : IntervalIntegrable (heatRate ε g lam K.Rstar) volume K.Rstar Rt := (q1.mono (by rw [uIcc_of_le hlt.le])).intervalIntegrable
  have hIoo : ∫ R in K.Rstar..Rt, heatRate ε g lam K.Rstar R = ∫ R in Ioo K.Rstar Rt, heatRate ε g lam K.Rstar R := by rw [intervalIntegral.integral_of_le hlt.le, integral_Ioc_eq_integral_Ioo]
  refine ⟨p1, p2, hII, ?_⟩
  change C⁻¹ * ∫ R in K.Rstar..Rt, heatRate ε g lam K.Rstar R ≤ _ ∧ _ ≤ C * ∫ R in K.Rstar..Rt, heatRate ε g lam K.Rstar R
  rw [hIoo]
  set W := ∫ R in Ioo K.Rstar Rt, heatRate ε g lam K.Rstar R with hW
  set J := ∫ R in Ioo x Rt, heatRate ε g lam K.Rstar R with hJ
  set S := specificHeat ε g lam with hS
  have hwI : IntegrableOn (heatRate ε g lam K.Rstar) (Ioo K.Rstar Rt) := q1.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hw0 (R : ℝ) (hR : 0 < R) : 0 ≤ heatRate ε g lam K.Rstar R := div_nonneg (mul_nonneg (Real.rpow_nonneg hR.le _) (sq_nonneg _)) hR.le
  have hsub : Ioo x Rt ⊆ Ioo K.Rstar Rt := Ioo_subset_Ioo_left hxR
  have hJW : J ≤ W := setIntegral_mono_set hwI ((ae_restrict_mem measurableSet_Ioo).mono fun R hR => hw0 R (hR0.trans hR.1)) hsub.eventuallyLE
  have hTF (n : ℕ) := torus_facts hε hε8.2 hgp n hR0 hlt
  have hrates (R : ℝ) (hR : R ∈ Ioo K.Rstar Rt) := H1 ε hε hε2 t lam hlam hgp hcrit hχ R Rt hR.1.le hR.2 fun r hr => hw r ⟨hr.1, hr.2.le⟩
  constructor
  · -- the lower bound
    have e1 : a * J ≤ S := by
      refine le_of_forall_pos_le_add fun η hη => ?_
      have e2 := eventually_le_rate (u := torusRate ε g lam) (w := heatRate ε g lam K.Rstar) (r₀ := x) (r₁ := Rt) ha.le (Eventually.of_forall fun n => (hTF n).1.mono_set hsub) (hwI.mono_set hsub)
        (fun R hR => hw0 R (hx0.trans hR.1)) (fun n R hR => torusRate_nonneg hε.le hε8.2 g lam n (hx0.trans hR.1)) (fun R hR => (hrates R (hsub hR)).2 hR.1.le) hη
      refine ge_of_tendsto (p4.add_const η) ?_
      filter_upwards [e2] with n hn
      refine hn.trans (add_le_add_left ?_ η)
      refine le_trans ?_ (hTF n).2.1
      exact setIntegral_mono_set (hTF n).1 ((ae_restrict_mem measurableSet_Ioo).mono fun R hR => torusRate_nonneg hε.le hε8.2 g lam n (hR0.trans hR.1)) hsub.eventuallyLE
    have e3 : W ≤ (U / b + 1) * J := by
      have e4 : U ≤ U / b * J := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hb]
        exact mul_le_mul_of_nonneg_left q2 hU
      linarith
    rw [inv_mul_le_iff₀ hC0]
    have hS0 : 0 ≤ S := (mul_nonneg ha.le (hb.le.trans q2)).trans e1
    calc W ≤ (U / b + 1) * J := e3
      _ = a⁻¹ * (U / b + 1) * (a * J) := by field_simp
      _ ≤ a⁻¹ * (U / b + 1) * S := mul_le_mul_of_nonneg_left e1 (by positivity)
      _ ≤ C * S := mul_le_mul_of_nonneg_right (le_max_right _ _) hS0
  · -- the upper bound
    have hW0 : b ≤ W := q2.trans hJW
    obtain ⟨-, -, HM3⟩ := HM hε8 hgp hcrit hχ
    obtain ⟨B', hB', HM3⟩ := HM3 Rt
    have hstart := HB ε lam hε ⟨hε.le, hε1.le, hgp⟩ (hw K.Rstar ⟨le_rfl, hlt.le⟩).chi_lt_top hy
    have e2 := eventually_rate_le (u := torusRate ε g lam) (w := heatRate ε g lam K.Rstar) (r₀ := K.Rstar) (r₁ := Rt) (B := 2 * B') hA.le (by positivity) (Eventually.of_forall fun n => (hTF n).1) hwI
      (fun R hR => hw0 R (hR0.trans hR.1)) (HM3.mono fun n hn R hR => torusRate_le hε.le hε8.2 (by linarith [hR.1]) (hn R ⟨hR2.trans hR.1.le, hR.2.le⟩)) (fun R hR => (hrates R hR).1) one_pos
    have hexp : ∀ᶠ n : ℕ in atTop, Real.exp ((∑ x, twoPoint (torusCutLawTop (n + 1) ε g lam ⊤ 0) x) * cutMass ε Rt) ≤ X := by
      filter_upwards [eventually_chi_le hε8 hgp ENNReal.zero_lt_top hχ] with n hn
      exact Real.exp_le_exp.2 (exponent_le hε8 (by linarith) hχ2 hn)
    have e6 : S ≤ X * (B + (A * W + 1)) := by
      refine le_of_tendsto p4 ?_
      filter_upwards [hstart, e2, hexp] with n n1 n2 n3
      refine (hTF n).2.2.trans (mul_le_mul n3 (add_le_add n1 n2) ?_ hX0.le)
      refine add_nonneg (mul_nonneg (vol_pos n).le (Poincare.meanCondCov_nonneg (continuous_energy ε g lam).measurable)) ?_
      exact setIntegral_nonneg measurableSet_Ioo fun R hR => torusRate_nonneg hε.le hε8.2 g lam n (hR0.trans hR.1)
    have e7 : B + 1 ≤ (B + 1) / b * W := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hb]
      exact mul_le_mul_of_nonneg_left hW0 (by linarith)
    calc S ≤ X * (B + (A * W + 1)) := e6
      _ = X * ((B + 1) + A * W) := by ring
      _ ≤ X * ((B + 1) / b * W + A * W) := mul_le_mul_of_nonneg_left (add_le_add_left e7 _) hX0.le
      _ = X * ((B + 1) / b + A) * W := by ring
      _ ≤ C * W := mul_le_mul_of_nonneg_right (le_max_left _ _) (hb.le.trans hW0)

end Phi44Eps.Proofs
