module

public import Phi44Eps.Statements.S10.FixedPoint
import Phi44Eps.Proofs.S10.Rate.Tests
import Phi44Eps.Proofs.S8.CriticalMass.WellDefined
import Phi44Eps.Proofs.S9.LogZ.Jet
import Phi44Eps.Proofs.S9.Transfer.Values
import Phi44Eps.Statements.P1a.LateCoupling
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The rate at the fixed point

Proposition 10.2, Step 3 (paper lines 3508–3512). The bound on two
late critical laws gives a Cauchy criterion for the reference law and
then a bound against its actual limit at each late length.
-/

public section

open Filter Finset MeasureTheory
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.FixedRate

/-- A comparison estimate in a common length ratio gives a rate of
convergence to the limit of the reference coupling. -/
private theorem rate_of_comparison (L : ℝ≥0∞ → ℝ) (hL : ∀ g, 0 < L g)
    {p : ℝ} (hp : 0 < p) (D : ℝ) (F : ℝ≥0∞ → ℝ → ℝ)
    (h : ∀ g g' : ℝ≥0∞, 0 < g → 0 < g' → ∀ N N' : ℝ,
      L g ≤ N → L g' ≤ N' → ∀ t : ℝ, 1 ≤ t →
        |F g (N * t) - F g' (N' * t)| ≤ D * t ^ (-p)) :
    ∀ g : ℝ≥0∞, 0 < g → ∀ R : ℝ, L g ≤ R →
      |F g R - limUnder atTop (F 1)| ≤ D * (R / L g) ^ (-p) := by
  have href : Tendsto (F 1) atTop (𝓝 (limUnder atTop (F 1))) := by
    refine tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 ?_))
    intro δ hδ
    have htend : Tendsto (fun t : ℝ => D * t ^ (-p)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_rpow_neg_atTop hp).const_mul D
    obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 (htend.eventually (gt_mem_nhds hδ))
    let t := max 1 t₀
    have ht : 1 ≤ t := le_max_left _ _
    have htpos : 0 < t := one_pos.trans_le ht
    refine ⟨L 1 * t, fun R hR R' hR' => ?_⟩
    have hcomp := h 1 1 zero_lt_one zero_lt_one (R / t) (R' / t)
      ((le_div_iff₀ htpos).2 hR) ((le_div_iff₀ htpos).2 hR') t ht
    rw [div_mul_cancel₀ _ htpos.ne', div_mul_cancel₀ _ htpos.ne'] at hcomp
    rw [Real.dist_eq]
    exact hcomp.trans_lt (ht₀ t (le_max_right _ _))
  intro g hg R hR
  let t := R / L g
  have ht : 1 ≤ t := (one_le_div (hL g)).2 hR
  have htpos : 0 < t := one_pos.trans_le ht
  have htR : L g * t = R := by dsimp [t]; field_simp [(hL g).ne']
  refine le_of_tendsto (tendsto_const_nhds.sub href).abs ?_
  filter_upwards [eventually_ge_atTop (L 1 * t)] with R' hR'
  have hc := h g 1 hg zero_lt_one (L g) (R' / t) le_rfl
    ((le_div_iff₀ htpos).2 hR') t ht
  rwa [htR, div_mul_cancel₀ _ htpos.ne'] at hc

private theorem mass_le_distance (ε : ℝ) (g g' : ℝ≥0∞) (lam lam' R R' : ℝ) :
    ENNReal.ofReal |runningMass ε g lam R - runningMass ε g' lam' R'| ≤
      lawDistance ε (LinearIsometryEquiv.refl ℝ Space) g lam R g' lam' R' := by
  unfold lawDistance
  exact (le_add_of_nonneg_right zero_le).trans ((le_add_of_nonneg_right zero_le).trans
    ((le_add_of_nonneg_right zero_le).trans (le_add_of_nonneg_right zero_le)))

private theorem form_le_distance (ε : ℝ) (g g' : ℝ≥0∞) (lam lam' R R' : ℝ)
    (l : ℕ) (hl : l ∈ Icc 1 4) :
    formNorm (jetForm ε R (logZJet ε g lam R) l -
      jetForm ε R' (logZJet ε g' lam' R') l) ≤
      lawDistance ε (LinearIsometryEquiv.refl ℝ Space) g lam R g' lam' R' := by
  unfold lawDistance
  simp only [rotateForm_refl]
  refine (Finset.single_le_sum (f := fun l =>
      formNorm (jetForm ε R (logZJet ε g lam R) l -
        jetForm ε R' (logZJet ε g' lam' R') l))
      (fun _ _ => zero_le) hl).trans ?_
  exact (le_add_of_nonneg_left zero_le).trans
    ((le_add_of_nonneg_right zero_le).trans (le_add_of_nonneg_right zero_le))

private theorem multilinear_sub {l : ℕ} {T T' : SourceForm l}
    (hT : IsMultilinearForm T) (hT' : IsMultilinearForm T') :
    IsMultilinearForm (T - T') := by
  intro h hh q hq i u v a b hu hu' hv hv'
  simp only [Pi.sub_apply, hT h hh q hq i u v a b hu hu' hv hv',
    hT' h hh q hq i u v a b hu hu' hv hv']
  ring

private theorem real_critical_law (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1 / 10)
    (g : ℝ≥0∞) (hg : 0 < g) (R : ℝ) (hR : 0 < R) :
    (∀ h, IsSource h → LatticeLawExists ε g (criticalMass ε g) (cutKernel ε R) h) ∧
      IsSourceJet (logZJet ε g (criticalMass ε g) R) := by
  have ho := CriticalMassFlow.criticalObjectsWellDefined hε.le hε' hg
  have hferro : IsFerroParam g (-criticalMass ε g) :=
    ⟨hg, fun ht => neg_pos.mpr (ho.criticalIsingMass ht)⟩
  have hj := logZIsLocalJet ε ⟨hε.le, hε'.trans (by norm_num)⟩ g
    (criticalMass ε g) R hferro hR (ho.cutSusceptibility_lt_top R hR)
  exact ⟨hj.1, hj.2.1⟩

private theorem critical_form_linear (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1 / 10)
    (g : ℝ≥0∞) (hg : 0 < g) (R : ℝ) (hR : 1 ≤ R) (l : ℕ) (hl : 1 ≤ l) :
    IsMultilinearForm (jetForm ε R (logZJet ε g (criticalMass ε g) R) l) :=
  Transfer.isMultilinear_jetForm hR fun h hh =>
    (real_critical_law ε hε hε' g hg R (one_pos.trans_le hR)).2.linear l hl h hh

end Phi44Eps.Proofs.FixedRate

namespace Phi44Eps.Proofs

open FixedRate

/-- Proposition 10.2 (paper lines 3364–3375). -/
theorem fixedPointRate_of (h1 : CriticalLawDecay.Stmt)
    (_h2 : FixedPointUniqueness.partFunctional.Stmt)
    (_h3 : FixedPointUniqueness.partDerivatives.Stmt) : FixedPointRate.Stmt := by
  obtain ⟨R₀, hR₀, H⟩ := h1
  refine ⟨max 1 R₀, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro Rstar hRstar
  have hRs : 1 ≤ Rstar := (le_max_left _ _).trans hRstar
  obtain ⟨c₀, hc₀, H⟩ := H Rstar ((le_max_right _ _).trans hRstar)
  refine ⟨c₀, hc₀, fun c₁ hc₁ => ?_⟩
  obtain ⟨ε₀, C, hε₀, H⟩ := H c₁ hc₁
  let Cpos := max 1 C
  have hCpos : 0 < Cpos := zero_lt_one.trans_le (le_max_left _ _)
  have hcC : C ≤ Cpos := le_max_right _ _
  choose B₁ hB₁ hb₁ using fun a : ℝ => localFormBound 1 (by decide)
    (max 1 a) (le_max_left _ _)
  choose B₂ hB₂ hb₂ using fun a : ℝ => localFormBound 2 (by decide)
    (max 1 a) (le_max_left _ _)
  refine ⟨min ε₀ (1 / 10), 2 * Cpos, fun a => (B₁ a + B₂ a) * Cpos,
    lt_min hε₀ (by norm_num), ?_⟩
  intro ε hε hεsmall
  have hε' : ε ≤ 1 / 10 := hεsmall.le.trans (min_le_right _ _)
  obtain ⟨hp, H⟩ := H ε hε (hεsmall.trans_le (min_le_left _ _))
  let L := lateLength Rstar ε
  have hL (g : ℝ≥0∞) : 1 ≤ L g :=
    hRs.trans (le_lateLength g (zero_le_one.trans hRs) hε (hε'.trans (by norm_num)))
  have hLpos (g : ℝ≥0∞) : 0 < L g := one_pos.trans_le (hL g)
  let p := rateExp c₁ ε
  let D := Cpos * ε ^ 2
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let lam := criticalMass ε
  have hdist (g g' : ℝ≥0∞) (hg : 0 < g) (hg' : 0 < g')
      (N N' : ℝ) (hN : L g ≤ N) (hN' : L g' ≤ N') (t : ℝ) (ht : 1 ≤ t) :
      lawDistance ε (LinearIsometryEquiv.refl ℝ Space) g (lam g) (N * t)
        g' (lam g') (N' * t) + ENNReal.ofReal
          |runningCoupling ε g (lam g) (N * t) - runningCoupling ε g' (lam g') (N' * t)| ≤
        ENNReal.ofReal (D * t ^ (-p)) := by
    refine (H g g' N N' hg hg' hN hN' _ t ht).trans (ENNReal.ofReal_le_ofReal ?_)
    dsimp [D, p]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcC (sq_nonneg _))
      (Real.rpow_nonneg (zero_le_one.trans ht) _)
  have hm := rate_of_comparison L hLpos hp D (fun g R => runningMass ε g (lam g) R)
    (fun g g' hg hg' N N' hN hN' t ht => by
      apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hD
        (Real.rpow_nonneg (zero_le_one.trans ht) _))).mp
      exact (mass_le_distance ε g g' (lam g) (lam g') (N * t) (N' * t)).trans
        ((le_add_of_nonneg_right zero_le).trans (hdist g g' hg hg' N N' hN hN' t ht)))
  have hc := rate_of_comparison L hLpos hp D (fun g R => runningCoupling ε g (lam g) R)
    (fun g g' hg hg' N N' hN hN' t ht => by
      apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hD
        (Real.rpow_nonneg (zero_le_one.trans ht) _))).mp
      exact (le_add_of_nonneg_left zero_le).trans (hdist g g' hg hg' N N' hN hN' t ht))
  refine ⟨hp, fun g hg => ⟨CriticalMassFlow.criticalObjectsWellDefined hε.le hε' hg,
    fun R hR => ⟨?_, ?_⟩⟩⟩
  · have hh := add_le_add (hm g hg R hR) (hc g hg R hR)
    change |runningMass ε g (lam g) R - fixedMass ε| +
      |runningCoupling ε g (lam g) R - fixedCoupling ε| ≤ _ at hh
    refine hh.trans_eq ?_
    dsimp [D, lateError, L, p]
    ring
  intro h hh
  have hr : 1 ≤ R := (hL g).trans hR
  refine ⟨(real_critical_law ε hε hε' g hg R (one_pos.trans_le hr)).1 _
    (Transfer.isSource_unitSource hr hh), ?_⟩
  intro a x q q' ha hq hq'
  have hA : 0 ≤ c2Amplitude h x := Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => by positivity
  let A := (1 + c2Amplitude h x) ^ 80
  have hA0 : 0 ≤ A := by dsimp [A]; positivity
  have hderiv (l : ℕ) (hl : 1 ≤ l) (hl2 : l ≤ 2) (B : ℝ) (hB : 0 < B)
      (hb : ∀ (T : SourceForm l), IsMultilinearForm T →
        ∀ d : ℝ, 0 ≤ d → formNorm T ≤ ENNReal.ofReal d →
          ∀ h : Space → ℝ, IsC2Source h → ∀ x : Space, ∀ q : Fin l → Space → ℝ,
            (∀ i, IsLocalTest a x (q i)) →
              |T h q| ≤ B * d * (1 + c2Amplitude h x) ^ (40 * l))
      (v : Fin l → Space → ℝ) (hv : ∀ i, IsLocalTest a x (v i)) :
      |runningWDeriv ε g (lam g) R h v - fixedWDeriv ε h v| ≤
        (B * D * A) * (R / L g) ^ (-p) := by
    apply rate_of_comparison L hLpos hp (B * D * A)
      (fun g R => runningWDeriv ε g (lam g) R h v) ?_ g hg R hR
    intro g₁ g₂ hg₁ hg₂ N N' hN hN' t ht
    have hr₁ : 1 ≤ N * t := one_le_mul_of_one_le_of_one_le ((hL g₁).trans hN) ht
    have hr₂ : 1 ≤ N' * t := one_le_mul_of_one_le_of_one_le ((hL g₂).trans hN') ht
    let T := jetForm ε (N * t) (logZJet ε g₁ (lam g₁) (N * t)) l -
      jetForm ε (N' * t) (logZJet ε g₂ (lam g₂) (N' * t)) l
    have hT : IsMultilinearForm T := multilinear_sub
      (critical_form_linear ε hε hε' g₁ hg₁ _ hr₁ l hl)
      (critical_form_linear ε hε hε' g₂ hg₂ _ hr₂ l hl)
    have htnorm : formNorm T ≤ ENNReal.ofReal (D * t ^ (-p)) :=
      (form_le_distance ε g₁ g₂ (lam g₁) (lam g₂) _ _ l
        (mem_Icc.mpr ⟨hl, hl2.trans (by decide)⟩)).trans
        ((le_add_of_nonneg_right zero_le).trans (hdist g₁ g₂ hg₁ hg₂ N N' hN hN' t ht))
    have ht0 : 0 ≤ D * t ^ (-p) := mul_nonneg hD (Real.rpow_nonneg (zero_le_one.trans ht) _)
    have hhbound := hb T hT _ ht0 htnorm h hh x v hv
    have hpow : (1 + c2Amplitude h x) ^ (40 * l) ≤ A :=
      pow_le_pow_right₀ (by linarith) (by omega)
    change |T h v| ≤ _
    calc
      _ ≤ B * (D * t ^ (-p)) * (1 + c2Amplitude h x) ^ (40 * l) := hhbound
      _ ≤ B * (D * t ^ (-p)) * A := mul_le_mul_of_nonneg_left hpow (mul_nonneg hB.le ht0)
      _ = _ := by ring
  have hb₁a := hb₁ a
  have hb₂a := hb₂ a
  rw [max_eq_right ha] at hb₁a hb₂a
  have hq₁ : ∀ i : Fin 1, IsLocalTest a x (![q] i) := by
    intro i
    fin_cases i
    exact hq
  have hq₂ : ∀ i : Fin 2, IsLocalTest a x (![q, q'] i) := by
    intro i
    fin_cases i
    · exact hq
    · exact hq'
  refine (add_le_add (hderiv 1 (by decide) (by decide) _ (hB₁ a) hb₁a ![q] hq₁)
    (hderiv 2 (by decide) (by decide) _ (hB₂ a) hb₂a ![q, q'] hq₂)).trans_eq ?_
  dsimp [A, D, lateError, L, p]
  ring

end Phi44Eps.Proofs
