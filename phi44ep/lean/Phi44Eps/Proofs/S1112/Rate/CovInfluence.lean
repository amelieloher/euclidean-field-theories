module

public import Phi44Eps.Proofs.S1112.Rate.Pair
public import Phi44Eps.Proofs.S1112.Rate.Third
import Phi44Eps.Proofs.S1112.Moments.TestFunction
import Phi44Eps.Proofs.S9.Derivatives.Local
import Phi44Eps.Proofs.S9.Transfer.Values
import Phi44Eps.Proofs.S9.LogZ.Jet
import Phi44Eps.Proofs.S9.LogZ.Cumulants
import Phi44Eps.Proofs.S5.GrowingSource.Main
import Phi44Eps.Proofs.S5.GrowingSource.LocalFunctions
import Phi44Eps.Proofs.S5.FreeState.Main
import Phi44Eps.Proofs.S5.Sources.Decay
import Phi44Eps.Proofs.S9.LatticeChain.Kernels

/-!
# Changing the source in a second cumulant

Paper lines 4083–4098. The third-cumulant bound of Lemma 5.6 gives
a weighted linear comparison. First change a finitely supported part of
the source, then let its support exhaust the lattice.
-/

public section

open MeasureTheory Filter Finset
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.AverageRates

open ScalingMoments GrowingSource

variable {ε R a : ℝ} {g : ℝ≥0∞}

/-- The second cumulant of two averages at a lattice source. -/
@[expose] noncomputable def conditionalCov (ε : ℝ) (g : ℝ≥0∞) (R : ℝ) (f q : Space → ℝ) (k : Field) : ℝ :=
  logZDeriv (criticalCutLaw ε g R k) ![unitSource ε R f, unitSource ε R q]

theorem conditionalCov_eq (f q : Space → ℝ) (k : Field) :
    conditionalCov ε g R f q k =
      (∫ φ, rescaledField ε R f φ * rescaledField ε R q φ ∂criticalCutLaw ε g R k) -
      (∫ φ, rescaledField ε R f φ ∂criticalCutLaw ε g R k) *
        ∫ φ, rescaledField ε R q φ ∂criticalCutLaw ε g R k := by
  rw [conditionalCov, logZDeriv, jointCumulant_fin_two]
  rfl

/-- Uniform quadratic bound for the absolute directions in the third
cumulant. The total influence weights already contain the scaling factors. -/
private theorem quadratic_le (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5))
    (hgb : IsFerroParam g (-criticalMass ε g)) (hR : 1 ≤ R)
    {f q : Space → ℝ} (hf : IsC2Test a f) (hq : IsC2Test a q) {W : ℝ} (hW : 0 ≤ W)
    (hwf : ∑' z, influenceWeight ε g R a f z ≤ ENNReal.ofReal W)
    (hwq : ∑' z, influenceWeight ε g R a q z ≤ ENNReal.ofReal W)
    (s : Finset Site) (hs : testBox a R ⊆ s) :
    ∑ x ∈ s, ∑ y ∈ s, (|unitSource ε R f x| + |unitSource ε R q x|) *
        pairMoment (criticalCutLaw ε g R 0) x y * (|unitSource ε R f y| + |unitSource ε R q y|) ≤ 4 * a * W := by
  let T := testBox a R
  let G := pairMoment (criticalCutLaw ε g R 0)
  let p := unitSource ε R f
  let q' := unitSource ε R q
  let ν := R ^ (-((3 + alphaExp ε) / 2))
  have hν : 0 ≤ ν := by positivity
  have ha : 0 ≤ a := (abs_nonneg _).trans (abs_le_of_jet hf.2.2 0)
  have hG (x y : Site) : 0 ≤ G x y :=
    Sources.pairMoment_freeState_nonneg hgb (LatticeChain.isInteractionKernel_cut hε _ (one_pos.trans_le hR)) x y
  have hzero (x : Site) (hx : x ∉ T) : |p x| + |q' x| = 0 := by
    change |unitSource ε R f x| + |unitSource ε R q x| = 0
    rw [unitSource_eq_zero (cube_of_test hf) hR hx, unitSource_eq_zero (cube_of_test hq) hR hx, abs_zero, add_zero]
  have hb (x : Site) : |p x| + |q' x| ≤ 2 * a * ν := by
    have := add_le_add (abs_unitSource_le (ε := ε) (abs_le_of_jet hf.2.2) hR x) (abs_unitSource_le (ε := ε) (abs_le_of_jet hq.2.2) hR x)
    change _ ≤ a * ν + a * ν at this
    exact this.trans_eq (by ring)
  change ∑ x ∈ s, ∑ y ∈ s, (|p x| + |q' x|) * G x y * (|p y| + |q' y|) ≤ _
  rw [← sum_subset hs (fun x _ hx => sum_eq_zero fun y _ => by rw [hzero x hx, zero_mul, zero_mul])]
  have hbound : ∑ x ∈ T, ∑ y ∈ s, (|p x| + |q' x|) * G x y * (|p y| + |q' y|) ≤
      2 * a * (∑ x ∈ T, ∑ y ∈ s, (ν * |p x|) * G x y + ∑ x ∈ T, ∑ y ∈ s, (ν * |q' x|) * G x y) := by
    calc _ ≤ ∑ x ∈ T, ∑ y ∈ s, (|p x| + |q' x|) * G x y * (2 * a * ν) :=
      sum_le_sum fun x _ => sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hb y) (mul_nonneg (by positivity) (hG x y))
    _ = ∑ x ∈ T, ∑ y ∈ s, (2 * a) * ((ν * |p x|) * G x y + (ν * |q' x|) * G x y) := by
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
    _ = _ := by
      simp only [← mul_sum, sum_add_distrib]
  refine hbound.trans ?_
  have hsum (u : Space → ℝ) (H : ∑' z, influenceWeight ε g R a u z ≤ ENNReal.ofReal W) :
      ∑ x ∈ T, ∑ y ∈ s, (ν * |unitSource ε R u x|) * G x y ≤ W := by
    apply (ENNReal.ofReal_le_ofReal_iff hW).1
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sum_nonneg fun _ _ => mul_nonneg (by positivity) (hG _ _))]
    calc
      _ = ∑ y ∈ s, influenceWeight ε g R a u y := by
        have hinner (x : Site) : ENNReal.ofReal (∑ y ∈ s, ν * |unitSource ε R u x| * G x y) =
            ∑ y ∈ s, ENNReal.ofReal (ν * |unitSource ε R u x| * G x y) :=
          ENNReal.ofReal_sum_of_nonneg fun y _ => mul_nonneg (mul_nonneg hν (abs_nonneg _)) (hG x y)
        simp only [hinner]
        rw [sum_comm]
        refine sum_congr rfl fun y _ => ?_
        unfold influenceWeight
        exact sum_congr rfl fun x _ => ENNReal.ofReal_mul (mul_nonneg hν (abs_nonneg _))
      _ ≤ _ := (ENNReal.sum_le_tsum s).trans H
  have hfin := mul_le_mul_of_nonneg_left (add_le_add (hsum f hwf) (hsum q hwq)) (by positivity : 0 ≤ 2 * a)
  change 2 * a * ((∑ x ∈ T, ∑ y ∈ s, ν * |p x| * G x y) + ∑ x ∈ T, ∑ y ∈ s, ν * |q' x| * G x y) ≤ _ at hfin
  exact hfin.trans_eq (by ring)

/-- Finite source increments. The coefficient uses just the mass bound and
the two test norms, and applies to all background sources. -/
private theorem finite_cov_change (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5))
    (hgb : IsFerroParam g (-criticalMass ε g)) (hR : 1 ≤ R)
    (hw : CriticalObjectsWellDefined ε g)
    {f q h : Space → ℝ} (hf : IsC2Test a f) (hq : IsC2Test a q)
    {k k' : Field} (hk' : IsSource k')
    {W : ℝ} (hW : 0 ≤ W)
    (hwf : ∑' z, influenceWeight ε g R a f z ≤ ENNReal.ofReal W)
    (hwq : ∑' z, influenceWeight ε g R a q z ≤ ENNReal.ofReal W)
    (s : Finset Site) (δ : Field) (hδ : ∀ x, x ∉ s → δ x = 0)
    (hδb : ∀ x, |R ^ ((3 + alphaExp ε) / 2) * δ x| ≤ |sourceDiscrepancy ε R k h x|) :
    ENNReal.ofReal |conditionalCov ε g R f q (k' + δ) - conditionalCov ε g R f q k'| ≤
      ENNReal.ofReal (16 * Real.exp (2 * a * W)) *
        (observationError ε g R a f k h + observationError ε g R a q k h) := by
  classical
  have hR0 := one_pos.trans_le hR
  let T := testBox a R ∪ s
  let p := unitSource ε R f
  let q' := unitSource ε R q
  let G := pairMoment (criticalCutLaw ε g R 0)
  have hG (x y : Site) : 0 ≤ G x y :=
    Sources.pairMoment_freeState_nonneg hgb (LatticeChain.isInteractionKernel_cut hε _ hR0) x y
  have hsym (x y : Site) : G x y = G y x := by
    simp only [G, pairMoment, mul_comm]
  have hp (x : Site) (hx : x ∉ T) : p x = 0 := unitSource_eq_zero (cube_of_test hf) hR (fun hy => hx (mem_union_left _ hy))
  have hq' (x : Site) (hx : x ∉ T) : q' x = 0 := unitSource_eq_zero (cube_of_test hq) hR (fun hy => hx (mem_union_left _ hy))
  have hδ' (x : Site) (hx : x ∉ T) : δ x = 0 := hδ x (fun hy => hx (mem_union_right _ hy))
  have hδf : δ.support.Finite := T.finite_toSet.subset fun x hx => by
    by_contra hn
    exact hx (hδ' x hn)
  have hpf : p.support.Finite := T.finite_toSet.subset fun x hx => by
    by_contra hn
    exact hx (hp x hn)
  have hqf : q'.support.Finite := T.finite_toSet.subset fun x hx => by
    by_contra hn
    exact hx (hq' x hn)
  let L (t : ℝ) := conditionalCov ε g R f q (k' + t • δ)
  let L' (t : ℝ) := logZDeriv (criticalCutLaw ε g R (k' + t • δ)) ![p, q', δ]
  have hd (t : ℝ) : HasDerivAt L (L' t) t := by
    have hj := (logZIsLocalJet ε hε g (criticalMass ε g) R hgb hR0 (hw.cutSusceptibility_lt_top R hR0)).2.1.deriv 2 (by norm_num)
      (k' + t • δ) (Derivatives.isSource_line hk' hδf t) ![p, q'] (fun i => by fin_cases i <;> assumption) δ hδf
    rw [← sub_self t] at hj
    have h := hj.comp_sub_const t t
    have es : Fin.snoc (α := fun _ => Field) ![p, q'] δ = ![p, q', δ] := by
      funext i; fin_cases i <;> rfl
    simp only [logZJet, es] at h
    refine h.congr_of_eventuallyEq (.of_forall fun u => ?_)
    simp only [L, conditionalCov, p, q']
    rw [add_assoc, ← add_smul, add_sub_cancel]
  obtain ⟨t, -, ht⟩ := exists_hasDerivAt_eq_slope L L' zero_lt_one
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
  simp only [L, one_smul, zero_smul, add_zero, sub_zero, div_one] at ht
  rw [← ht]
  have hkey := signed_third_le hε hgb hR0 hw (Derivatives.isSource_line hk' hδf t) T hp hq' hδ'
  have hQ := quadratic_le hε hgb hR hf hq hW hwf hwq T (subset_union_left)
  have hQ' : Real.exp ((∑ x ∈ T, ∑ y ∈ T, (|p x| + |q' x|) * G x y * (|p y| + |q' y|)) / 2) ≤ Real.exp (2 * a * W) :=
    Real.exp_le_exp.2 (by linarith only [hQ])
  have hnon : 0 ≤ ∑ x ∈ T, ∑ y ∈ T, |δ x| * G x y * (|p y| + |q' y|) :=
    sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg (mul_nonneg (abs_nonneg _) (hG x y)) (add_nonneg (abs_nonneg _) (abs_nonneg _))
  have hstep : |L' t| ≤ (16 * Real.exp (2 * a * W)) * ∑ x ∈ T, ∑ y ∈ T, |δ x| * G x y * (|p y| + |q' y|) :=
    hkey.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ' (by norm_num)) hnon)
  refine (ENNReal.ofReal_le_ofReal hstep).trans ?_
  rw [ENNReal.ofReal_mul (by positivity)]
  apply mul_le_mul_right
  have hsingle (u : Space → ℝ) (hu : IsC2Test a u) :
      ENNReal.ofReal (∑ x ∈ T, ∑ y ∈ T, |δ x| * G x y * |unitSource ε R u y|) ≤
      observationError ε g R a u k h := by
    rw [sum_comm]
    have hsub : testBox a R ⊆ T := subset_union_left
    rw [← sum_subset hsub (fun y _ hy => sum_eq_zero fun x _ => by rw [unitSource_eq_zero (cube_of_test hu) hR hy, abs_zero, mul_zero])]
    rw [ENNReal.ofReal_sum_of_nonneg fun y _ => sum_nonneg fun x _ => mul_nonneg (mul_nonneg (abs_nonneg _) (hG x y)) (abs_nonneg _)]
    calc
      _ ≤ ∑ y ∈ testBox a R, ∑' x, ENNReal.ofReal (R ^ (-((3 + alphaExp ε) / 2)) * |unitSource ε R u y|) *
            ENNReal.ofReal (G y x) * ENNReal.ofReal |sourceDiscrepancy ε R k h x| := by
          refine sum_le_sum fun y _ => ?_
          rw [ENNReal.ofReal_sum_of_nonneg fun x _ => mul_nonneg (mul_nonneg (abs_nonneg _) (hG x y)) (abs_nonneg _)]
          refine (sum_le_sum fun x _ => ?_).trans (ENNReal.sum_le_tsum T)
          have hν : 0 ≤ R ^ (-((3 + alphaExp ε) / 2)) := by positivity
          have hpow : R ^ (-((3 + alphaExp ε) / 2)) * R ^ ((3 + alphaExp ε) / 2) = 1 := by
            rw [← Real.rpow_add hR0, neg_add_cancel, Real.rpow_zero]
          rw [← ENNReal.ofReal_mul (mul_nonneg hν (abs_nonneg _)), ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hν (abs_nonneg _)) (hG y x)), hsym x y]
          apply ENNReal.ofReal_le_ofReal
          calc
            _ = (R ^ (-((3 + alphaExp ε) / 2)) * |unitSource ε R u y| * G y x) * |R ^ ((3 + alphaExp ε) / 2) * δ x| := by
              rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ R ^ ((3 + alphaExp ε) / 2))]
              rw [show R ^ (-((3 + alphaExp ε) / 2)) * |unitSource ε R u y| * G y x * (R ^ ((3 + alphaExp ε) / 2) * |δ x|) =
                (R ^ (-((3 + alphaExp ε) / 2)) * R ^ ((3 + alphaExp ε) / 2)) * |δ x| * G y x * |unitSource ε R u y| by ring]
              rw [hpow, one_mul]
            _ ≤ _ := mul_le_mul_of_nonneg_left (hδb x) (mul_nonneg (mul_nonneg hν (abs_nonneg _)) (hG y x))
      _ = _ := by
        unfold observationError influenceWeight
        simp only [sum_mul]
        rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  simp only [mul_add, sum_add_distrib]
  rw [ENNReal.ofReal_add (sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg (mul_nonneg (abs_nonneg _) (hG x y)) (abs_nonneg _))
    (sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg (mul_nonneg (abs_nonneg _) (hG x y)) (abs_nonneg _))]
  exact add_le_add (hsingle f hf) (hsingle q hq)

/-- The change from the smooth coupled source to the lattice observation. -/
theorem conditional_cov_error (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5))
    (hgb : IsFerroParam g (-criticalMass ε g)) (hR : 1 ≤ R)
    (hw : CriticalObjectsWellDefined ε g)
    {f q h : Space → ℝ} (hf : IsC2Test a f) (hq : IsC2Test a q) (hh : IsC2Source h)
    {k : Field} (hk : IsSource k) {W : ℝ} (hW : 0 ≤ W)
    (hwf : ∑' z, influenceWeight ε g R a f z ≤ ENNReal.ofReal W)
    (hwq : ∑' z, influenceWeight ε g R a q z ≤ ENNReal.ofReal W) :
    ENNReal.ofReal |conditionalCov ε g R f q k - conditionalCov ε g R f q (unitSource ε R h)| ≤
      ENNReal.ofReal (16 * Real.exp (2 * a * W)) *
        (observationError ε g R a f k h + observationError ε g R a q k h) := by
  let k' := unitSource ε R h
  have hk' : IsSource k' := Transfer.isSource_unitSource hR hh
  have hR0 := one_pos.trans_le hR
  let δ (n : ℕ) (x : Site) := if siteNorm x ≤ n then k x - k' x else 0
  let ks (n : ℕ) := k' + δ n
  obtain ⟨b, hb⟩ := hk
  obtain ⟨b', hb'⟩ := hk'
  have hk' : IsSource k' := ⟨b', hb'⟩
  have hks (n : ℕ) : HasGrowth (|b| + |b'|) 1 (ks n) := by
    intro x
    have h0 : 0 ≤ (1 + siteNorm x) ^ 1 := pow_nonneg (add_nonneg zero_le_one (norm_nonneg _)) _
    change |k' x + (if siteNorm x ≤ n then k x - k' x else 0)| ≤ _
    split_ifs
    · rw [add_sub_cancel]
      exact (hb x).trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self b, abs_nonneg b']) h0)
    · rw [add_zero]
      exact (hb' x).trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self b', abs_nonneg b]) h0)
  have hkg : HasGrowth (|b| + |b'|) 1 k := fun x => (hb x).trans (mul_le_mul_of_nonneg_right
    (by linarith [le_abs_self b, abs_nonneg b']) (pow_nonneg (add_nonneg zero_le_one (norm_nonneg _)) _))
  have hlim (x : Site) : Tendsto (fun n : ℕ => ks n x) atTop (𝓝 (k x)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (siteNorm x)] with n hn
    change k x = k' x + (if siteNorm x ≤ n then k x - k' x else 0)
    rw [ite_eq_left hn, add_sub_cancel]
  have hcon := (sourceContinuous ε hε g (criticalMass ε g) (ENNReal.ofReal R) hgb
    (ENNReal.ofReal_pos.2 hR0) ENNReal.ofReal_lt_top ((chiTop_ofReal ε g _ hR0).trans_lt (hw.cutSusceptibility_lt_top R hR0))
    ℕ atTop ks k (|b| + |b'|) 1 (Eventually.of_forall hks) hkg hlim).2
  simp only [cutLawTop_ofReal ε g (criticalMass ε g) hR0] at hcon
  have hloc (i : Fin 2) : IsLocal (fieldPairing (![unitSource ε R f, unitSource ε R q] i)) := by
    fin_cases i
    · exact LogZ.isLocal_fieldPairing (Transfer.finite_unitSource hR0 hf.isC2c.2)
    · exact LogZ.isLocal_fieldPairing (Transfer.finite_unitSource hR0 hq.isC2c.2)
  have ht := tendsto_jointCumulant hloc hcon
  have ht' : Tendsto (fun n => conditionalCov ε g R f q (ks n)) atTop (𝓝 (conditionalCov ε g R f q k)) := ht
  refine le_of_tendsto ((ENNReal.continuous_ofReal.tendsto _).comp ((ht'.sub_const (conditionalCov ε g R f q k')).abs)) ?_
  filter_upwards with n
  have hfin := Transfer.finite_sites (n : ℝ)
  refine finite_cov_change hε hgb hR hw hf hq hk' hW hwf hwq hfin.toFinset (δ n) (fun x hx => ?_) (fun x => ?_)
  · change (if siteNorm x ≤ n then _ else 0) = _
    rw [ite_eq_right]
    intro h
    exact hx ((Set.Finite.mem_toFinset hfin).2 h)
  · change |R ^ ((3 + alphaExp ε) / 2) * (if siteNorm x ≤ n then k x - k' x else 0)| ≤ _
    split_ifs
    · rw [sourceDiscrepancy_eq hR0]
    · rw [mul_zero, abs_zero]
      exact abs_nonneg _

end Phi44Eps.Proofs.AverageRates
