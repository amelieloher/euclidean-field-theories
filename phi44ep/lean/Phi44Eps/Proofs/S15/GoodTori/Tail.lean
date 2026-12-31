module

public import Phi44Eps.Defs.S15.CriticalLimit
public import Phi44Eps.Defs.S5.Volume
import Phi44Eps.Proofs.S15.LocalLimits.Source
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S5.FiniteSet.Torus
import Phi44Eps.Proofs.S5.FreeLaws.Increase
import Phi44Eps.Proofs.S5.Interaction.Decay
import Phi44Eps.Proofs.S5.Interaction.Monotone
import Phi44Eps.Proofs.S5.Limits.Rows
import Phi44Eps.Proofs.S5.Sources.Decay
import Phi44Eps.Proofs.S5.Threshold.Divergence

/-!
# The two-point function decays at the absolute rate on tori close to criticality

Paper `paper/phi44eps.tex`, lines 5538–5549 (Step 2 of the proof of Theorem 15.3, e.vol.tail). The test in a finite set, Lemma 5.7(i), is applied to a cube of side `2m+1` with the weight `e^{c|x|/r}`. A site `z` outside
the cube has `|z| ≥ m`, so `e^{c|z|/r} ≤ e^{-cm/r} e^{2c|u|/r} e^{2c|u-z|/r}`, and the free law in the cube at a mass `λ > λ_c` is below the critical field.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.GoodTori

variable {ε : ℝ} {g : ℝ≥0∞} {lam : ℝ}

private theorem le_siteNorm_of_notMem {m : ℕ} {z : Site} (hz : z ∉ box m) : (m : ℝ) ≤ siteNorm z := by
  have h : ∃ k, ¬z k ∈ Finset.Icc (-(m : ℤ)) m := by
    by_contra h
    push Not at h
    exact hz (Fintype.mem_piFinset.2 h)
  obtain ⟨k, hk⟩ := h
  have h1 : (m : ℤ) ≤ |z k| := by
    rw [Finset.mem_Icc, ← abs_le] at hk
    exact (not_le.1 hk).le
  have h2 : (m : ℝ) ≤ |(z k : ℝ)| := by exact_mod_cast h1
  refine h2.trans ?_
  rw [siteNorm_eq, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (single_le_sum (f := fun k => (z k : ℝ) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ k))

/-- `∑_{x ≠ 0} J_r(0,x) e^{2|x|} ≤ C`, uniformly in `r ≤ b` and in the mass. -/
private theorem exists_kernel_bound (b : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 5), ∀ lam r : ℝ, 0 < r → r ≤ b →
    ∑' z : Site, (if z = 0 then 0 else ENNReal.ofReal (cutInteraction ε lam (ENNReal.ofReal r) z) * ENNReal.ofReal (Real.exp (2 * siteNorm z))) ≤ ENNReal.ofReal C := by
  obtain ⟨C, hC⟩ := interactionDecay 2 b
  refine ⟨|C|, abs_nonneg C, fun ε hε lam r hr hrb => ?_⟩
  have hJ := ((interactionIncreases ε hε lam).1 _ (ENNReal.ofReal_pos.2 hr)).1
  have eJ : cutInteraction ε lam (ENNReal.ofReal r) = interactionKernel ε lam (cutKernel ε r) := by
    simp [cutInteraction, cutKernelTop, ENNReal.toReal_ofReal hr.le]
  obtain ⟨h1, h2⟩ := hC ε hε lam 2 r le_rfl hr hrb
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal (h2.trans (le_abs_self C)))
  rw [← eJ] at h1 ⊢
  rw [ENNReal.ofReal_tsum_of_nonneg (fun z => ?_) h1]
  · refine tsum_congr fun z => ?_
    split_ifs with hz
    · simp
    · rw [ENNReal.ofReal_mul (hJ.2.1 z hz)]
  · split_ifs with hz
    · exact le_rfl
    · exact mul_nonneg (hJ.2.1 z hz) (Real.exp_pos _).le

private theorem critical_eq {r : ℝ} (hr : 0 < r) (h : Field) : criticalCutLaw ε g r h = cutLawTop ε g (criticalMass ε g) (ENNReal.ofReal r) h :=
  (cutLawTop_ofReal ε g _ hr h).symm

/-- The free law in a finite set at a mass `λ ≥ λ_c` is below the critical field. -/
private theorem box_le_critical (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hlam : criticalMass ε g ≤ lam) {r : ℝ} (hr : 0 < r) (Λ : Finset Site)
    (u : Site) : twoPoint (cutBoxLaw ε g lam (ENNReal.ofReal r) Λ) u ≤ twoPoint (criticalCutLaw ε g r 0) u := by
  have hR := ENNReal.ofReal_pos.2 hr
  have h := ((freeLawsIncrease g (-lam) (-criticalMass ε g) _ _ hgb ((interactionIncreases ε hε lam).1 _ hR).1
    ((interactionIncreases ε hε (criticalMass ε g)).1 _ hR).1 (neg_le_neg hlam) fun x => by
      rw [Limits.cutInteraction_add ε lam, Limits.cutInteraction_add ε (criticalMass ε g)]
      split_ifs
      · linarith
      · exact le_rfl).1 2 ![0, u]).2.1 Λ
  rw [spinMoment_pair, spinMoment_pair] at h
  rw [critical_eq hr]
  exact h

private theorem weight_le {s m p q z : ℝ} (hs : 0 ≤ s) (hm : m ≤ z) (hz : z ≤ p + q) : Real.exp (s * z) ≤ Real.exp (-(s * m)) * Real.exp (2 * s * p) * Real.exp (2 * s * q) := by
  rw [← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 := mul_le_mul_of_nonneg_left hm hs
  have h2 := mul_le_mul_of_nonneg_left hz hs
  linarith

/-- The number `ρ_Λ(w)` for the cube of side `2m+1` is at most `e^{-cm/r}` times a constant. -/
private theorem exitWeight_le (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hlam : criticalMass ε g ≤ lam) {r c C B : ℝ} (hr : 1 ≤ r) (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (hC : ∑' z : Site, (if z = 0 then 0 else ENNReal.ofReal (cutInteraction ε lam (ENNReal.ofReal r) z) * ENNReal.ofReal (Real.exp (2 * siteNorm z))) ≤ ENNReal.ofReal C)
    (hB : ∑' u : Site, ENNReal.ofReal (twoPoint (criticalCutLaw ε g r 0) u) * ENNReal.ofReal (Real.exp (2 * (c / r) * siteNorm u)) ≤ ENNReal.ofReal B) (m : ℕ) :
    exitWeight g (-lam) (cutInteraction ε lam (ENNReal.ofReal r)) (box m) (fun x => Real.exp (c / r * siteNorm x)) ≤
      ENNReal.ofReal (Real.exp (-(c / r * m))) * (ENNReal.ofReal B * ENNReal.ofReal C) := by
  classical
  have hr0 : 0 < r := one_pos.trans_le hr
  have hs : 0 ≤ c / r := div_nonneg hc hr0.le
  have hs1 : c / r ≤ 1 := (div_le_one hr0).2 (hc1.trans hr)
  set J := cutInteraction ε lam (ENNReal.ofReal r)
  have hrow (u : Site) (hu : u ∈ box m) : ∑' z : Site, (if z ∈ box m then 0 else ENNReal.ofReal (J (u - z)) * ENNReal.ofReal (Real.exp (c / r * siteNorm z))) ≤
      ENNReal.ofReal (Real.exp (-(c / r * m))) * ENNReal.ofReal (Real.exp (2 * (c / r) * siteNorm u)) * ENNReal.ofReal C := by
    refine le_trans ?_ (mul_le_mul_right hC _)
    rw [← (Equiv.subLeft u).tsum_eq fun z : Site => if z = 0 then 0 else ENNReal.ofReal (J z) * ENNReal.ofReal (Real.exp (2 * siteNorm z)), ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun z => ?_
    rw [Equiv.subLeft_apply]
    split_ifs with h1 h2 h2
    · exact zero_le
    · exact zero_le
    · exact absurd (by rwa [← sub_eq_zero.1 h2]) h1
    · rw [mul_left_comm, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))]
      refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
      have h3 : siteNorm z ≤ siteNorm u + siteNorm (u - z) := by
        have h4 := norm_sub_le (siteToSpace u) (siteToSpace (u - z))
        rw [← siteToSpace_sub, sub_sub_cancel] at h4
        exact h4
      refine (weight_le hs (le_siteNorm_of_notMem h1) h3).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity))
      have := mul_le_mul_of_nonneg_right hs1 (FiniteSet.siteNorm_nonneg (u - z))
      linarith
  calc exitWeight g (-lam) J (box m) (fun x => Real.exp (c / r * siteNorm x))
      ≤ ∑ u ∈ box m, ENNReal.ofReal (twoPoint (criticalCutLaw ε g r 0) u) *
          (ENNReal.ofReal (Real.exp (-(c / r * m))) * ENNReal.ofReal (Real.exp (2 * (c / r) * siteNorm u)) * ENNReal.ofReal C) := by
        unfold exitWeight
        refine sum_le_sum fun u hu => mul_le_mul' (ENNReal.ofReal_le_ofReal (box_le_critical hε hgb hlam hr0 _ u)) (le_trans (le_of_eq ?_) (hrow u hu))
        exact tsum_congr fun z => by split_ifs <;> rfl
    _ = ENNReal.ofReal (Real.exp (-(c / r * m))) * ((∑ u ∈ box m, ENNReal.ofReal (twoPoint (criticalCutLaw ε g r 0) u) * ENNReal.ofReal (Real.exp (2 * (c / r) * siteNorm u))) *
          ENNReal.ofReal C) := by
        rw [sum_mul, mul_sum]
        exact sum_congr rfl fun u _ => by ring
    _ ≤ _ := mul_le_mul_right (mul_le_mul_left ((ENNReal.sum_le_tsum _).trans hB) _) _

/-- **(e.vol.tail)** Close to criticality the two-point function of the torus decays at the absolute rate `c/r`, for all `r` in a compact interval. -/
theorem exists_tail (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hg : 0 < g) {a b : ℝ} (ha : 1 ≤ a) {c C₀ : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hC₀ : 0 ≤ C₀)
    (H : ∀ r ∈ Set.Icc a b, (Summable fun x : Site => Real.exp (2 * c * siteNorm x / r) * twoPoint (criticalCutLaw ε g r 0) x) ∧
      ∑' x : Site, Real.exp (2 * c * siteNorm x / r) * twoPoint (criticalCutLaw ε g r 0) x ≤ C₀ * r ^ alphaExp ε) :
    CloseToCriticality ε g fun lam n => ∀ r ∈ Set.Icc a b,
      ∑ x : TorusSite n, Real.exp (c * torusNorm x / r) * twoPoint (torusCutLaw n ε g lam r 0) x ≤ 2 * C₀ * r ^ alphaExp ε := by
  obtain ⟨C, hC0, hC⟩ := exists_kernel_bound b
  have hgc := Threshold.isFerroParam_criticalMass hε hg
  have hα : 0 ≤ alphaExp ε := by unfold alphaExp; linarith [hε.1]
  obtain ⟨m, hm⟩ : ∃ m : ℕ, Real.exp (-(c / b * m)) * (C₀ * b ^ alphaExp ε * C) ≤ 1 / 2 ∨ b < a := by
    rcases lt_or_ge b a with hab | hab
    · exact ⟨0, Or.inr hab⟩
    have hb : 0 < b := one_pos.trans_le (ha.trans hab)
    have h1 : Tendsto (fun m : ℕ => Real.exp (-(c / b * m)) * (C₀ * b ^ alphaExp ε * C)) atTop (𝓝 (0 * (C₀ * b ^ alphaExp ε * C))) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (div_pos hc hb))).mul_const _
    rw [zero_mul] at h1
    obtain ⟨m, hm⟩ := (h1.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)).exists
    exact ⟨m, Or.inl hm⟩
  have e1 := (LocalLimits.tendsto_criticalLimit_fst (ε := ε) (g := g)).eventually eventually_mem_nhdsWithin
  have e2 := ((LocalLimits.tendsto_criticalLimit_fst (ε := ε) (g := g)).mono_right nhdsWithin_le_nhds).eventually (Threshold.eventually_isFerroParam hgc)
  have e3 := (LocalLimits.tendsto_criticalLimit_snd (ε := ε) (g := g)).eventually (eventually_ge_atTop (2 * m + 1))
  filter_upwards [e1, e2, e3] with q hq1 hq2 hq3 r hr
  have hlam : criticalMass ε g ≤ q.1 := le_of_lt hq1
  have hr1 : 1 ≤ r := ha.trans hr.1
  have hr0 : 0 < r := one_pos.trans_le hr1
  have hR := ENNReal.ofReal_pos.2 hr0
  have hb : 0 < b := hr0.trans_le hr.2
  have hrα : 0 < r ^ alphaExp ε := Real.rpow_pos_of_pos hr0 _
  have hJc := ((interactionIncreases ε hε (criticalMass ε g)).1 _ hR).1
  have hG0 (x : Site) : 0 ≤ twoPoint (criticalCutLaw ε g r 0) x := by
    rw [critical_eq hr0]
    exact Sources.pairMoment_freeState_nonneg hgc hJc 0 x
  obtain ⟨s1, s2⟩ := H r hr
  have hB : ∑' u : Site, ENNReal.ofReal (twoPoint (criticalCutLaw ε g r 0) u) * ENNReal.ofReal (Real.exp (2 * (c / r) * siteNorm u)) ≤ ENNReal.ofReal (C₀ * r ^ alphaExp ε) := by
    refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal s2)
    rw [ENNReal.ofReal_tsum_of_nonneg (fun x => mul_nonneg (Real.exp_pos _).le (hG0 x)) s1]
    refine tsum_congr fun u => ?_
    rw [← ENNReal.ofReal_mul (hG0 u), mul_comm (twoPoint _ u)]
    congr 3
    ring
  have hm' := hm.resolve_right (not_lt.2 (hr.1.trans hr.2))
  have hρ : exitWeight g (-q.1) (cutInteraction ε q.1 (ENNReal.ofReal r)) (box m) (fun x => Real.exp (c / r * siteNorm x)) ≤ ENNReal.ofReal (1 / 2) := by
    refine (exitWeight_le hε hq2 hlam hr1 hc.le hc1 (hC ε hε q.1 r hr0 hr.2) hB m).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ hm')
    have h1 : r ^ alphaExp ε ≤ b ^ alphaExp ε := Real.rpow_le_rpow hr0.le hr.2 hα
    have h2 : c / b ≤ c / r := div_le_div_of_nonneg_left hc.le hr0 hr.2
    gcongr
  have h0 : (0 : Site) ∈ box m := Fintype.mem_piFinset.2 fun k => by simp
  have hρ1 := hρ.trans_lt (by rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (by norm_num) : ENNReal.ofReal (1 / 2) < 1)
  have key := FiniteSet.torus_sum_le (N := q.2) hε hq2 hR h0 (div_nonneg hc.le hr0.le) (FiniteSet.embedsInTorus_of_cube fun x hx => FiniteSet.inTorusCube_of_mem_box hq3 hx) hρ1
  have h5 : (1 - exitWeight g (-q.1) (cutInteraction ε q.1 (ENNReal.ofReal r)) (box m) (fun x => Real.exp (c / r * siteNorm x)))⁻¹ ≤ ENNReal.ofReal 2 := by
    have h6 : ENNReal.ofReal (1 / 2) ≤ 1 - exitWeight g (-q.1) (cutInteraction ε q.1 (ENNReal.ofReal r)) (box m) (fun x => Real.exp (c / r * siteNorm x)) := by
      refine le_trans (le_of_eq ?_) (tsub_le_tsub_left hρ 1)
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]
      norm_num
    refine (ENNReal.inv_le_inv.2 h6).trans_eq ?_
    rw [← ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  have h7 : ∑ x ∈ box m, ENNReal.ofReal (twoPoint (cutBoxLaw ε g q.1 (ENNReal.ofReal r) (box m)) x) * ENNReal.ofReal (Real.exp (c / r * siteNorm x)) ≤ ENNReal.ofReal (C₀ * r ^ alphaExp ε) := by
    refine le_trans (sum_le_sum fun x _ => mul_le_mul' (ENNReal.ofReal_le_ofReal (box_le_critical hε hq2 hlam hr0 _ x)) (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)))
      ((ENNReal.sum_le_tsum _).trans hB)
    have := mul_nonneg (div_nonneg hc.le hr0.le) (FiniteSet.siteNorm_nonneg x)
    linarith
  have h8 := key.trans (mul_le_mul' h5 h7)
  have hT (x : TorusSite q.2) : 0 ≤ twoPoint (torusCutLawTop q.2 ε g q.1 (ENNReal.ofReal r) 0) x := FiniteSet.torus_pairMoment_nonneg hε hq2 hR 0 x
  have eT : torusCutLawTop q.2 ε g q.1 (ENNReal.ofReal r) 0 = torusCutLaw q.2 ε g q.1 r 0 := by
    simp [torusCutLawTop, torusCutKernelTop, ENNReal.toReal_ofReal hr0.le]
  rw [← ENNReal.ofReal_mul zero_le_two, ← mul_assoc] at h8
  simp only [← ENNReal.ofReal_mul (hT _)] at h8
  rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => mul_nonneg (hT x) (Real.exp_pos _).le, ENNReal.ofReal_le_ofReal_iff (by positivity), eT] at h8
  refine le_trans (le_of_eq (sum_congr rfl fun x _ => ?_)) h8
  rw [mul_comm]
  congr 2
  ring

end Phi44Eps.Proofs.GoodTori
