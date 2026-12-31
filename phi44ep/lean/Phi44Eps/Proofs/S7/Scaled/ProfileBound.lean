module

public import Phi44Eps.Statements.S7.FlowStatements
import Phi44Eps.Proofs.S5.Limits.Parameters
import Phi44Eps.Proofs.S7.Length.Proof
import Phi44Eps.Proofs.S7.Running.Derivative
import Phi44Eps.Proofs.S7.Running.Proof
import Phi44Eps.Proofs.S7.Running.Sums
import Phi44Eps.Proofs.S7.Series.Proof
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Termwise differentiation for the leading terms

The differentiation of the trees at lines 1887–1891 uses a common summable
bound on the profile and its length derivative in a neighbourhood of the
length in question. The bound comes from Proposition 7.1 at order two.
-/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.Scaled

variable {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}

private theorem finite_nearby (hp : IsFlowParam ε g lam) (hR : 0 < R)
    (hχ : cutSusceptibility ε g lam R < ⊤) :
    ∀ᶠ r in 𝓝 R, cutSusceptibility ε g lam r < ⊤ := by
  have he : ε ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨hp.1, hp.2.1.trans (by norm_num)⟩
  have hpos : ∀ᶠ r in 𝓝 R, 0 < r := lt_mem_nhds hR
  have hEq {r : ℝ} (hr : 0 < r) : chiTop ε g lam (ENNReal.ofReal r) = cutSusceptibility ε g lam r := by
    simp only [chiTop, cutKernelTop, ENNReal.ofReal_ne_top, ite_false, ENNReal.toReal_ofReal hr.le]
  have hparam : ParamsConverge (𝓝 R) (fun _ => ε) (fun _ => g) (fun _ => lam) ENNReal.ofReal ε g lam (ENNReal.ofReal R) := by
    refine ⟨hpos.mono fun r hr => ⟨he, hp.2.2, ENNReal.ofReal_pos.2 hr⟩, ⟨he, hp.2.2, ENNReal.ofReal_pos.2 hR⟩,
      tendsto_const_nhds, tendsto_const_nhds, ENNReal.continuous_ofReal.tendsto R, fun _ => tendsto_const_nhds, fun hg => ?_⟩
    simp only [hg, ite_true]
    exact tendsto_const_nhds
  have hfinite := (hEq hR).trans_lt hχ
  have hlim : Tendsto (fun r => chiTop ε g lam (ENNReal.ofReal r)) (𝓝 R) (𝓝 (chiTop ε g lam (ENNReal.ofReal R))) :=
    ((freeLawLimitsParameters ε g lam (ENNReal.ofReal R) hfinite).1 ℝ (𝓝 R) _ _ _ _ hparam).2.2.1.2.1
  filter_upwards [hlim.eventually (gt_mem_nhds hfinite), hpos] with r hr hpos
  exact (hEq hpos).symm.trans_lt hr

private def pinnedPair (z : Site) : PinnedFamily Site (2 * 1) := ⟨(![0, z] : Fin 2 → Site), fun i hi => by
  rw [show i = (0 : Fin 2) from Fin.ext hi]
  rfl⟩

private theorem pinnedPair_injective : Function.Injective pinnedPair := by
  intro a b h
  exact congrArg (fun x : PinnedFamily Site (2 * 1) => x.1 1) h

/-- A common summable bound for the profile and its first derivative near a finite length. -/
public theorem profile_local_bound (hp : IsFlowParam ε g lam) (hR : 0 < R)
    (hχ : cutSusceptibility ε g lam R < ⊤) :
    ∃ a b B, R ∈ Set.Ioo a b ∧ Summable B ∧
      ∀ r ∈ Set.Ioo a b, ∀ z, ‖profileWeight ε g lam r z‖ ≤ B z ∧
        ‖deriv (fun t => profileWeight ε g lam t z) r‖ ≤ B z ∧
        DifferentiableAt ℝ (fun t => profileWeight ε g lam t z) r := by
  let G (z : Site) (r : ℝ) := twoPoint (cutLaw ε g lam r 0) z
  let C := cutChi ε g lam
  have hrun := runningEquations ε g lam R hp hR hχ
  have hC : 0 < C R := hrun.1.chi_pos
  have hlow : ∀ᶠ r in 𝓝 R, C R / 2 < C r :=
    hrun.2.2.2.2.1.continuousAt.eventually (lt_mem_nhds (half_lt_self hC))
  have hev : ∀ᶠ r in 𝓝 R, 0 < r ∧ cutSusceptibility ε g lam r < ⊤ ∧ C R / 2 < C r :=
    (lt_mem_nhds hR).and ((finite_nearby hp hR hχ).and hlow)
  obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 hev
  let l := (a + R) / 2
  let u := (R + b) / 2
  have hl : l ∈ Set.Ioo a b := ⟨by dsimp [l]; linarith [hab.1], by dsimp [l]; linarith [hab.1, hab.2]⟩
  have hu : u ∈ Set.Ioo a b := ⟨by dsimp [u]; linarith [hab.1, hab.2], by dsimp [u]; linarith [hab.2]⟩
  have hRmem : R ∈ Set.Ioo l u := ⟨by dsimp [l]; linarith [hab.1], by dsimp [u]; linarith [hab.2]⟩
  have hs : Set.Ioo l u ⊆ Set.Ioo a b := fun _ h => ⟨hl.1.trans h.1, h.2.trans hu.2⟩
  have hpos := (hsub hl).1
  have hw : IsFlowWindow ε g lam (fun _ => 0) u 0 :=
    ⟨hp, ⟨fun _ => le_rfl, fun _ => rfl, summable_zero⟩, (hsub hu).1, (hsub hu).2.1, le_rfl, by simp⟩
  obtain ⟨c, hc, -, M, hM, hbound⟩ := flowEquationSeries ε g lam _ u 0 hw l
    ⟨hpos, hRmem.1.le.trans hRmem.2.le⟩ 1 le_rfl
  let D (z : Site) (r : ℝ) := r⁻¹ *
    insertionDeriv (fun a b => flowKernel ε r (a - b)) (cutLaw ε g lam r 0) (pinnedPair z).1
  have hd (z : Site) (r : ℝ) (hr : r ∈ Set.Ioo l u) : HasDerivAt (G z) (D z r) r := by
    obtain ⟨hr0, hrχ, -⟩ := hsub (hs hr)
    have h := flowEquationLength ε g lam r hp hr0 hrχ 1 le_rfl (pinnedPair z).1
    refine h.congr_of_eventuallyEq ((lt_mem_nhds hr0).mono fun t ht => ?_)
    have h' := (FlowRunning.cumulant_pair hp ht (pinnedPair z).1).trans
      (FlowRunning.pairMoment_cut hp ht ((pinnedPair z).1 0) ((pinnedPair z).1 1))
    change _ = twoPoint _ (z - 0) at h'
    rw [sub_zero] at h'
    exact h'.symm
  have hMinj : Function.Injective fun p : Site × Site × Site => (pinnedPair p.1, p.2) := by
    intro p q h
    exact Prod.ext (pinnedPair_injective (congrArg Prod.fst h)) (Prod.mk.inj h).2
  let N (z : Site) := l⁻¹ / 2 * ∑' p : Site × Site, M (pinnedPair z, p)
  have hN : Summable N := ((hM.comp_injective hMinj).prod).mul_left _
  have hDbound (z : Site) (r : ℝ) (hr : r ∈ Set.Ioo l u) : ‖D z r‖ ≤ N z := by
    have hterm (p : Site × Site) :
        ‖flowKernel ε r (p.1 - p.2) *
          (insertionPairs (cutLaw ε g lam r 0) (pinnedPair z).1 p.1 p.2 -
            signedCumulant (cutLaw ε g lam r 0) (attachSite (attachSite (pinnedPair z).1 p.1) p.2))‖ ≤
          M (pinnedPair z, p) := by
      have hh := hbound r ⟨hr.1.le, hr.2.le⟩ 0 ⟨le_rfl, le_rfl⟩ _ (Or.inr rfl) (pinnedPair z) p.1 p.2
      simp only [insertedLaw_zero] at hh
      rw [Real.norm_eq_abs, abs_mul]
      exact ((mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg _)).trans
        (le_mul_of_one_le_right (by positivity) (FlowRunning.one_le_weight hc _))).trans hh
    have hinv := inv_anti₀ hpos hr.1.le
    have hmain := tsum_of_norm_bounded (hM.prod_factor (pinnedPair z)).hasSum hterm
    unfold D N insertionDeriv
    rw [norm_mul, norm_mul, norm_inv, Real.norm_of_nonneg (hpos.trans hr.1).le,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), ← mul_assoc, div_eq_mul_inv]
    have hh := mul_le_mul (mul_le_mul_of_nonneg_right hinv (by norm_num : (0 : ℝ) ≤ 1 / 2))
      hmain (norm_nonneg _) (mul_nonneg (inv_nonneg.2 hpos.le) (by norm_num : (0 : ℝ) ≤ 1 / 2))
    simpa only [div_eq_mul_inv, one_mul] using hh
  have hN0 (z : Site) : 0 ≤ N z := (norm_nonneg _).trans (hDbound z R hRmem)
  have hGsum (r : ℝ) (hr : r ∈ Set.Ioo l u) : HasSum (fun z => G z r) (C r) := by
    obtain ⟨hr0, hrχ, -⟩ := hsub (hs hr)
    have hseries := (runningEquations ε g lam r hp hr0 hrχ).1
    simpa only [profileWeight, G, C, mul_div_cancel₀ _ hseries.chi_pos.ne', mul_one] using
      hseries.profile.2.mul_left (C r)
  have hCd (r : ℝ) (hr : r ∈ Set.Ioo l u) :
      HasDerivAt C (∑' z, D z r) r := by
    refine (hasDerivAt_tsum_of_isPreconnected hN isOpen_Ioo isPreconnected_Ioo hd hDbound
      hRmem (hGsum R hRmem).summable hr).congr_of_eventuallyEq ?_
    exact (show ∀ᶠ t in 𝓝 r, t ∈ Set.Ioo l u from Ioo_mem_nhds hr.1 hr.2).mono fun t ht => (hGsum t ht).tsum_eq.symm
  let E (z : Site) := ‖G z R‖ + (u - l) * N z
  have hE : Summable E := (hGsum R hRmem).summable.norm.add (hN.mul_left _)
  have hG (r : ℝ) (hr : r ∈ Set.Ioo l u) (z : Site) : ‖G z r‖ ≤ E z := by
    have hm := (convex_Ioo l u).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r hr => (hd z r hr).hasDerivWithinAt) (hDbound z) hRmem hr
    have hdist : ‖r - R‖ ≤ u - l := by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [hr.1, hRmem.2], by linarith [hr.2, hRmem.1]⟩
    calc
      ‖G z r‖ = ‖G z R + (G z r - G z R)‖ := by rw [add_sub_cancel]
      _ ≤ ‖G z R‖ + ‖G z r - G z R‖ := norm_add_le _ _
      _ ≤ E z := add_le_add_right (hm.trans ((mul_le_mul_of_nonneg_left hdist (hN0 z)).trans_eq (mul_comm _ _))) _
  let A := (C R / 2)⁻¹
  let S := ∑' z, N z
  have hA : 0 ≤ A := inv_nonneg.2 (half_pos hC).le
  have hS : 0 ≤ S := tsum_nonneg hN0
  let B (z : Site) := A * E z + (A * N z + A ^ 2 * S * E z)
  refine ⟨l, u, B, hRmem, (hE.mul_left A).add ((hN.mul_left A).add (hE.mul_left _)), fun r hr z => ?_⟩
  have hrC : C R / 2 < C r := (hsub (hs hr)).2.2
  have hrC0 := (half_pos hC).trans hrC
  have hinv : (C r)⁻¹ ≤ A := inv_anti₀ (half_pos hC) hrC.le
  have hnormC : ‖(C r)⁻¹‖ ≤ A := by rw [Real.norm_of_nonneg (inv_nonneg.2 hrC0.le)]; exact hinv
  have hEd : 0 ≤ E z := (norm_nonneg _).trans (hG r hr z)
  have hquot := (hd z r hr).mul ((hCd r hr).inv hrC0.ne')
  have hpderiv : HasDerivAt (fun t => profileWeight ε g lam t z)
      (D z r * (C r)⁻¹ + G z r * (-(∑' z, D z r) / (C r)^2)) r := by
    change HasDerivAt (fun t => G z t / C t) _ r
    rw [show (fun t => G z t / C t) = G z * C⁻¹ from funext fun _ => div_eq_mul_inv _ _]
    exact hquot
  refine ⟨?_, ?_, hpderiv.differentiableAt⟩
  · have hh : ‖profileWeight ε g lam r z‖ ≤ A * E z := by
      rw [profileWeight, div_eq_mul_inv, norm_mul, mul_comm]
      exact mul_le_mul hnormC (hG r hr z) (norm_nonneg _) hA
    exact hh.trans (le_add_of_nonneg_right (add_nonneg (mul_nonneg hA (hN0 z)) (mul_nonneg (mul_nonneg (sq_nonneg _) hS) hEd)))
  · rw [hpderiv.deriv]
    have hsum : ‖∑' z, D z r‖ ≤ S := tsum_of_norm_bounded hN.hasSum fun z => hDbound z r hr
    have h1 : ‖D z r * (C r)⁻¹‖ ≤ A * N z := by
      rw [norm_mul, mul_comm]
      exact mul_le_mul hnormC (hDbound z r hr) (norm_nonneg _) hA
    have h2 : ‖G z r * (-(∑' z, D z r) / C r ^ 2)‖ ≤ A ^ 2 * S * E z := by
      simp only [div_eq_mul_inv, ← inv_pow, norm_mul, norm_neg, norm_pow]
      calc
        _ ≤ E z * (S * A ^ 2) := by gcongr; exact hG r hr z
        _ = _ := by ring
    exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans (le_add_of_nonneg_left (mul_nonneg hA hEd)))

end Phi44Eps.Proofs.Scaled
