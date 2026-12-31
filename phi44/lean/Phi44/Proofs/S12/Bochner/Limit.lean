module

public import Phi44.Proofs.S12.Bochner.Graph
public import Phi44.Proofs.S12.Bochner.Energy
import Phi44.Proofs.S12.Bochner.ClosedGradient
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Basic.ENNReal.BigOperators

/-! The Bochner identity extends to the full weak generator domain. -/

public section

open MeasureTheory Filter
open scoped ENNReal ContDiff Topology ComplexConjugate

namespace Phi44.Proofs.Bochner

open OneForm

variable {X : Type*} [Fintype X] [DecidableEq X]

private theorem hessian_cauchy {H : (X → ℝ) → ℝ}
    (hH : ContDiff ℝ ∞ H) (hd : HasGibbsDensity H)
    {M : ℝ} (hP : ∀ i j z, |secondPartial H i j z| ≤ M)
    {a : ℕ → (X → ℝ) → ℂ} (ha : ∀ n, ContDiff ℝ ∞ (a n)) (hc : ∀ n, HasCompactSupport (a n))
    {u : GraphSpace X (gibbsLaw H)}
    (ht : Tendsto (fun n => smoothGraph hH hd (a n) (ha n) (hc n)) atTop (𝓝 u))
    (i j : X) : CauchySeq (fun n => hessianLp hd (ha n) (hc n) i j) := by
  let : IsProbabilityMeasure (gibbsLaw H) := hd.isProbabilityMeasure
  let V := fun n => (smoothGraph hH hd (a n) (ha n) (hc n)).2.1
  let K := fun n => (smoothGraph hH hd (a n) (ha n) (hc n)).2.2
  let A := fun n i j => hessianLp hd (ha n) (hc n) i j
  have htV : Tendsto V atTop (𝓝 u.2.1) :=
    (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp ht
  have htK : Tendsto K atTop (𝓝 u.2.2) :=
    (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp ht
  have hdV : Tendsto (fun p : ℕ × ℕ => V p.1 - V p.2) atTop (𝓝 0) := by
    have hh := htV.prodMap htV
    rw [prod_atTop_atTop_eq, ← nhds_prod_eq] at hh
    have hw := (continuous_fst.sub continuous_snd).continuousAt.tendsto.comp hh
    simp only [Pi.sub_apply, sub_self] at hw
    exact hw
  have hdK : Tendsto (fun p : ℕ × ℕ => K p.1 - K p.2) atTop (𝓝 0) := by
    have hh := htK.prodMap htK
    rw [prod_atTop_atTop_eq, ← nhds_prod_eq] at hh
    have hw := (continuous_fst.sub continuous_snd).continuousAt.tendsto.comp hh
    simp only [Pi.sub_apply, sub_self] at hw
    exact hw
  have hcurv : Tendsto (fun p : ℕ × ℕ => curvature hH hP (V p.1 - V p.2)) atTop (𝓝 0) := by
    have hw := (curvature_continuous hH hP).continuousAt.tendsto.comp hdV
    rw [curvature_zero] at hw
    exact hw
  have hR : Tendsto (fun p : ℕ × ℕ => ‖K p.1 - K p.2‖ ^ 2 - curvature hH hP (V p.1 - V p.2))
      atTop (𝓝 0) := by
    simpa only [norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero] using
      (hdK.norm.pow 2).sub hcurv
  have hbound (p : ℕ × ℕ) : ‖A p.1 i j - A p.2 i j‖ ^ 2 ≤
      ‖K p.1 - K p.2‖ ^ 2 - curvature hH hP (V p.1 - V p.2) := by
    let b := a p.1 - a p.2
    have hb : ContDiff ℝ ∞ b := (ha p.1).sub (ha p.2)
    have hbc : HasCompactSupport b := (hc p.1).sub (hc p.2)
    have he : ‖(smoothGraph hH hd b hb hbc).2.2‖ ^ 2 =
        (∑ x, ∑ y, ‖hessianLp hd hb hbc x y‖ ^ 2) + curvature hH hP (smoothGraph hH hd b hb hbc).2.1 :=
      smooth_bochner hH hd hP hb hbc
    have he' : ‖K p.1 - K p.2‖ ^ 2 =
        (∑ x, ∑ y, ‖A p.1 x y - A p.2 x y‖ ^ 2) + curvature hH hP (V p.1 - V p.2) := by
      have hb₁ : smoothGraph hH hd b hb hbc =
          smoothGraph hH hd (a p.1) (ha p.1) (hc p.1) - smoothGraph hH hd (a p.2) (ha p.2) (hc p.2) :=
        smoothGraph_sub hH hd (ha p.1) (ha p.2) (hc p.1) (hc p.2)
      have hb₂ (x y : X) : hessianLp hd hb hbc x y = A p.1 x y - A p.2 x y :=
        hessianLp_sub hd (ha p.1) (ha p.2) (hc p.1) (hc p.2) x y
      simp only [hb₁, hb₂, Prod.snd_sub, Prod.fst_sub] at he
      exact he
    rw [he', add_sub_cancel_right]
    exact (Finset.single_le_sum (fun y _ => sq_nonneg ‖A p.1 i y - A p.2 i y‖) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun x _ => Finset.sum_nonneg fun y _ => sq_nonneg ‖A p.1 x y - A p.2 x y‖)
        (Finset.mem_univ i))
  have hs : Tendsto (fun p : ℕ × ℕ => ‖A p.1 i j - A p.2 i j‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun p => sq_nonneg _) hbound hR
  apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
  have hw : Tendsto (fun p : ℕ × ℕ => Real.sqrt (‖A p.1 i j - A p.2 i j‖ ^ 2)) atTop
      (𝓝 (Real.sqrt 0)) := Real.continuous_sqrt.continuousAt.tendsto.comp hs
  simpa only [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _), Real.sqrt_zero,
    dist_eq_norm, A] using hw

omit [Fintype X] [DecidableEq X] in
private theorem lintegralNormSq_ne_top {μ : Measure (X → ℝ)} {a : (X → ℝ) → ℂ}
    (ha : MemLp a 2 μ) : (∫⁻ z, ‖a z‖ₑ ^ 2 ∂μ) ≠ ⊤ := by
  rw [← ofRealIntegralSq ha]
  exact ENNReal.ofReal_ne_top

/-- Two integrations by parts for the scalar generator with bounded Hessian (paper lines 3853–3857). -/
theorem weighted_bochner {H : (X → ℝ) → ℝ} (hH : ContDiff ℝ ∞ H) (hd : HasGibbsDensity H)
    {M : ℝ} (hP : ∀ i j z, |secondPartial H i j z| ≤ M)
    {f h : (X → ℝ) → ℂ} {v : (X → ℝ) → X → ℂ} (hf : IsWeakGenerator (gibbsLaw H) f v h) :
    (∃ U : (X → ℝ) → X → X → ℂ, ∀ i, IsWeakGrad (gibbsLaw H) (fun z => v z i) (fun z j => U z i j)) ∧
    ∀ U : (X → ℝ) → X → X → ℂ,
      (∀ i, IsWeakGrad (gibbsLaw H) (fun z => v z i) (fun z j => U z i j)) →
      (sqNorm (gibbsLaw H) h).toReal =
        (∑ i, ∑ j, ∫⁻ z, ‖U z i j‖ₑ ^ 2 ∂gibbsLaw H).toReal +
          ∫ z, (∑ i, ∑ j, conj (v z i) * (secondPartial H i j z : ℂ) * v z j).re ∂gibbsLaw H := by
  let μ := gibbsLaw H
  let : IsProbabilityMeasure μ := hd.isProbabilityMeasure
  have hTrace (z : X → ℝ) : ∑ i, sitePartial i (sitePartial i H) z ≤ (Fintype.card X : ℝ) * M := by
    calc
      _ ≤ ∑ i : X, M := Finset.sum_le_sum fun i _ => (le_abs_self _).trans (hP i i z)
      _ = _ := by simp
  obtain ⟨a, ha, hc, ht⟩ := graph_approximation hH hd hTrace hf
  let V := fun n => (smoothGraph hH hd (a n) (ha n) (hc n)).2.1
  let K := fun n => (smoothGraph hH hd (a n) (ha n) (hc n)).2.2
  let A := fun n i j => hessianLp hd (ha n) (hc n) i j
  have htV : Tendsto V atTop (𝓝 (fun i => (hf.1.2.1 i).toLp (fun z => v z i))) :=
    (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp ht
  have htK : Tendsto K atTop (𝓝 (hf.2.1.toLp h)) :=
    (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp ht
  choose L hL using fun i j => cauchySeq_tendsto_of_complete (hessian_cauchy hH hd hP ha hc ht i j)
  let W := fun z i j => (L i j : Lp ℂ 2 μ) z
  have hW (i j : X) : MemLp (fun z => W z i j) 2 μ := Lp.memLp (L i j)
  have hw (i : X) : IsWeakGrad μ (fun z => v z i) (fun z j => W z i j) := by
    have hN (n : ℕ) : IsWeakGrad μ (partialAt (a n) i) (classicalGrad (partialAt (a n) i)) :=
      smoothWeakGrad (smoothPartial (ha n) i) (compactPartial (hc n) i)
    refine weakGrad_closed hH.continuous hd (hf.1.2.1 i) (hW i) hN (tendsto_pi_nhds.mp htV i) ?_
    intro j
    change Tendsto (fun n => A n i j) atTop (𝓝 ((hW i j).toLp (fun z => W z i j)))
    have he : (hW i j).toLp (fun z => W z i j) = L i j := Lp.toLp_coeFn _ _
    rw [he]
    exact hL i j
  refine ⟨⟨W, hw⟩, ?_⟩
  intro U hU
  have hEq (i j : X) : (fun z => U z i j) =ᵐ[μ] fun z => W z i j :=
    weakGrad_unique hH.continuous hd (hU i) (hw i) j
  have hRep (i j : X) :
      (∫⁻ z, ‖U z i j‖ₑ ^ 2 ∂μ) = ∫⁻ z, ‖W z i j‖ₑ ^ 2 ∂μ :=
    lintegral_congr_ae ((hEq i j).mono (fun _ hz => congrArg (fun c : ℂ => ‖c‖ₑ ^ 2) hz))
  have hFin (i : X) : (∑ j, ∫⁻ z, ‖W z i j‖ₑ ^ 2 ∂μ) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr (fun j _ => lintegralNormSq_ne_top (hW i j))
  have hpair (i j : X) : (∫⁻ z, ‖W z i j‖ₑ ^ 2 ∂μ).toReal = ‖L i j‖ ^ 2 := by
    have he : (hW i j).toLp (fun z => W z i j) = L i j := Lp.toLp_coeFn _ _
    rw [sqNormReal (hW i j), ← normSq_toLp (hW i j), he]
  have hsum (i : X) : (∑ j, ∫⁻ z, ‖W z i j‖ₑ ^ 2 ∂μ).toReal = ∑ j, ‖L i j‖ ^ 2 := by
    rw [ENNReal.toReal_sum (fun j _ => lintegralNormSq_ne_top (hW i j))]
    exact Finset.sum_congr rfl fun j _ => hpair i j
  have htot : (∑ i, ∑ j, ∫⁻ z, ‖U z i j‖ₑ ^ 2 ∂μ).toReal = ∑ i, ∑ j, ‖L i j‖ ^ 2 := by
    simp_rw [hRep]
    rw [ENNReal.toReal_sum (fun i _ => hFin i)]
    exact Finset.sum_congr rfl fun i _ => hsum i
  change (sqNorm μ h).toReal = (∑ i, ∑ j, ∫⁻ z, ‖U z i j‖ₑ ^ 2 ∂μ).toReal + _
  rw [htot, sqNorm, sqNormReal hf.2.1, ← normSq_toLp hf.2.1, ← curvature_integral hH hP hf.1.2.1]
  have hR := (tendsto_finsetSum Finset.univ fun i _ =>
    tendsto_finsetSum Finset.univ fun j _ => (hL i j).norm.pow 2).add
      ((curvature_continuous hH hP).continuousAt.tendsto.comp htV)
  have he (n : ℕ) : ‖K n‖ ^ 2 =
      (∑ i, ∑ j, ‖A n i j‖ ^ 2) + curvature hH hP (V n) :=
    smooth_bochner hH hd hP (ha n) (hc n)
  exact tendsto_nhds_unique (htK.norm.pow 2) (hR.congr fun n => (he n).symm)

end Phi44.Proofs.Bochner
