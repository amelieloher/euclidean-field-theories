module

public import Phi44.Statements.S1314.Columns
public import Phi44.Statements.S12.Integration
import Phi44.Proofs.S1314.HRes.Form
import Phi44.Proofs.S1314.HRes.Hessian
import Phi44.Proofs.S1314.HRes.Variational
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith

/-!
# Existence and uniqueness of the screened Helffer–Sjöstrand resolvent

The one-form identity at paper lines 5087–5091 gives nonnegativity.
The positive screen from line 5128 then controls the graph norm. Riesz
representation on the closed graph gives the weak resolvent.
-/

noncomputable section

open MeasureTheory Filter InnerProductSpace
open scoped ENNReal ComplexConjugate

namespace Phi44.Proofs

namespace HRes

variable {L : ℕ} [NeZero L]

private abbrev law (L : ℕ) [NeZero L] (mass g : ℝ) := gibbs (gibbsEnergy L mass g)

private abbrev energyGraph (mass g : ℝ) (hg : 0 < g) :=
  graph (gibbsEnergy L mass g) (hres_smoothGibbsEnergy mass g).continuous (hres_integrable_exp mass g hg)

private def values {μ : Measure (TorusField L)} (a : Ambient μ) :
    TorusField L → TorusSite L → ℂ :=
  fun z y => a (valIndex y) z

private def gradients {μ : Measure (TorusField L)} (a : Ambient μ) :
    TorusSite L → TorusField L → TorusSite L → ℂ :=
  fun y z x => a (gradIndex y x) z

private theorem graph_of_ae {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : (ι → ℝ) → ℝ} (hV : Continuous V) (hZ : Integrable (fun z => Real.exp (-V z)))
    (a : Ambient (gibbs V)) {u : (ι → ℝ) → ι → ℂ} {Gu : ι → (ι → ℝ) → ι → ℂ}
    (hu : ∀ y, IsWeakGrad (gibbs V) (fun z => u z y) (Gu y))
    (he : ∀ y, (fun z => a (valIndex y) z) =ᵐ[gibbs V] fun z => u z y)
    (hge : ∀ y x, (fun z => a (gradIndex y x) z) =ᵐ[gibbs V] fun z => Gu y z x)
    (hwe : ∀ y, (fun z => a (weightIndex y) z) =ᵐ[gibbs V] fun z => (z y : ℂ) * u z y) :
    a ∈ graph V hV hZ := by
  apply (hres_mem_graph hV hZ a).mpr
  intro y
  refine ⟨hres_weakGrad_congr hZ (he y).symm (fun x => (hge y x).symm) (hu y), ?_⟩
  filter_upwards [hwe y, he y] with z hw hv
  rw [hw, hv]

private theorem pack_mem (mass g : ℝ) (hg : 0 < g)
    {u : TorusField L → TorusSite L → ℂ} {Gu} (hu : HVecDomain (law L mass g) u Gu) :
    pack u Gu hu ∈ energyGraph (L := L) mass g hg := by
  refine graph_of_ae (V := gibbsEnergy L mass g) _ _ _ (u := u) (Gu := Gu)
    (fun y => (hu y).1) ?_ ?_ ?_
  · intro y
    rw [pack_val]
    exact (hu y).1.1.coeFn_toLp
  · intro y x
    rw [pack_grad]
    exact ((hu y).1.2.1 x).coeFn_toLp
  · intro y
    rw [pack_weight]
    exact (hu y).2.coeFn_toLp

private theorem unpack_domain (mass g : ℝ) (hg : 0 < g)
    (a : energyGraph (L := L) mass g hg) :
    HVecDomain (law L mass g) (values a.val) (gradients a.val) := by
  have h := (hres_mem_graph _ _ a.val).mp a.property
  exact fun y => ⟨(h y).1, (Lp.memLp (a.val (weightIndex y))).ae_eq (h y).2⟩

private theorem pack_unpack (mass g : ℝ) (hg : 0 < g)
    (a : energyGraph (L := L) mass g hg) :
    pack (values a.val) (gradients a.val) (unpack_domain mass g hg a) = a.val := by
  have h := (hres_mem_graph _ _ a.val).mp a.property
  apply PiLp.ext
  intro i
  rcases i with y | (⟨y, x⟩ | y)
  · change pack _ _ _ (valIndex y) = _
    rw [pack_val]
    exact Lp.ext (MemLp.coeFn_toLp _)
  · change pack _ _ _ (gradIndex y x) = _
    rw [pack_grad]
    exact Lp.ext (MemLp.coeFn_toLp _)
  · change pack _ _ _ (weightIndex y) = _
    rw [pack_weight]
    exact Lp.ext ((unpack_domain mass g hg a y).2.coeFn_toLp.trans (h y).2.symm)

omit [NeZero L] in
private theorem scalar_re_inner_sq {μ : Measure (TorusField L)} (a : Scalar μ) :
    (inner ℂ a a).re = ‖a‖ ^ 2 :=
  inner_self_eq_norm_sq (𝕜 := ℂ) a

private theorem form_nonneg (h : OneFormIdentity.Stmt) (mass g : ℝ) (hg : 0 < g)
    {u : TorusField L → TorusSite L → ℂ} {Gu}
    (hu : HVecDomain (law L mass g) u Gu) :
    0 ≤ (hForm (law L mass g) mass g u Gu u Gu).re := by
  have ⟨_, _, hi⟩ := h L mass g hg Finset.univ u (fun z y x => Gu y z x)
    (by simp) (fun y => (hu y).1)
  simp_rw [← hres_gibbsHessian_eq] at hi
  have hre := integral_re (𝕜 := ℂ) (hres_hessian_integrable mass g hu hu)
  change (∫ z, (∑ i, ∑ j, conj (u z i) * (gibbsHessian L mass g z i j : ℂ) * u z j).re
      ∂law L mass g) = (∫ z, ∑ i, ∑ j, conj (u z i) *
        (gibbsHessian L mass g z i j : ℂ) * u z j ∂law L mass g).re at hre
  rw [hForm, Complex.add_re, ← hre]
  have gradInt (i j : TorusSite L) :
      (∫⁻ z, ‖((hu i).1.2.1 j).toLp _ z‖ₑ ^ 2 ∂law L mass g).toReal =
        (∫⁻ z, ‖Gu i z j‖ₑ ^ 2 ∂law L mass g).toReal := by
    congr 1
    apply lintegral_congr_ae
    filter_upwards [((hu i).1.2.1 j).coeFn_toLp] with z hz
    rw [hz]
  have hgrad : (∑ i, l2InnerField (law L mass g) (Gu i) (Gu i)).re =
      ∑ i, ∑ j, (∫⁻ z, ‖Gu i z j‖ₑ ^ 2 ∂law L mass g).toReal := by
    simp_rw [hres_l2InnerField (fun x => (hu _).1.2.1 x) (fun x => (hu _).1.2.1 x),
      Complex.re_sum, scalar_re_inner_sq, hres_norm_sq, gradInt]
  rw [hgrad]
  have hpos : 0 ≤
      (sqNorm (torusGibbs L mass g) fun z =>
        ∑ i, (-Gu i z i + (sitePartial i (gibbsEnergy L mass g) z : ℂ) * u z i)).toReal +
      1 / 2 * ∑ i, ∑ j, (∫⁻ z, ‖Gu i z j - Gu j z i‖ₑ ^ 2 ∂torusGibbs L mass g).toReal := by
    positivity
  exact hi ▸ hpos

private def pair {μ : Measure (TorusField L)} (i j : Index (TorusSite L)) :
    Ambient μ →L⋆[ℂ] Ambient μ →L[ℂ] ℂ :=
  (innerSL ℂ).bilinearComp (PiLp.proj _ _ i) (PiLp.proj _ _ j)

private def screened {μ : Measure (TorusField L)} (mass g s : ℝ) :
    Ambient μ →L⋆[ℂ] Ambient μ →L[ℂ] ℂ :=
  (∑ i, ∑ j, pair (gradIndex i j) (gradIndex i j)) +
    (∑ i, ∑ j, (coeff L mass i j : ℂ) • pair (valIndex j) (valIndex i)) +
    (3 * g : ℝ) • (∑ i, pair (weightIndex i) (weightIndex i)) +
    (s : ℂ) • (∑ i, pair (valIndex i) (valIndex i))

private theorem screened_apply {μ : Measure (TorusField L)} (mass g s : ℝ) (a b : Ambient μ) :
    screened mass g s a b =
      (∑ i, ∑ j, inner ℂ (a (gradIndex i j)) (b (gradIndex i j))) +
      (∑ i, ∑ j, (coeff L mass i j : ℂ) * inner ℂ (a (valIndex j)) (b (valIndex i))) +
      (3 * g : ℝ) * (∑ i, inner ℂ (a (weightIndex i)) (b (weightIndex i))) +
      (s : ℂ) * ∑ i, inner ℂ (a (valIndex i)) (b (valIndex i)) := by
  simp only [screened, add_apply, sum_apply, smul_apply, smul_eq_mul, pair,
    ContinuousLinearMap.bilinearComp_apply, PiLp.proj_apply, innerSL_apply_apply, Complex.real_smul]

-- The test argument is linear in the form passed to Riesz representation.
private theorem screened_eq {μ : Measure (TorusField L)} (mass g s : ℝ)
    {v w : TorusField L → TorusSite L → ℂ} {Gv Gw}
    (hv : HVecDomain μ v Gv) (hw : HVecDomain μ w Gw) :
    screened mass g s (pack w Gw hw) (pack v Gv hv) =
      conj (hForm μ mass g v Gv w Gw + (s : ℂ) * l2InnerField μ v w) := by
  rw [screened_apply, hres_hForm mass g hv hw, hres_l2InnerField (fun i => (hv i).1.1)
    (fun i => (hw i).1.1)]
  simp only [map_add, map_mul, map_sum, inner_conj_symm, Complex.conj_ofReal, pack_val]

private def valSq {μ : Measure (TorusField L)} (a : Ambient μ) : ℝ :=
  ∑ i, ‖a (valIndex i)‖ ^ 2

private def gradSq {μ : Measure (TorusField L)} (a : Ambient μ) : ℝ :=
  ∑ i, ∑ j, ‖a (gradIndex i j)‖ ^ 2

private def weightSq {μ : Measure (TorusField L)} (a : Ambient μ) : ℝ :=
  ∑ i, ‖a (weightIndex i)‖ ^ 2

private def matCost (L : ℕ) [NeZero L] (mass : ℝ) : ℝ :=
  ∑ i, ∑ j, |coeff L mass i j|

private def matPart {μ : Measure (TorusField L)} (mass : ℝ) (a : Ambient μ) : ℝ :=
  ∑ i, ∑ j, coeff L mass i j * (inner ℂ (a (valIndex j)) (a (valIndex i))).re

private theorem ambient_sq {μ : Measure (TorusField L)} (a : Ambient μ) :
    ‖a‖ ^ 2 = valSq a + gradSq a + weightSq a := by
  simp only [PiLp.norm_sq_eq_of_L2, valSq, gradSq, weightSq, Index, Fintype.sum_sum_type,
    Fintype.sum_prod_type, valIndex, gradIndex, weightIndex]
  ring

private theorem screened_diagonal {μ : Measure (TorusField L)} (mass g s : ℝ) (a : Ambient μ) :
    (screened mass g s a a).re = gradSq a + matPart mass a + (3 * g) * weightSq a + s * valSq a := by
  simp only [screened_apply, Complex.add_re, Complex.re_ofReal_mul, Complex.re_sum,
    scalar_re_inner_sq, valSq, gradSq, weightSq, matPart]

private theorem mat_bound {μ : Measure (TorusField L)} (mass : ℝ) (a : Ambient μ) :
    -(matCost L mass * valSq a) ≤ matPart mass a := by
  have hsq (i : TorusSite L) : ‖a (valIndex i)‖ ^ 2 ≤ valSq a :=
    Finset.single_le_sum (fun j _ => sq_nonneg ‖a (valIndex j)‖) (Finset.mem_univ i)
  have hi (i j : TorusSite L) :
      |(inner ℂ (a (valIndex j)) (a (valIndex i))).re| ≤ valSq a := by
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    nlinarith only [hsq i, hsq j, sq_nonneg (‖a (valIndex i)‖ - ‖a (valIndex j)‖)]
  have ht (i j : TorusSite L) :
      (-(|coeff L mass i j| * valSq a)) ≤
        coeff L mass i j * (inner ℂ (a (valIndex j)) (a (valIndex i))).re := by
    exact (neg_le_neg (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hi i j) (abs_nonneg _))).trans
      (neg_abs_le _)
  simpa only [matPart, matCost, Finset.sum_neg_distrib, Finset.sum_mul] using
    Finset.sum_le_sum (fun i _ => Finset.sum_le_sum fun j _ => ht i j)

private theorem coercive (h : OneFormIdentity.Stmt) (mass g : ℝ) (hg : 0 < g)
    (s : ℝ) (hs : 0 < s) :
    ∃ c : ℝ, 0 < c ∧ ∀ a : energyGraph (L := L) mass g hg,
      c * ‖a‖ ^ 2 ≤ (screened mass g s a.val a.val).re := by
  let d := min 1 (3 * g)
  let C := matCost L mass
  have hd : 0 < d := lt_min zero_lt_one (by positivity)
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  let M := (1 + (d + C) / s)
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨d / M, div_pos hd hM, fun a => ?_⟩
  -- The one-form identity controls the value block through the positive screen.
  -- The Hessian splitting then controls the derivative and coordinate-weight blocks.
  let q := (screened mass g s a.val a.val).re
  have hv : s * valSq a.val ≤ q := by
    have hu := unpack_domain mass g hg a
    have hp := pack_unpack mass g hg a
    have he := congrArg Complex.re (screened_eq mass g s hu hu)
    rw [hp, Complex.conj_re, Complex.add_re, Complex.re_ofReal_mul,
      hres_l2InnerField (fun i => (hu i).1.1) (fun i => (hu i).1.1)] at he
    simp_rw [← pack_val _ _ hu, hp, Complex.re_sum, scalar_re_inner_sq] at he
    change s * valSq a.val ≤ (screened mass g s a.val a.val).re
    rw [he]
    exact le_add_of_nonneg_left (form_nonneg h mass g hg hu)
  have hdiag := screened_diagonal mass g s a.val
  have hmat := mat_bound mass a.val
  have hV : 0 ≤ valSq a.val := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hG : 0 ≤ gradSq a.val := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hW : 0 ≤ weightSq a.val := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hgrad := mul_le_mul_of_nonneg_right (min_le_left 1 (3 * g)) hG
  have hweight := mul_le_mul_of_nonneg_right (min_le_right 1 (3 * g)) hW
  have hsum : d * (valSq a.val + gradSq a.val + weightSq a.val) ≤ q + (d + C) * valSq a.val := by
    change q = _ at hdiag
    change -(C * valSq a.val) ≤ _ at hmat
    change d * gradSq a.val ≤ 1 * gradSq a.val at hgrad
    change d * weightSq a.val ≤ _ at hweight
    nlinarith only [hdiag, hmat, hgrad, hweight, mul_nonneg hs.le hV]
  have hscreen : valSq a.val ≤ q / s := (le_div_iff₀ hs).mpr (by simpa only [mul_comm] using hv)
  have hscale := mul_le_mul_of_nonneg_left hscreen (add_nonneg hd.le hC)
  change d / M * ‖a.val‖ ^ 2 ≤ q
  rw [ambient_sq, div_mul_eq_mul_div, div_le_iff₀ hM]
  calc
    _ ≤ q + (d + C) * valSq a.val := hsum
    _ ≤ q + (d + C) * (q / s) := add_le_add_right hscale q
    _ = q * M := by dsimp [M]; ring

private def forcing {μ : Measure (TorusField L)} (s : ℝ)
    (u' : TorusField L → TorusSite L → ℂ) (hu' : ∀ i, MemLp (fun z => u' z i) 2 μ) :
    Ambient μ →L[ℂ] ℂ :=
  (s : ℂ) • ∑ i, (innerSL ℂ ((hu' i).toLp _)).comp (PiLp.proj _ _ (valIndex i))

private theorem forcing_eq {μ : Measure (TorusField L)} (s : ℝ)
    {u' v : TorusField L → TorusSite L → ℂ}
    (hu' : ∀ i, MemLp (fun z => u' z i) 2 μ) {Gv} (hv : HVecDomain μ v Gv) :
    forcing s u' hu' (pack v Gv hv) = conj ((s : ℂ) * l2InnerField μ v u') := by
  rw [hres_l2InnerField (fun i => (hv i).1.1) hu']
  simp only [forcing, smul_apply, smul_eq_mul, sum_apply, ContinuousLinearMap.comp_apply,
    PiLp.proj_apply, innerSL_apply_apply, pack_val, map_mul, map_sum,
    Complex.conj_ofReal, inner_conj_symm]

private theorem resolve (h : OneFormIdentity.Stmt) (mass g : ℝ) (hg : 0 < g) (R : ℝ) (hR : 0 < R)
    (u' : TorusField L → TorusSite L → ℂ)
    (hu' : ∀ i, MemLp (fun z => u' z i) 2 (law L mass g)) :
    (∃ u Gu, IsHResolvent (law L mass g) mass g R u' u Gu) ∧
        ∀ u₁ Gu₁ u₂ Gu₂, IsHResolvent (law L mass g) mass g R u' u₁ Gu₁ →
          IsHResolvent (law L mass g) mass g R u' u₂ Gu₂ →
            ∀ y, (fun φ => u₁ φ y) =ᵐ[law L mass g] fun φ => u₂ φ y := by
  let G := energyGraph (L := L) mass g hg
  have : CompleteSpace G :=
    (hres_graph_closed (hres_smoothGibbsEnergy mass g).continuous
      (hres_integrable_exp mass g hg)).completeSpace_coe
  let s := (R ^ 2)⁻¹
  have hs : 0 < s := inv_pos.mpr (pow_pos hR _)
  let B := (screened mass g s).bilinearComp G.subtypeL G.subtypeL
  let F := (forcing s u' hu').comp G.subtypeL
  obtain ⟨c, hc, hco⟩ := coercive (L := L) h mass g hg s hs
  obtain ⟨a, ha, huniq⟩ := hres_variational B hc hco F
  have graph_eq {v w : TorusField L → TorusSite L → ℂ} {Gv Gw}
      (hv : HVecDomain (law L mass g) v Gv) (hw : HVecDomain (law L mass g) w Gw) :
      B ⟨pack w Gw hw, pack_mem mass g hg hw⟩ ⟨pack v Gv hv, pack_mem mass g hg hv⟩ =
        F ⟨pack v Gv hv, pack_mem mass g hg hv⟩ ↔
          hForm (law L mass g) mass g v Gv w Gw + (s : ℂ) * l2InnerField (law L mass g) v w =
            (s : ℂ) * l2InnerField (law L mass g) v u' := by
    change screened mass g s (pack w Gw hw) (pack v Gv hv) =
      forcing s u' hu' (pack v Gv hv) ↔ _
    rw [screened_eq mass g s hv hw, forcing_eq s hu' hv]
    exact (starRingEnd ℂ).injective.eq_iff
  constructor
  · have hd := unpack_domain mass g hg a
    refine ⟨values a.val, gradients a.val, hR, hu', hd, ?_⟩
    intro v Gv hv
    apply (graph_eq hv hd).mp
    have he : (⟨pack (values a.val) (gradients a.val) hd, pack_mem mass g hg hd⟩ : G) = a :=
      Subtype.ext (pack_unpack mass g hg a)
    rw [he]
    exact ha _
  · intro u₁ Gu₁ u₂ Gu₂ h₁ h₂ y
    have same {u : TorusField L → TorusSite L → ℂ} {Gu}
        (hu : IsHResolvent (law L mass g) mass g R u' u Gu) :
        (⟨pack u Gu hu.2.2.1, pack_mem mass g hg hu.2.2.1⟩ : G) = a := by
      apply huniq
      intro b
      have hb := unpack_domain mass g hg b
      have he : (⟨pack (values b.val) (gradients b.val) hb, pack_mem mass g hg hb⟩ : G) = b :=
        Subtype.ext (pack_unpack mass g hg b)
      rw [← he]
      exact (graph_eq hb hu.2.2.1).mpr (hu.2.2.2 _ _ hb)
    have he : pack u₁ Gu₁ h₁.2.2.1 (valIndex y) = pack u₂ Gu₂ h₂.2.2.1 (valIndex y) :=
      congrArg (fun b : G => b.val (valIndex y)) ((same h₁).trans (same h₂).symm)
    rw [pack_val, pack_val, MemLp.toLp_eq_toLp_iff] at he
    exact he

end HRes

/-- The resolvent at paper line 5128 exists and is unique modulo Gibbs null sets. -/
public theorem hResolventExistsUnique_of (h : OneFormIdentity.Stmt) :
    HResolventExistsUnique.Stmt := by
  intro L _ mass g hg R hR u' hu'
  exact HRes.resolve h mass g hg R hR u' hu'

end Phi44.Proofs
