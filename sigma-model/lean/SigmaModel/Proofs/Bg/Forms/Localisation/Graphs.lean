module

public import SigmaModel.Statements.Bg.Forms.Mixed
import SigmaModel.Proofs.Bg.Forms.Graph.ExtGraphClosed
import SigmaModel.Proofs.Bg.Forms.SiteSplit.Split
import SigmaModel.Proofs.Bg.Forms.Smoothing.Proof

/-!
# Site graphs for localisation

Recombination of site graphs and the resulting energy splitting (L4827–L4834, L5735).
The smooth exterior sum uses the argument from this repository's
`SigmaModel/Proofs/Bg/Forms/SiteSplit/Split.lean`.
-/

public section

open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace SigmaModel.Bg.Localisation

open FormCalc

variable {𝕜 ι : Type} [RCLike 𝕜] [Fintype ι] {n p : ℕ}
variable {U : (ι → Amb n) → ℝ}

private theorem adjoint_unique (hU : ContDiff ℝ (↑(⊤ : ℕ∞)) U) {w : ι → ℝ}
    {V : FormSp 𝕜 (expLaw U) (p + 1)} {f g : FormSp 𝕜 (expLaw U) p}
    (hf : GraphAdjoint (extGraph 𝕜 (expLaw U) w p) V f)
    (hg : GraphAdjoint (extGraph 𝕜 (expLaw U) w p) V g) : f = g := by
  apply (ExtGraphClosed.proof 𝕜 ι n p U hU w).2.1.eq_of_inner_left 𝕜
  rintro a ⟨b, hb⟩
  exact (hf _ hb).trans (hg _ hb).symm

private theorem exterior_unique (hU : ContDiff ℝ (↑(⊤ : ℕ∞)) U) {w : ι → ℝ}
    {V : FormSp 𝕜 (expLaw U) p} {T S : FormSp 𝕜 (expLaw U) (p + 1)}
    (hT : WithLp.toLp 2 (V, T) ∈ extGraph 𝕜 (expLaw U) w p)
    (hS : WithLp.toLp 2 (V, S) ∈ extGraph 𝕜 (expLaw U) w p) : T = S := by
  apply sub_eq_zero.mp
  apply (ExtGraphClosed.proof 𝕜 ι n p U hU w).1
  simpa only [← WithLp.toLp_sub, Prod.mk_sub_mk, sub_self] using
    (extGraph 𝕜 (expLaw U) w p).sub_mem hT hS

private theorem smooth_exterior_sum (a : Smooth 𝕜 ι n p) (w : ι → ℝ)
    (q : Config ι n) (I : Idx ι n (p + 1)) :
    a.ext w q I = ∑ x, (w x : 𝕜) * a.ext (siteSpeed x) q I := by
  classical
  unfold Smooth.ext
  simp_rw [Finset.mul_sum, mul_assoc, mul_left_comm ((w _ : ℝ) : 𝕜) ((-1 : 𝕜) ^ _)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul]
  simp [siteSpeed]

private theorem class_exterior_sum {ν : Measure (Config ι n)} [IsFiniteMeasure ν]
    (a : Smooth 𝕜 ι n p) (w : ι → ℝ) :
    cls ν (a.ext w) = ∑ x, (w x : 𝕜) • cls ν (a.ext (siteSpeed x)) := by
  apply Subtype.ext
  let C (x : ι) := (cls ν (a.ext (siteSpeed x))).val
  change (cls ν (a.ext w)).val =
    (formSpace 𝕜 ν (p + 1)).subtype (∑ x, (w x : 𝕜) • cls ν (a.ext (siteSpeed x)))
  rw [map_sum]
  change _ = ∑ x, (w x : 𝕜) • C x
  apply Lp.ext
  have hc x := ((SmoothFormClass.proof 𝕜 ι n p a x).2.2 ν).2.1
  have hsum : (∑ x, (w x : 𝕜) • C x : Lp _ 2 ν) =ᵐ[ν]
      ∑ x, (w x : 𝕜) • fun q => arr (a.ext (siteSpeed x) q) :=
    (Lp.coeFn_finsetSum _ _).trans (eventuallyEq_sum fun x _ =>
      (Lp.coeFn_smul _ _).trans ((hc (siteSpeed x)).fun_comp fun v => (w x : 𝕜) • v))
  filter_upwards [hc w, hsum] with q hq hs
  rw [hq, hs]
  apply PiLp.ext
  intro I
  simp only [Finset.sum_apply, WithLp.ofLp_sum, arr, WithLp.ofLp_toLp]
  rw [smooth_exterior_sum a w, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by
    change _ * ((w x : 𝕜) * _) = (w x : 𝕜) * (_ * _)
    ring


private theorem recombine_adjoint {ν : Measure (Config ι n)} [IsFiniteMeasure ν]
    (w : ι → ℝ) (V : FormSp 𝕜 ν (p + 1)) (f : ι → FormSp 𝕜 ν p)
    (hf : ∀ x, GraphAdjoint (extGraph 𝕜 ν (siteSpeed x) p) V (f x)) :
    GraphAdjoint (extGraph 𝕜 ν w p) V (∑ x, (w x : 𝕜) • f x) := by
  let E := FormSp 𝕜 ν p
  let F := FormSp 𝕜 ν (p + 1)
  let L : WithLp 2 (E × F) →L[𝕜] 𝕜 :=
    (innerSL 𝕜 (∑ x, (w x : 𝕜) • f x)).comp (WithLp.fstL 2 𝕜 E F) -
      (innerSL 𝕜 V).comp (WithLp.sndL 2 𝕜 E F)
  suffices h : extGraph 𝕜 ν w p ≤ L.ker by
    intro P hP
    exact sub_eq_zero.mp (h hP)
  apply Submodule.topologicalClosure_minimal _ _ L.isClosed_ker
  apply Submodule.span_le.mpr
  rintro P ⟨a, ha, hda⟩
  obtain ⟨hv, hd, -⟩ := (SmoothFormClass.proof 𝕜 ι n p a w).2.2 ν
  have hP₁ : P.fst = cls ν a.val := Subtype.ext (Lp.ext (ha.trans hv.symm))
  have hP₂ : P.snd = cls ν (a.ext w) := Subtype.ext (Lp.ext (hda.trans hd.symm))
  change ⟪∑ x, (w x : 𝕜) • f x, P.fst⟫_𝕜 - ⟪V, P.snd⟫_𝕜 = 0
  rw [sub_eq_zero, hP₁, hP₂, class_exterior_sum, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun x _ => ?_

  have he : ⟪f x, cls ν a.val⟫_𝕜 = ⟪V, cls ν (a.ext (siteSpeed x))⟫_𝕜 :=
    hf x _ (((SmoothFormClass.proof 𝕜 ι n p a (siteSpeed x)).2.2 ν).2.2)
  calc
    _ = (w x : 𝕜) * ⟪f x, cls ν a.val⟫_𝕜 :=
      (inner_smul_left (𝕜 := 𝕜) (f x) (cls ν a.val) (w x : 𝕜)).trans
        (congrArg (· * _) (RCLike.conj_ofReal (K := 𝕜) (w x)))
    _ = _ := (congrArg ((w x : 𝕜) * ·) he).trans
      (inner_smul_right (𝕜 := 𝕜) V (cls ν (a.ext (siteSpeed x))) (w x : 𝕜)).symm

private theorem recombine_exterior (hn : 2 ≤ n) (hU : ContDiff ℝ (↑(⊤ : ℕ∞)) U)
    (w : ι → ℝ) (V : FormSp 𝕜 (expLaw U) p) (T : ι → FormSp 𝕜 (expLaw U) (p + 1))
    (hT : ∀ x, WithLp.toLp 2 (V, T x) ∈ extGraph 𝕜 (expLaw U) (siteSpeed x) p) :
    WithLp.toLp 2 (V, ∑ x, (w x : 𝕜) • T x) ∈ extGraph 𝕜 (expLaw U) w p := by
  let := Codifferential.finite_expLaw hU.continuous
  obtain ⟨M, hM, hlim, hgraph⟩ := FormSmoothing.proof 𝕜 ι n hn U hU
  have hlimT := tendsto_finsetSum Finset.univ fun x (_ : x ∈ Finset.univ) =>
    tendsto_const_nhds.smul (hlim (p + 1) (T x)) (c := (w x : 𝕜))
  apply (Submodule.isClosed_topologicalClosure _).mem_of_tendsto
    (((WithLp.prodContinuousLinearEquiv 2 𝕜 _ _).symm.continuous.tendsto _).comp
      ((hlim p V).prodMk_nhds hlimT))
  refine .of_forall fun k => ?_
  obtain ⟨a, ha⟩ := hM p k V
  have hs (x) : M (p + 1) k (T x) = cls (expLaw U) (a.ext (siteSpeed x)) := by
    apply exterior_unique hU (V := cls (expLaw U) a.val)
    · rw [← ha]
      exact (hgraph p (siteSpeed x) V (T x)).1 (hT x) k
    · exact ((SmoothFormClass.proof 𝕜 ι n p a (siteSpeed x)).2.2 (expLaw U)).2.2
  change WithLp.toLp 2 (M p k V, ∑ x, (w x : 𝕜) • M (p + 1) k (T x)) ∈ _
  simp_rw [ha, hs]
  rw [← class_exterior_sum]
  exact ((SmoothFormClass.proof 𝕜 ι n p a w).2.2 (expLaw U)).2.2

/-- Reassemble the full graphs from their unit-site graphs. -/
theorem recombine_sites (hn : 2 ≤ n) (hU : ContDiff ℝ (↑(⊤ : ℕ∞)) U) (w : ι → ℝ) :
    let ν := expLaw U
    ∀ (V : FormSp 𝕜 ν (p + 1)) (f : ι → FormSp 𝕜 ν p)
      (T : ι → FormSp 𝕜 ν (p + 1 + 1)),
      (∀ x, GraphAdjoint (extGraph 𝕜 ν (siteSpeed x) p) V (f x)) →
      (∀ x, WithLp.toLp 2 (V, T x) ∈ extGraph 𝕜 ν (siteSpeed x) (p + 1)) →
      GraphAdjoint (extGraph 𝕜 ν w p) V (∑ x, (w x : 𝕜) • f x) ∧
        WithLp.toLp 2 (V, ∑ x, (w x : 𝕜) • T x) ∈ extGraph 𝕜 ν w (p + 1) := by
  let := Codifferential.finite_expLaw hU.continuous
  intro ν V f T hf hT
  exact ⟨recombine_adjoint w V f hf, recombine_exterior hn hU w V T hT⟩

open Classical in
/-- The energy splitting holds for any witnesses of the site graph relations. -/
theorem split_given_sites (hn : 2 ≤ n) (hU : ContDiff ℝ (↑(⊤ : ℕ∞)) U)
    (w : ι → ℝ) (hw : ∀ x, w x ≠ 0) :
    let ν := expLaw U
    ∀ (V : FormSp 𝕜 ν (p + 1)) (f : FormSp 𝕜 ν p) (T : FormSp 𝕜 ν (p + 1 + 1))
      (fs : ι → FormSp 𝕜 ν p) (Ts : ι → FormSp 𝕜 ν (p + 1 + 1)),
      GraphAdjoint (extGraph 𝕜 ν w p) V f →
      WithLp.toLp 2 (V, T) ∈ extGraph 𝕜 ν w (p + 1) →
      (∀ x, GraphAdjoint (extGraph 𝕜 ν (siteSpeed x) p) V (fs x)) →
      (∀ x, WithLp.toLp 2 (V, Ts x) ∈ extGraph 𝕜 ν (siteSpeed x) (p + 1)) →
      ‖f‖ ^ 2 + ‖T‖ ^ 2 = ∑ x, w x ^ 2 * (‖fs x‖ ^ 2 + ‖Ts x‖ ^ 2) +
        ∑ x, ∑ y, (if x = y then 0 else w x * w y) * RCLike.re (hessBlock U V x y) := by
  classical
  intro ν V f T fs Ts hf hT hfs hTs
  obtain ⟨f', T', h', _, _, _, hE⟩ := SiteSplit.proof 𝕜 ι n p hn U hU w hw V f T hf hT
  have he₁ : f' = fs := funext fun x => adjoint_unique hU (h' x).1 (hfs x)
  have he₂ : T' = Ts := funext fun x => exterior_unique hU (h' x).2 (hTs x)
  rw [he₁, he₂] at hE
  simpa only [ite_mul, zero_mul] using hE

end SigmaModel.Bg.Localisation
