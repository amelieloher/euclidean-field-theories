module

public import SigmaModel.Statements.Bg.Forms.Links
import Mathlib.Analysis.CStarAlgebra.Matrix
import SigmaModel.Proofs.Bg.Forms.Links.LinkFields
import SigmaModel.Proofs.Bg.Forms.Links.LinkRelations
import SigmaModel.Proofs.Bg.Forms.Links.SmoothGraph
import SigmaModel.Proofs.Bg.Forms.Penalty.ConstantSpeed

/-!
# Rotation costs and Hodge pairings

Proof of `Bg.LinkCosts` for the rotation cost at L369–L379 and the Hodge form
at L232–L239 and L400–L402.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.Bg

open FormCalc FormLinks

namespace Penalty

variable {ι : Type} [Fintype ι] {n : ℕ} {ν : Measure (Config ι n)} [IsFiniteMeasure ν]

private theorem rotation_isOneForm (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A) :
    IsOneForm ν (rotField A) := by
  let L : Amb n →L[ℝ] Amb n := Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) A
  constructor
  · intro x
    have hc : Continuous (fun q : Config ι n => rotField A q x) :=
      L.continuous.comp (continuous_subtype_val.comp (continuous_apply x))
    apply MemLp.of_bound hc.aestronglyMeasurable ‖L‖
    exact Filter.Eventually.of_forall fun q => by
      change ‖L (q x : Amb n)‖ ≤ ‖L‖
      simpa [show ‖(q x : Amb n)‖ = 1 from by simp] using L.le_opNorm (q x : Amb n)
  · intro q x
    have hstar : star A = -A := by
      change A.conjTranspose = -A
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, hA]
    have hL : L.adjoint = -L := by
      have h := map_star (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n)) A
      rw [hstar, map_neg, ContinuousLinearMap.star_eq_adjoint] at h
      exact h.symm
    let u : Amb n := q x
    change ⟪u, L u⟫_ℝ = 0
    have he := ContinuousLinearMap.adjoint_inner_right L u u
    rw [hL, neg_apply, inner_neg_right] at he
    linarith [real_inner_comm u (L u)]

omit [IsFiniteMeasure ν] in
private theorem oneFormSq_sub {U W : Config ι n → ι → Amb n} (hU : IsOneForm ν U)
    (hW : IsOneForm ν W) :
    oneFormSq ν (fun q x => U q x - W q x) = ‖oneCls ℝ ν U - oneCls ℝ ν W‖ ^ 2 := by
  have h : IsClass (oneCls ℝ ν U - oneCls ℝ ν W)
      (fun q => oneArr fun x i => (U q x - W q x) i) :=
    class_sub (one_isClass hU) (one_isClass hW)
  rw [← real_inner_self_eq_norm_sq, one_pairing h h]
  simp only [oneFormSq, real_inner_self_eq_norm_sq]

private theorem rotation_cost (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : IsOneForm ν (rotField A)) (hcard : 0 < (Fintype.card ι : ℝ)) {w : ℝ} (hw : 0 ≤ w) :
    (Fintype.card ι : ℝ) * rotCost ν w A =
      HilbertResidual.cost (extGraph ℝ ν (fun _ => 1) 1) w (oneCls ℝ ν (rotField A)) := by
  obtain ⟨_, htwo, _, hone_rep, htwo_rep, _⟩ := LinkFields.proof ι n ν
  have hrel := (LinkRelations.proof ι n ν).1
  let G := extGraph ℝ ν (fun _ => 1) 1
  let U := oneCls ℝ ν (rotField A)
  let S : Set ℝ := {c | ∃ T Z, GraphAdjoint G T Z ∧ c = ‖U - Z‖ ^ 2 + w * ‖T‖ ^ 2}
  let d : ℝ := Fintype.card ι
  have hS : S.Nonempty := ⟨_, 0, 0, fun _ _ => by simp, rfl⟩
  have hB : BddBelow S := ⟨0, by
    rintro _ ⟨T, Z, _, rfl⟩
    positivity⟩
  have he : {c | ∃ V W, IsCodiff ν V W ∧
      c = (oneFormSq ν (fun q x => rotField A q x - W q x) + w * twoFormSq ν V) / d} =
      (fun r => r / d) '' S := by
    ext c
    constructor
    · rintro ⟨V, W, hVW, rfl⟩
      refine ⟨_, ⟨twoCls ν V, oneCls ℝ ν W, (hrel _ _ hVW.1 hVW.2.1).1 hVW, rfl⟩, ?_⟩
      rw [oneFormSq_sub hA hVW.2.1, (htwo _ hVW.1).2]
    · rintro ⟨r, ⟨T, Z, hadj, rfl⟩, rfl⟩
      obtain ⟨V, hV, rfl⟩ := htwo_rep T
      obtain ⟨W, hW, rfl⟩ := hone_rep Z
      exact ⟨V, W, (hrel _ _ hV hW).2 hadj, by
        rw [oneFormSq_sub hA hW, (htwo _ hV).2]⟩
  change d * sInf _ = sInf S
  let e := OrderIso.mulLeft₀ d⁻¹ (inv_pos.mpr hcard)
  have hdiv : (fun r : ℝ => r / d) = e := by
    funext r
    change r / d = d⁻¹ * r
    rw [div_eq_mul_inv, mul_comm]
  rw [he, hdiv, ← e.map_csInf' hS hB]
  change d * (d⁻¹ * sInf S) = sInf S
  rw [← mul_assoc, mul_inv_cancel₀ hcard.ne', one_mul]

private theorem hodgeSpeed (c : ℝ) (hc : c ≠ 0) (V : FormSp ℝ ν 1)
    (F : FormSp ℝ ν 0) (T : FormSp ℝ ν 2) :
    (GraphAdjoint (extGraph ℝ ν (fun _ => 1) 0) V F ∧
      WithLp.toLp 2 (V, T) ∈ extGraph ℝ ν (fun _ => 1) 1) ↔
      WithLp.toLp 2 (V, WithLp.toLp 2 (c • F, c • T)) ∈
        hodgeGraph ℝ ν (fun _ => c) 0 := by
  change (_ ∧ _) ↔
    (GraphAdjoint (extGraph ℝ ν (fun _ => c) 0) V (c • F) ∧
      WithLp.toLp 2 (V, c • T) ∈ extGraph ℝ ν (fun _ => c) 1)
  rw [constSpeed_adjoint_iff c hc]
  refine and_congr ?_ (constSpeed_mem_iff c hc V T)
  constructor
  · intro h P hP
    change ⟪c • F, P.fst⟫_ℝ = ⟪c • V, P.snd⟫_ℝ
    rw [real_inner_smul_left F P.fst c, real_inner_smul_left V P.snd c, h P hP]
  · intro h P hP
    have he := h P hP
    change ⟪c • F, P.fst⟫_ℝ = ⟪c • V, P.snd⟫_ℝ at he
    rw [real_inner_smul_left F P.fst c, real_inner_smul_left V P.snd c, mul_right_inj' hc] at he
    exact he

private theorem projection_trial_eq {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (G : Submodule ℝ (WithLp 2 (E × F))) [G.HasOrthogonalProjection]
    (u : E) (v : WithLp 2 (E × F)) (hv : v ∈ G) :
    2 * ⟪u, v.fst⟫_ℝ - ‖v‖ ^ 2 = ‖minPair G u‖ ^ 2 - ‖minPair G u - v‖ ^ 2 := by
  have ho := G.starProjection_inner_eq_zero (WithLp.toLp 2 (u, 0)) v hv
  rw [inner_sub_left, sub_eq_zero, WithLp.prod_inner_apply, inner_zero_left, add_zero] at ho
  change ⟪u, v.fst⟫_ℝ = ⟪minPair G u, v⟫_ℝ at ho
  rw [norm_sub_sq_real, ← ho]
  ring

private theorem infimum_hodge {U : Config ι n → ι → Amb n} (hU : IsOneForm ν U)
    {s : ℝ} (hs : 0 < s) :
    hodgePairing ν s U =
      ‖minPair (hodgeGraph ℝ ν (fun _ => √s) 0) (oneCls ℝ ν U)‖ ^ 2 := by
  obtain ⟨hone, htwo, hinner, hone_rep, htwo_rep, hfun, hfun_rep⟩ := LinkFields.proof ι n ν
  obtain ⟨_, hext, hdiv⟩ := LinkRelations.proof ι n ν
  let c := Real.sqrt s
  have hc : 0 < c := Real.sqrt_pos.2 hs
  let G := hodgeGraph ℝ ν (fun _ => c) 0
  let u := oneCls ℝ ν U
  let m := minPair G u
  let E (v : WithLp 2 (FormSp ℝ ν 1 × PairSp ℝ ν 0)) : ℝ :=
    2 * ⟪u, v.fst⟫_ℝ - ‖v‖ ^ 2
  have he : {a | ∃ α b f, IsExterior ν α b ∧ IsDivergence ν α f ∧
      a = 2 * ∫ q, ∑ x, ⟪U q x, α q x⟫_ℝ ∂ν - oneFormSq ν α -
        s * (∫ q, f q ^ 2 ∂ν + twoFormSq ν b)} = E '' (G : Set _) := by
    have hval (α b f) (hα : IsOneForm ν α) (hb : IsTwoForm ν b) (hf : MemLp f 2 ν) :
        E (WithLp.toLp 2 (oneCls ℝ ν α, WithLp.toLp 2 (c • funCls ν f, c • twoCls ν b))) =
          2 * ∫ q, ∑ x, ⟪U q x, α q x⟫_ℝ ∂ν - oneFormSq ν α -
            s * (∫ q, f q ^ 2 ∂ν + twoFormSq ν b) := by
      simp only [E, WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd,
        norm_smul, Real.norm_eq_abs, abs_of_pos hc, mul_pow, Real.sq_sqrt hs.le, c]
      rw [hinner _ _ hU hα, (hone _ hα).2, (htwo _ hb).2, (hfun _ hf).2]
      ring
    ext a
    constructor
    · rintro ⟨α, b, f, hαb, hαf, rfl⟩
      have hV := (hext _ _ hαb.1 hαb.2.1).1 hαb
      have hF := (hdiv _ _ hαf.1 hαf.2.1).1 hαf
      exact ⟨_, (hodgeSpeed c hc.ne' _ _ _).1 ⟨hF, hV⟩, hval α b f hαb.1 hαb.2.1 hαf.2.1⟩
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨α, hα, hαv⟩ := hone_rep v.fst
      obtain ⟨b, hb, hbv⟩ := htwo_rep (c⁻¹ • v.snd.snd)
      obtain ⟨f, hf, hfv⟩ := hfun_rep (c⁻¹ • v.snd.fst)
      have hv' : WithLp.toLp 2 (oneCls ℝ ν α,
          WithLp.toLp 2 (c • funCls ν f, c • twoCls ν b)) = v := by
        rw [← hαv, ← hbv, ← hfv, smul_smul, smul_smul, mul_inv_cancel₀ hc.ne', one_smul, one_smul]
        rfl
      obtain ⟨hF, hV⟩ := (hodgeSpeed c hc.ne' _ _ _).2 (hv' ▸ hv)
      exact ⟨α, b, f, (hext _ _ hα hb).2 hV, (hdiv _ _ hα hf).2 hF, hv' ▸ hval α b f hα hb hf⟩
  have hm : m ∈ G := G.starProjection_apply_mem _
  have hmax : E m = ‖m‖ ^ 2 := by
    rw [show E m = ‖m‖ ^ 2 - ‖m - m‖ ^ 2 from projection_trial_eq G u m hm]
    simp
  have hupper : ∀ a ∈ E '' (G : Set _), a ≤ ‖m‖ ^ 2 := by
    rintro _ ⟨v, hv, rfl⟩
    rw [show E v = ‖m‖ ^ 2 - ‖m - v‖ ^ 2 from projection_trial_eq G u v hv]
    exact sub_le_self _ (sq_nonneg _)
  change sSup _ = ‖m‖ ^ 2
  rw [he]
  have hmem : ‖m‖ ^ 2 ∈ E '' (G : Set _) := ⟨m, hm, hmax⟩
  exact le_antisymm (csSup_le ⟨_, hmem⟩ hupper) (le_csSup ⟨_, hupper⟩ hmem)

end Penalty

theorem LinkCosts.proof : LinkCosts.Stmt := by
  intro ι _ n ν _ hcard
  constructor
  · intro A hA
    have h := Penalty.rotation_isOneForm (ν := ν) A hA
    exact ⟨h, fun _ hw => Penalty.rotation_cost A h (by exact_mod_cast hcard) hw⟩
  · intro U hU s hs
    exact Penalty.infimum_hodge hU hs

end SigmaModel.Bg
