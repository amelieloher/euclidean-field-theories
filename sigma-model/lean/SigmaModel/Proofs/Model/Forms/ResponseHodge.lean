module

public import SigmaModel.Statements.Model.ResponseDual
import SigmaModel.Proofs.Model.Forms.ExactGraph
import SigmaModel.Proofs.FormCalc.Response.Response
import SigmaModel.Proofs.Bg.Forms.Penalty.LinkGradient
import SigmaModel.Proofs.Bg.Forms.Penalty.LinkCosts
import SigmaModel.Proofs.Bg.Forms.Penalty.ConstantSpeed
import SigmaModel.Proofs.Bg.Forms.Complexify.Proof
import SigmaModel.Proofs.Bg.Forms.Links.LinkFields
import SigmaModel.Proofs.Bg.Forms.Graph.ExtGraphComplex

/-! The response as the sum of the real Hodge pairings, L420, L4725–L4729, L6275–L6279. -/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel
open Bg FormCalc Bg.FormComplexify Bg.FormLinks

namespace ModelForms

variable {ι : Type} [Fintype ι] {n : ℕ} {ν : Measure (Config ι n)} [IsFiniteMeasure ν]

private theorem hodge_exact_norm (𝕜 : Type) [RCLike 𝕜] (w : ι → ℝ)
    {U : FormSp 𝕜 ν 0} {T : FormSp 𝕜 ν 1}
    (hT : WithLp.toLp 2 (U, T) ∈ extGraph 𝕜 ν w 0) :
    ‖minPair (hodgeGraph 𝕜 ν w 0) T‖ ^ 2 =
      ‖(minPair (extGraph 𝕜 ν w 0) U).snd‖ ^ 2 +
        ‖U - (minPair (extGraph 𝕜 ν w 0) U).fst‖ ^ 2 := by
  let : (jointGraph 𝕜 (extGraph 𝕜 ν w 0) (extGraph 𝕜 ν w 1)).HasOrthogonalProjection :=
    inferInstanceAs ((hodgeGraph 𝕜 ν w 0).HasOrthogonalProjection)
  exact exact_minPair_norm (extGraph 𝕜 ν w 0) (extGraph 𝕜 ν w 1)
    (ExtGraphComplex.proof 𝕜 ι n 0 ν w).1 hT

private theorem exact_hodge_split (w : ι → ℝ)
    (V : FormSp ℝ ν 0 × FormSp ℝ ν 0) (T : FormSp ℝ ν 1 × FormSp ℝ ν 1)
    (hT : WithLp.toLp 2 (combine V, combine T) ∈ extGraph ℂ ν w 0) :
    ‖minPair (hodgeGraph ℂ ν w 0) (combine T)‖ ^ 2 =
      ‖minPair (hodgeGraph ℝ ν w 0) T.1‖ ^ 2 + ‖minPair (hodgeGraph ℝ ν w 0) T.2‖ ^ 2 := by
  obtain ⟨C, _, hCae, hnorm, hgraph⟩ := FormComplexify.proof ι n 0 ν
  have hC (p : ℕ) (W : FormSp ℝ ν p × FormSp ℝ ν p) : C p W = combine W := by
    apply form_ext
    filter_upwards [hCae p W, combine_ae W] with q h₁ h₂ I
    exact (h₁ I).trans (h₂ I).symm
  simp only [hC] at hnorm hgraph
  obtain ⟨h₁, h₂⟩ := (hgraph w V T).1.1 hT
  rw [hodge_exact_norm ℂ w hT, hodge_exact_norm ℝ w h₁, hodge_exact_norm ℝ w h₂]
  rw [(hgraph w V T).2.2]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd]
  rw [← combine_sub, hnorm, hnorm]
  change _ + (‖V.1 - (minPair (extGraph ℝ ν w 0) V.1).fst‖ ^ 2 +
    ‖V.2 - (minPair (extGraph ℝ ν w 0) V.2).fst‖ ^ 2) = _
  ring

omit [IsFiniteMeasure ν] in
private theorem function_class_eq (J : FunL2 ν ≃ₗᵢ[ℂ] FormSp ℂ ν 0)
    (u : FunL2 ν) {X : Config ι n → ℂ} (hX : u =ᵐ[ν] X)
    (hJ : ∀ᵐ q ∂ν, ∀ I, (J u : Config ι n → Arr ℂ ι n 0) q I = u q) :
    J u = funCls ν X := by
  have hval : ⇑(J u).val =ᵐ[ν] fun q => arr (funArr (X q)) := by
    filter_upwards [hJ, hX] with q hq hx
    ext I
    change (J u : Config ι n → Arr ℂ ι n 0) q I = _
    rw [hq, hx]
    simp [arr, funArr]
  have hmem₀ : MemLp (⇑(J u).val) 2 ν := Lp.memLp _
  have hmem := MemLp.ae_eq hval hmem₀
  have hLp : hmem.toLp _ = (J u).val := Lp.ext (hmem.coeFn_toLp.trans hval.symm)
  unfold funCls cls
  rw [dite_eq_left hmem, hLp, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

omit [IsFiniteMeasure ν] in
private theorem hodge_congr {U W : Config ι n → ι → Amb n}
    (h : U =ᵐ[ν] W) (s : ℝ) : hodgePairing ν s U = hodgePairing ν s W := by
  unfold hodgePairing
  congr 1
  ext c
  have he (a : Config ι n → ι → Amb n) :
      (∫ q, ∑ x, ⟪U q x, a q x⟫_ℝ ∂ν) = ∫ q, ∑ x, ⟪W q x, a q x⟫_ℝ ∂ν :=
    integral_congr_ae (h.mono fun q hq =>
      congrArg (fun u : ι → Amb n => ∑ x, ⟪u x, a q x⟫_ℝ) hq)
  simp only [he]

variable [MeasurableSpace ι] [MeasurableSingletonClass ι]

omit [IsFiniteMeasure ν] [MeasurableSingletonClass ι] in
private theorem gradient_parts_ae (D : FormL2 ν) (T : FormSp ℂ ν 1)
    (hD : ∀ᵐ z ∂ν.prod Measure.count, ∀ i,
      D z i = T.val z.1 (fun _ => (z.2, i)))
    (Vr Vi : FormSp ℝ ν 1) (hT : T = combine (Vr, Vi))
    (Wr Wi : Config ι n → ι → Amb n) (hr : IsOneForm ν Wr) (hi : IsOneForm ν Wi)
    (hVr : Vr = oneCls ℝ ν Wr) (hVi : Vi = oneCls ℝ ν Wi) :
    (fun q x => WithLp.toLp 2 fun i => (D (q, x) i).re) =ᵐ[ν] Wr ∧
    (fun q x => WithLp.toLp 2 fun i => (D (q, x) i).im) =ᵐ[ν] Wi := by
  have hD' : ∀ᵐ q ∂ν, ∀ x i, D (q, x) i = T.val q (fun _ => (x, i)) :=
    (Measure.ae_ae_of_ae_prod hD).mono fun q hq => Measure.ae_count_iff.mp hq
  rw [hT] at hD'
  have hr' := one_isClass hr
  have hi' := one_isClass hi
  rw [← hVr] at hr'
  rw [← hVi] at hi'
  have h : ∀ᵐ q ∂ν, ∀ x i, D (q, x) i = (Wr q x i : ℂ) + Complex.I * (Wi q x i : ℂ) := by
    filter_upwards [hD', combine_ae (Vr, Vi), hr', hi'] with q hq ht hwr hwi x i
    rw [hq, ht]
    change (Vr.val q _ : ℂ) + Complex.I * (Vi.val q _ : ℂ) = _
    rw [hwr, hwi]
    simp [arr, oneArr]
  exact ⟨h.mono fun q hq => by
    funext x
    apply PiLp.ext
    intro i
    change (D (q, x) i).re = Wr q x i
    rw [hq]
    simp [Complex.mul_re],
    h.mono fun q hq => by
      funext x
      apply PiLp.ext
      intro i
      change (D (q, x) i).im = Wi q x i
      rw [hq]
      simp [Complex.mul_im]⟩

private theorem response_hodge (hcard : 0 < Fintype.card ι)
    (p : WithLp 2 (FunL2 ν × FormL2 ν)) (hp : p ∈ gradGraph ν)
    (X : Config ι n → ℂ) (hX : p.fst =ᵐ[ν] X) {z : ℝ} (hz : 0 < z) :
    responseMin ν X z =
      hodgePairing ν z⁻¹ (fun q x => WithLp.toLp 2 fun i => (p.snd (q, x) i).re) +
      hodgePairing ν z⁻¹ (fun q x => WithLp.toLp 2 fun i => (p.snd (q, x) i).im) := by
  obtain ⟨J₀, J₁, hJ₀, hJ₁, hG, _, _⟩ := LinkGradient.proof ι n ν
  obtain ⟨T, hT, hmem⟩ := (hG p.fst p.snd).1 hp
  have hF := function_class_eq J₀ p.fst hX (hJ₀ p.fst)
  rw [hF] at hmem
  have hXmem : MemLp X 2 ν := MemLp.ae_eq hX (Lp.memLp p.fst)
  have hr := (FormCalc.ResponseForms.proof ι n ν X hXmem T hmem z hz).2.2.2
  let c := (√z)⁻¹
  have hc : c ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.2 hz)
  obtain ⟨Vr, hVr⟩ := combine_bijective.surjective
    (((c⁻¹ : ℝ) : ℂ) • (funCls ν X : FormSp ℂ ν 0))
  obtain ⟨Tr, hTr⟩ := combine_bijective.surjective T
  have hscaled := (Penalty.constSpeed_mem_iff c hc (funCls ν X) T).1 hmem
  have hscaled' : WithLp.toLp 2 (combine Vr, combine Tr) ∈
      extGraph ℂ ν (fun _ => c) 0 := by
    rw [hVr, hTr]
    have hh := (extGraph ℂ ν (fun _ => c) 0).smul_mem ((c⁻¹ : ℝ) : ℂ) hscaled
    change WithLp.toLp 2 (((c⁻¹ : ℝ) : ℂ) • funCls ν X,
      ((c⁻¹ : ℝ) : ℂ) • ((c : ℂ) • T)) ∈ extGraph ℂ ν (fun _ => c) 0 at hh
    rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hc, Complex.ofReal_one, one_smul] at hh
    exact hh
  have hs := exact_hodge_split (fun _ => c) Vr Tr hscaled'
  obtain ⟨_, _, _, hrep, _, _⟩ := LinkFields.proof ι n ν
  obtain ⟨Wr, hrW, hWr⟩ := hrep Tr.1
  obtain ⟨Wi, hiW, hWi⟩ := hrep Tr.2
  have hparts := gradient_parts_ae p.snd T (by rw [hT]; exact hJ₁ T) Tr.1 Tr.2 hTr.symm
    Wr Wi hrW hiW hWr hWi
  rw [hodge_congr hparts.1, hodge_congr hparts.2]
  have hlink := (LinkCosts.proof ι n ν hcard).2
  rw [hlink _ hrW _ (inv_pos.mpr hz), hlink _ hiW _ (inv_pos.mpr hz), ← hWr, ← hWi]
  have hspeed (V : FormSp ℝ ν 1) :
      ‖minPair (hodgeGraph ℝ ν (fun _ => √z⁻¹) 0) V‖ ^ 2 =
      ‖minPair (hodgeGraph ℝ ν (fun _ => c) 0) V‖ ^ 2 :=
    congrArg (fun d : ℝ => ‖minPair (hodgeGraph ℝ ν (fun _ => d) 0) V‖ ^ 2)
      (Real.sqrt_inv z)
  rw [hspeed, hspeed]
  rw [hr, ← hTr]
  exact hs

end ModelForms

theorem ResponseHodge.proof : ResponseHodge.Stmt := by
  intro n hn β hβ R _ hR μ p hp X hX z hz
  exact ModelForms.response_hodge Fintype.card_pos p hp X hX hz

end SigmaModel

