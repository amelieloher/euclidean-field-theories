module

public import SigmaModel.Statements.Bg.Forms.Mixed
import SigmaModel.Proofs.Bg.Forms.Mixed.SiteCodiff
import SigmaModel.Proofs.Bg.Forms.Codifferential.Restrict
import SigmaModel.Proofs.Bg.Forms.Classes.FieldClass

/-!
`Bg.MixedSmooth`, the weighted mixed-site identity on smooth real or complex
forms (L5456–L5467). The ordered component sum cancels the factorial ratio.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.Bg

open FormCalc Codifferential

namespace MixedSmooth

variable {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜] {n p : ℕ}

local notation "E" => (ι → Amb n)

private theorem codiff_restriction (U : E → ℝ) (w : ι → ℝ)
    {a b : Smooth 𝕜 ι n (p + 1)} (h : a.val = b.val) :
    a.codiff U w = b.codiff U w := by
  funext q I
  have hv (c : ι × Fin n) : a.val q (Fin.cons c I) = b.val q (Fin.cons c I) :=
    congrFun (congrFun h q) _
  have hd (c : ι × Fin n) :
      fderiv ℝ (a.coeff (Fin.cons c I)) (ambient q) (frame q c) =
        fderiv ℝ (b.coeff (Fin.cons c I)) (ambient q) (frame q c) := by
    have ha := (smooth_coeff a (Fin.cons c I)).differentiable (by simp) (ambient q)
    have hb := (smooth_coeff b (Fin.cons c I)).differentiable (by simp) (ambient q)
    have hz : ∀ r : Config ι n,
        (a.coeff (Fin.cons c I) - b.coeff (Fin.cons c I)) (ambient r) = 0 :=
      fun r => sub_eq_zero.mpr (congrFun (congrFun h r) _)
    have h' := fderiv_frame_eq_zero hz q c (ha.sub hb)
    rw [fderiv_sub ha hb, _root_.sub_apply] at h'
    exact sub_eq_zero.mp h'
  simp only [Smooth.codiff, hv, hd]

private theorem val_insertNth (a : Smooth 𝕜 ι n (p + 1)) (q : Config ι n)
    (k : Fin (p + 1)) (c : ι × Fin n) (I : Idx ι n p) :
    a.val q (k.insertNth c I) = (-1 : 𝕜)^k.val * a.val q (Fin.cons c I) := by
  have he : frame q ∘ k.insertNth c I = k.insertNth (frame q c) (frame q ∘ I) := by
    funext j
    exact Fin.succAboveCases k (by simp) (fun l => by simp) j
  change a.toFun (ambient q) (frame q ∘ k.insertNth c I) =
    _ * a.toFun (ambient q) (frame q ∘ Fin.cons c I)
  rw [he, frame_cons, ContinuousAlternatingMap.map_insertNth]
  simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]

private theorem sum_alternating_slot (a : Smooth 𝕜 ι n (p + 1)) (q : Config ι n)
    (F : (ι × Fin n) → Idx ι n p → 𝕜)
    (k : Fin (p + 1)) :
    ∑ J, star (a.val q J) * ((-1 : ℤ)^k.val • F (J k) (k.removeNth J)) =
      ∑ c, ∑ I, star (a.val q (Fin.cons c I)) * F c I := by
  rw [← Fintype.sum_prod_type (fun t : (ι × Fin n) × Idx ι n p =>
    star (a.val q (Fin.cons t.1 t.2)) * F t.1 t.2)]
  refine (Fintype.sum_equiv (Fin.insertNthEquiv (fun _ => ι × Fin n) k) _ _ ?_).symm
  rintro ⟨c, I⟩
  let J := Fin.insertNth (α := fun _ => ι × Fin n) k c I
  change star (a.val q (Fin.cons c I)) * F c I =
    star (a.val q J) * ((-1 : ℤ)^k.val • F (J k) (k.removeNth J))
  simp only [J, val_insertNth, star_mul, star_pow, star_neg, star_one,
    Fin.insertNth_apply_same, Fin.removeNth_insertNth, zsmul_eq_mul,
    Int.cast_pow, Int.cast_neg, Int.cast_one]
  have h : (-1 : 𝕜)^k.val * (-1 : 𝕜)^k.val = 1 := by rw [← mul_pow]; simp
  linear_combination -(star (a.val q (Fin.cons c I)) * F c I) * h

private noncomputable def hessIntegrand (U : E → ℝ) (a : Smooth 𝕜 ι n (p + 1))
    (y x : ι) (q : Config ι n) : 𝕜 :=
  ∑ j : Fin n, ∑ i : Fin n, ∑ I : Idx ι n p, star (a.val q (Fin.cons (y, j) I)) *
    (fderiv ℝ (fderiv ℝ U) (ambient q) (frame q (y, j)) (frame q (x, i)) : 𝕜) *
    a.val q (Fin.cons (x, i) I)

private theorem pointwise_pair {U : E → ℝ} (hU : ContDiff ℝ (↑(⊤ : ℕ∞)) U)
    {x y : ι} (hxy : x ≠ y) {a : Smooth 𝕜 ι n (p + 1)} (ha : RadialVanishing x a)
    (q : Config ι n) :
    (∑ J, star (a.val q J) * ((a.d (siteSpeed y)).codiff U (siteSpeed x) q J +
      (siteCodiff U hU x a).ext (siteSpeed y) q J)) = (p + 1 : 𝕜) * hessIntegrand U a y x q := by
  classical
  let F (i : Fin n) (c : ι × Fin n) (I : Idx ι n p) : 𝕜 :=
    fderiv ℝ (fderiv ℝ U) (ambient q) (speedMap (siteSpeed y) (frame q c)) (frame q (x, i)) •
      a.val q (Fin.cons (x, i) I)
  have hterm (i : Fin n) :
      (∑ c, ∑ I, star (a.val q (Fin.cons c I)) * F i c I) =
        ∑ j : Fin n, ∑ I : Idx ι n p, star (a.val q (Fin.cons (y, j) I)) *
          (fderiv ℝ (fderiv ℝ U) (ambient q) (frame q (y, j)) (frame q (x, i)) : 𝕜) *
          a.val q (Fin.cons (x, i) I) := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single y]
    · simp only [F, speedMap_frame, siteSpeed, ite_true, one_smul, RCLike.real_smul_eq_coe_mul,
        mul_assoc]
    · intro z _ hz
      simp [F, speedMap_frame, siteSpeed, hz]
    · simp
  simp_rw [mixed_pointwise hU hxy ha, Finset.mul_sum]
  change (∑ J, ∑ i : Fin n, ∑ k : Fin (p + 1),
    star (a.val q J) * ((-1 : ℤ)^k.val • F i (J k) (k.removeNth J))) = _
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.univ (α := Idx ι n (p + 1))),
    sum_alternating_slot, hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  rfl

private theorem hessBlock_integral {U : E → ℝ} (a : Smooth 𝕜 ι n (p + 1)) (y x : ι)
    (hA : IsClass (cls (expLaw U) a.val) a.val) :
    hessBlock U (cls (expLaw U) a.val) y x =
      (p + 1 : 𝕜) * ((↑(((p + 1).factorial : ℝ)⁻¹) : 𝕜) *
        ∫ q, hessIntegrand U a y x q ∂expLaw U) := by
  rw [hessBlock]
  simp only [Nat.cast_add, Nat.cast_one]
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hA] with q hq
  rw [hq]
  simp only [hessIntegrand, arr, WithLp.ofLp_toLp, map_mul, starRingEnd_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun I _ => ?_
  have hs : (↑(((p + 1).factorial : ℝ)⁻¹) : 𝕜) =
      (↑((Real.sqrt ((p + 1).factorial : ℝ))⁻¹) : 𝕜) ^ 2 := by
    rw [← RCLike.ofReal_pow, inv_pow, Real.sq_sqrt (by positivity)]
  have star_real (r : ℝ) : star (r : 𝕜) = (r : 𝕜) := RCLike.conj_ofReal r
  rw [hs]
  simp only [star_real]
  ring

private theorem normalized_identity {ι 𝕜 : Type} [Fintype ι] [RCLike 𝕜] {n p : ℕ}
    {U : (ι → Amb n) → ℝ} (hU : ContDiff ℝ (↑(⊤ : ℕ∞)) U) {x y : ι} (hxy : x ≠ y)
    {a : Smooth 𝕜 ι n (p + 1)} (ha : RadialVanishing x a) :
    ⟪cls (expLaw U) (a.ext (siteSpeed x)), cls (expLaw U) (a.ext (siteSpeed y))⟫_𝕜 +
      ⟪cls (expLaw U) (a.codiff U (siteSpeed y)), cls (expLaw U) (a.codiff U (siteSpeed x))⟫_𝕜 =
      hessBlock U (cls (expLaw U) a.val) y x := by
  let ν := expLaw U
  let := finite_expLaw hU.continuous
  let dx := siteSpeed x
  let dy := siteSpeed y
  let b := siteCodiff U hU x a
  have hb : b.val = a.codiff U dx := siteCodiff_val hU ha
  obtain ⟨hA, -, hG⟩ := (SmoothFormClass.proof 𝕜 ι n (p + 1) a dx).2.2 ν
  obtain ⟨⟨c, hc⟩, hδ⟩ := SmoothFormCodiff.proof 𝕜 ι n (p + 1) U hU dx (a.d dy)
  have hd₁ := hδ _ hG
  change ⟪cls ν ((a.d dy).codiff U dx), cls ν a.val⟫_𝕜 =
    ⟪cls ν (a.d dy).val, cls ν (a.ext dx)⟫_𝕜 at hd₁
  have hd₁' := congrArg (starRingEnd 𝕜) hd₁.symm
  simp only [inner_conj_symm, Smooth.val_d] at hd₁'
  have hGb := ((SmoothFormClass.proof 𝕜 ι n p b dy).2.2 ν).2.2
  have hd₂ := (SmoothFormCodiff.proof 𝕜 ι n p U hU dy a).2 _ hGb
  change ⟪cls ν (a.codiff U dy), cls ν b.val⟫_𝕜 = ⟪cls ν a.val, cls ν (b.ext dy)⟫_𝕜 at hd₂
  rw [hb] at hd₂
  change ⟪cls ν (a.ext dx), cls ν (a.ext dy)⟫_𝕜 +
    ⟪cls ν (a.codiff U dy), cls ν (a.codiff U dx)⟫_𝕜 = _
  rw [hd₁', hd₂]
  have hC := ((SmoothFormClass.proof 𝕜 ι n (p + 1) c dx).2.2 ν).1
  rw [hc] at hC
  have hB := ((SmoothFormClass.proof 𝕜 ι n p b dy).2.2 ν).2.1
  obtain ⟨hi, h₁⟩ := (FieldClass.proof 𝕜 ι n (p + 1) ν).2.1 _ _ _ _ hA hC
  obtain ⟨hj, h₂⟩ := (FieldClass.proof 𝕜 ι n (p + 1) ν).2.1 _ _ _ _ hA hB
  rw [h₁, h₂, ← mul_add, ← integral_add hi hj, hessBlock_integral a y x hA]
  simp_rw [starRingEnd_apply, ← Finset.sum_add_distrib, ← mul_add]
  change _ * (∫ q, ∑ J, star (a.val q J) *
    ((a.d (siteSpeed y)).codiff U (siteSpeed x) q J +
      (siteCodiff U hU x a).ext (siteSpeed y) q J) ∂ν) = _
  simp_rw [pointwise_pair hU hxy ha, integral_const_mul]
  ring

end MixedSmooth

theorem MixedSmooth.proof : MixedSmooth.Stmt := by
  intro 𝕜 _ ι _ n p U hU a x y hxy
  let b := MixedSmooth.tangentRepresentative x a
  have hb : b.val = a.val := MixedSmooth.tangentRepresentative_val x a
  have hx := SmoothFormRestrict.proof 𝕜 ι n (p + 1) (siteSpeed x) b a hb
  have hy := SmoothFormRestrict.proof 𝕜 ι n (p + 1) (siteSpeed y) b a hb
  have hr : MixedSmooth.RadialVanishing x b := MixedSmooth.tangentRepresentative_radial x a
  have h := MixedSmooth.normalized_identity (a := b) hU hxy hr
  rw [hx, hy, MixedSmooth.codiff_restriction U (siteSpeed x) hb,
    MixedSmooth.codiff_restriction U (siteSpeed y) hb, hb] at h
  exact h

end SigmaModel.Bg


