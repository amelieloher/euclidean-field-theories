module

public import SigmaModel.Proofs.Bg.Forms.Codifferential.Contraction
import SigmaModel.Proofs.Bg.Forms.Classes.FieldClass

/-!
`SmoothFormCodiff`: smooth weighted adjunction and its extension to the
closed exterior graph (L228–L231, L5456–L5463, L5731–L5735).
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.Bg

open FormCalc

namespace Codifferential

variable {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜] {n p : ℕ}

private theorem product_ibp {U : (ι → Amb n) → ℝ}
    (hU : ContDiff ℝ (↑(⊤ : ℕ∞)) U) {F G : (ι → Amb n) → 𝕜}
    (hF : ContDiff ℝ (↑(⊤ : ℕ∞)) F) (hG : ContDiff ℝ (↑(⊤ : ℕ∞)) G)
    (x : ι) (i : Fin n) :
    (∫ q, star (frameDeriv F q (x, i)) * G (ambient q) ∂expLaw U) =
      ∫ q, star (F (ambient q)) *
        ((frameDeriv U q (x, i) + ((n : ℝ) - 1) * (q x : Amb n) i) • G (ambient q) -
          frameDeriv G q (x, i)) ∂expLaw U := by
  let := finite_expLaw hU.continuous
  have hstar : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun u => star (F u)) :=
    (starL' ℝ : 𝕜 ≃L[ℝ] 𝕜).toContinuousLinearMap.contDiff.comp hF
  have h := frame_ibp hU (hstar.mul hG) x i
  have hder (q : Config ι n) :
      frameDeriv (fun u => star (F u) * G u) q (x, i) =
        star (frameDeriv F q (x, i)) * G (ambient q) +
          star (F (ambient q)) * frameDeriv G q (x, i) := by
    have hf := (hF.differentiable (by simp) (ambient q)).hasFDerivAt
    have hg := (hG.differentiable (by simp) (ambient q)).hasFDerivAt
    rw [frameDeriv, show fderiv ℝ (fun u => star (F u) * G u) (ambient q) = _ from
      (hf.star.mul hg).fderiv]
    simp [frameDeriv, mul_comm, add_comm]
  have int {K : Config ι n → 𝕜} (hK : Continuous K) : Integrable K (expLaw U) :=
    hK.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace K)
  have hf := (hF.continuous.comp continuous_ambient).star
  have hg := hG.continuous.comp continuous_ambient
  have hdf := (continuous_frameDeriv hF (x, i)).star
  have hdg := continuous_frameDeriv hG (x, i)
  have hcoord : Continuous fun q : Config ι n => (q x : Amb n) i := by
    simpa only [Function.comp_def, coord_apply, ambient] using
      (coord x i).continuous.comp continuous_ambient
  have hc := (continuous_frameDeriv hU (x, i)).add
    ((continuous_const (y := (n : ℝ) - 1)).mul hcoord)
  have he (q : Config ι n) :
      (frameDeriv U q (x, i) + ((n : ℝ) - 1) * (q x : Amb n) i) •
          (star (F (ambient q)) * G (ambient q)) =
        star (F (ambient q)) *
          ((frameDeriv U q (x, i) + ((n : ℝ) - 1) * (q x : Amb n) i) • G (ambient q)) := by
    simp only [RCLike.real_smul_eq_coe_mul]
    ring
  have hL : Integrable (fun q => star (frameDeriv F q (x, i)) * G (ambient q)) (expLaw U) :=
    int (hdf.mul hg)
  have hR : Integrable (fun q => star (F (ambient q)) * frameDeriv G q (x, i)) (expLaw U) :=
    int (hf.mul hdg)
  have hW : Integrable (fun q => star (F (ambient q)) *
      ((frameDeriv U q (x, i) + ((n : ℝ) - 1) * (q x : Amb n) i) • G (ambient q)))
        (expLaw U) := int (hf.mul (hc.smul hg))
  simp_rw [hder, he] at h
  rw [integral_add hL hR] at h
  simp_rw [mul_sub]
  rw [integral_sub hW hR]
  exact eq_sub_of_add_eq h

private noncomputable def derivativePair (w : ι → ℝ)
    (a : Smooth 𝕜 ι n (p + 1)) (b : Smooth 𝕜 ι n p)
    (I : Idx ι n p) (c : ι × Fin n) (q : Config ι n) : 𝕜 :=
  (w c.1 : 𝕜) * (star (frameDeriv (b.coeff I) q c) * a.val q (Fin.cons c I))

private noncomputable def adjointPair (U : (ι → Amb n) → ℝ) (w : ι → ℝ)
    (a : Smooth 𝕜 ι n (p + 1)) (b : Smooth 𝕜 ι n p)
    (I : Idx ι n p) (c : ι × Fin n) (q : Config ι n) : 𝕜 :=
  (w c.1 : 𝕜) * (star (b.val q I) *
    ((frameDeriv U q c + ((n : ℝ) - 1) * (q c.1 : Amb n) c.2) •
      a.val q (Fin.cons c I) - frameDeriv (a.coeff (Fin.cons c I)) q c))

private theorem continuous_derivativePair (w : ι → ℝ)
    (a : Smooth 𝕜 ι n (p + 1)) (b : Smooth 𝕜 ι n p)
    (I : Idx ι n p) (c : ι × Fin n) : Continuous (derivativePair w a b I c) :=
  continuous_const.mul ((continuous_frameDeriv (smooth_coeff b I) c).star.mul
    ((smooth_coeff a (Fin.cons c I)).continuous.comp continuous_ambient))

private theorem continuous_adjointPair {U : (ι → Amb n) → ℝ}
    (hU : ContDiff ℝ (↑(⊤ : ℕ∞)) U) (w : ι → ℝ)
    (a : Smooth 𝕜 ι n (p + 1)) (b : Smooth 𝕜 ι n p)
    (I : Idx ι n p) (c : ι × Fin n) : Continuous (adjointPair U w a b I c) := by
  have hc : Continuous fun q : Config ι n => (q c.1 : Amb n) c.2 := by
    simpa only [Function.comp_def, coord_apply, ambient] using
      (coord c.1 c.2).continuous.comp continuous_ambient
  exact continuous_const.mul (((smooth_coeff b I).continuous.comp continuous_ambient).star.mul
    ((((continuous_frameDeriv hU c).add (continuous_const.mul hc)).smul
      ((smooth_coeff a (Fin.cons c I)).continuous.comp continuous_ambient)).sub
        (continuous_frameDeriv (smooth_coeff a (Fin.cons c I)) c)))

private theorem sum_adjointPair (U : (ι → Amb n) → ℝ) (w : ι → ℝ)
    (a : Smooth 𝕜 ι n (p + 1)) (b : Smooth 𝕜 ι n p) (I : Idx ι n p) (q : Config ι n) :
    ∑ c, adjointPair U w a b I c q = star (b.val q I) * a.codiff U w q I := by
  have hz (x : ι) : ∑ i, (q x : Amb n) i • a.val q (Fin.cons (x, i) I) = 0 := by
    rw [sum_val_head, radial_frame_sum, map_zero]
    rfl
  let V (c : ι × Fin n) := (w c.1 : 𝕜) * star (b.val q I) *
    (((n : ℝ) - 1) • ((q c.1 : Amb n) c.2 • a.val q (Fin.cons c I)))
  have hdiv : ∑ c, V c = 0 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun x _ => ?_
    simp only [V, ← Finset.mul_sum, ← Finset.smul_sum, hz, smul_zero, mul_zero]
  let D (c : ι × Fin n) := star (b.val q I) * ((w c.1 : 𝕜) *
    ((↑(frameDeriv U q c : ℝ) : 𝕜) * a.val q (Fin.cons c I) -
      frameDeriv (a.coeff (Fin.cons c I)) q c))
  calc
    ∑ c, adjointPair U w a b I c q = ∑ c, (D c + V c) := by
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only [adjointPair, D, V, add_smul, RCLike.real_smul_eq_coe_mul, RCLike.ofReal_mul]
      ring
    _ = ∑ c, D c := by rw [Finset.sum_add_distrib, hdiv, add_zero]
    _ = _ := by simp only [D, Smooth.codiff, frameDeriv, Finset.mul_sum]

private theorem integral_sum_sum {ν : Measure (Config ι n)} [IsFiniteMeasure ν]
    (L : Idx ι n p → (ι × Fin n) → Config ι n → 𝕜) (hL : ∀ I c, Continuous (L I c)) :
    (∫ q, ∑ I, ∑ c, L I c q ∂ν) = ∑ I, ∑ c, ∫ q, L I c q ∂ν := by
  have hLi (I : Idx ι n p) : Integrable (fun q => ∑ c, L I c q) ν :=
    (continuous_finsetSum _ fun c _ => hL I c).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum _ (fun I _ => hLi I)]
  refine Finset.sum_congr rfl fun I _ => ?_
  exact integral_finsetSum (f := L I) _ (fun c _ =>
    (hL I c).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

private theorem integral_contraction {U : (ι → Amb n) → ℝ}
    (hU : ContDiff ℝ (↑(⊤ : ℕ∞)) U) (w : ι → ℝ)
    (a : Smooth 𝕜 ι n (p + 1)) (b : Smooth 𝕜 ι n p) :
    (∫ q, ∑ I, ∑ c : ι × Fin n, (w c.1 : 𝕜) *
        star (frameDeriv (b.coeff I) q c) * a.val q (Fin.cons c I) ∂expLaw U) =
      ∫ q, ∑ I, star (b.val q I) * a.codiff U w q I ∂expLaw U := by
  let := finite_expLaw hU.continuous
  simp_rw [← sum_adjointPair U w a b, mul_assoc]
  change (∫ q, ∑ I, ∑ c, derivativePair w a b I c q ∂expLaw U) =
    ∫ q, ∑ I, ∑ c, adjointPair U w a b I c q ∂expLaw U
  rw [integral_sum_sum _ (continuous_derivativePair w a b),
    integral_sum_sum _ (continuous_adjointPair hU w a b)]
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun c _ => ?_
  simp only [derivativePair, adjointPair, integral_const_mul]
  congr 1
  exact product_ibp hU (smooth_coeff b I) (smooth_coeff a (Fin.cons c I)) c.1 c.2

private theorem smooth_adjoint {ι 𝕜 : Type} [Fintype ι] [RCLike 𝕜]
    {U : (ι → Amb n) → ℝ} (hU : ContDiff ℝ (↑(⊤ : ℕ∞)) U) (w : ι → ℝ)
    (a : Smooth 𝕜 ι n (p + 1)) (b : Smooth 𝕜 ι n p)
    (H : IsClass (cls (expLaw U) (a.codiff U w)) (a.codiff U w)) :
    ⟪cls (expLaw U) (b.ext w), cls (expLaw U) a.val⟫_𝕜 =
      ⟪cls (expLaw U) b.val, cls (expLaw U) (a.codiff U w)⟫_𝕜 := by
  let ν := expLaw U
  let := finite_expLaw hU.continuous
  obtain ⟨hb, hdb, -⟩ := (SmoothFormClass.proof 𝕜 ι n p b w).2.2 ν
  have ha := ((SmoothFormClass.proof 𝕜 ι n (p + 1) a w).2.2 ν).1
  rw [((FieldClass.proof 𝕜 ι n (p + 1) ν).2.1 _ _ _ _ hdb ha).2,
    ((FieldClass.proof 𝕜 ι n p ν).2.1 _ _ _ _ hb H).2]
  simp only [starRingEnd_apply, exterior_contraction, integral_const_mul]
  have hi := integral_contraction hU w a b
  change (∫ q, ∑ I, ∑ c, (w c.1 : 𝕜) * star (frameDeriv (b.coeff I) q c) *
    a.val q (Fin.cons c I) ∂ν) = _ at hi
  rw [hi, ← mul_assoc]
  congr 1
  have he : ((p : ℝ) + 1) ≠ 0 := by positivity
  have hf : (↑p.factorial : ℝ) ≠ 0 := by positivity
  have hn : (p + 1 : 𝕜) = ((↑(p + 1 : ℕ) : ℝ) : 𝕜) := by
    simp
  rw [hn, ← RCLike.ofReal_mul]
  congr 1
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp

private theorem isClass_unique {ν : Measure (Config ι n)} {W : Config ι n → Idx ι n p → 𝕜}
    {V V' : FormSp 𝕜 ν p} (hV : IsClass V W) (hV' : IsClass V' W) : V = V' :=
  Subtype.ext (Lp.ext (hV.trans hV'.symm))

theorem codiff_adjoint {ι 𝕜 : Type} [Fintype ι] [RCLike 𝕜]
    {U : (ι → Amb n) → ℝ} (hU : ContDiff ℝ (↑(⊤ : ℕ∞)) U) (w : ι → ℝ)
    (a : Smooth 𝕜 ι n (p + 1)) (b : Smooth 𝕜 ι n p) (hb : b.val = a.codiff U w) :
    GraphAdjoint (extGraph 𝕜 (expLaw U) w p) (cls (expLaw U) a.val)
      (cls (expLaw U) (a.codiff U w)) := by
  let ν := expLaw U
  let := finite_expLaw hU.continuous
  let z := cls ν (a.codiff U w)
  let t := cls ν a.val
  let E := FormSp 𝕜 ν p
  let F := FormSp 𝕜 ν (p + 1)
  let K : Submodule 𝕜 (WithLp 2 (E × F)) :=
    ((innerSL 𝕜 z).comp (WithLp.fstL 2 𝕜 E F) -
      (innerSL 𝕜 t).comp (WithLp.sndL 2 𝕜 E F)).ker
  have H : IsClass z (a.codiff U w) := by
    change IsClass (cls ν (a.codiff U w)) (a.codiff U w)
    rw [← hb]
    exact ((SmoothFormClass.proof 𝕜 ι n p b w).2.2 ν).1
  have he (v : WithLp 2 (E × F)) : v ∈ K ↔ ⟪z, v.fst⟫_𝕜 = ⟪t, v.snd⟫_𝕜 := by
    simp [K, sub_eq_zero]
  have hK : IsClosed (K : Set (WithLp 2 (E × F))) := by
    change IsClosed {v : WithLp 2 (E × F) |
      (((innerSL 𝕜 z).comp (WithLp.fstL 2 𝕜 E F) -
        (innerSL 𝕜 t).comp (WithLp.sndL 2 𝕜 E F)) v) = 0}
    exact isClosed_eq (ContinuousLinearMap.continuous _) continuous_const
  suffices hle : extGraph 𝕜 ν w p ≤ K from fun v hv => (he v).1 (hle hv)
  apply Submodule.topologicalClosure_minimal _ _ hK
  apply Submodule.span_le.mpr
  rintro v ⟨c, hc, hdc⟩
  obtain ⟨hc', hdc', -⟩ := (SmoothFormClass.proof 𝕜 ι n p c w).2.2 ν
  apply (he v).2
  rw [isClass_unique hc hc', isClass_unique hdc hdc']
  simpa only [inner_conj_symm] using
    (congrArg (starRingEnd 𝕜) (smooth_adjoint hU w a c H)).symm

end Codifferential

theorem SmoothFormCodiff.proof : SmoothFormCodiff.Stmt := by
  intro 𝕜 _ ι _ n p U hU w a
  obtain ⟨b, hb⟩ := Codifferential.codiff_smooth hU w a
  exact ⟨⟨b, hb⟩, Codifferential.codiff_adjoint hU w a b hb⟩

end SigmaModel.Bg