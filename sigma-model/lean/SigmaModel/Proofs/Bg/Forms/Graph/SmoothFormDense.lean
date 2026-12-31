module

public import SigmaModel.Statements.Bg.Forms.Complex
import Mathlib.LinearAlgebra.Multilinear.Basis
import SigmaModel.Proofs.Bg.Forms.Codifferential.Frame
import SigmaModel.Proofs.Bg.Laws.Poly.PolyDense

/-!
# Density of smooth forms

Proof of `Bg.SmoothFormDense` for the smooth core at L224–L231.
-/

public section

open MeasureTheory ContinuousAlternatingMap
open scoped ENNReal

namespace SigmaModel.Bg

open FormCalc

namespace SmoothFormDense

noncomputable section

variable {ι 𝕜 : Type} [Fintype ι] [RCLike 𝕜] {n p : ℕ}

private abbrev Ambient (ι : Type) (n : ℕ) := ι → Amb n

private def coordinateBasis : Module.Basis (ι × Fin n) ℝ (Ambient ι n) :=
  (Pi.basis fun _ : ι => (EuclideanSpace.basisFun (Fin n) ℝ).toBasis).reindex
    (Equiv.sigmaEquivProd ι (Fin n))

open Classical in
private theorem coordinateBasis_apply (x : ι) (i : Fin n) :
    coordinateBasis (x, i) = Pi.single x (basisVec i) := by
  rw [coordinateBasis, Module.Basis.reindex_apply, Pi.basis_apply]
  simp [basisVec, EuclideanSpace.basisFun_apply]

private def coordinateMonomial (I : Idx ι n p) :
    ContinuousMultilinearMap ℝ (fun _ : Fin p => Ambient ι n) ℝ :=
  (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin p) ℝ).compContinuousLinearMap
    fun k => (coordinateBasis.coord (I k)).toContinuousLinearMap

private def tensor (v : Arr 𝕜 ι n p) :
    ContinuousMultilinearMap ℝ (fun _ : Fin p => Ambient ι n) 𝕜 :=
  ∑ I, (coordinateMonomial I).smulRight (v I)

private theorem tensor_on_basis (v : Arr 𝕜 ι n p) (I : Idx ι n p) :
    tensor v (coordinateBasis ∘ I) = v I := by
  classical
  simp only [tensor, _root_.sum_apply, ContinuousMultilinearMap.smulRight_apply,
    coordinateMonomial, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply, Function.comp_apply,
    LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply, Module.Basis.repr_self_apply]
  rw [Finset.sum_eq_single_of_mem I (Finset.mem_univ I)]
  · simp
  · intro J _ hJ
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hJ
    rw [Finset.prod_eq_zero (Finset.mem_univ k) (ite_eq_right (Ne.symm hk)), zero_smul]

open Classical in
private def site (x : ι) : Amb n →L[ℝ] Ambient ι n :=
  ContinuousLinearMap.single ℝ (fun _ : ι => Amb n) x

private theorem radial_on_basis (q : Config ι n) (v : Arr 𝕜 ι n p) (hv : v ∈ fibre 𝕜 q p)
    (I : Idx ι n p) (k : Fin p) (x : ι) :
    tensor v (Function.update (coordinateBasis ∘ I) k
      (site x (q x : Amb n))) = 0 := by
  classical
  have hrad : site x (q x : Amb n) =
      ∑ i, (q x : Amb n) i • coordinateBasis (x, i) := by
    conv_lhs => rw [← FormClasses.sum_smul_basisVec (q x : Amb n)]
    simp only [_root_.map_sum, map_smul, coordinateBasis_apply, site,
      ContinuousLinearMap.single_apply]
  have he (i : Fin n) :
      Function.update (coordinateBasis ∘ I) k (coordinateBasis (x, i)) =
        coordinateBasis ∘ Function.update I k (x, i) := by
    funext j
    by_cases hj : j = k
    · subst j
      simp
    · simp [Function.update_of_ne hj]
  rw [hrad]
  change (tensor v).toMultilinearMap (Function.update (coordinateBasis ∘ I) k
    (∑ i, (q x : Amb n) i • coordinateBasis (x, i))) = 0
  rw [MultilinearMap.map_update_sum]
  simp_rw [MultilinearMap.map_update_smul]
  change ∑ i, (q x : Amb n) i •
    tensor v (Function.update (coordinateBasis ∘ I) k (coordinateBasis (x, i))) = 0
  simp_rw [he, tensor_on_basis,
    RCLike.real_smul_eq_coe_mul]
  exact hv.2 I k x

private theorem tensor_frame_slot (q : Config ι n) (v : Arr 𝕜 ι n p) (hv : v ∈ fibre 𝕜 q p)
    (k : Fin p) (w : Fin p → Ambient ι n) :
    tensor v (Function.update w k ((coordinateBasis.constr ℝ (frame q)) (w k))) =
      tensor v w := by
  classical
  let P := coordinateBasis.constr ℝ (frame q)
  let T := (tensor v).toMultilinearMap
  let Pk (j : Fin p) : Ambient ι n →ₗ[ℝ] Ambient ι n := if j = k then P else LinearMap.id
  have hPk (u : Fin p → Ambient ι n) :
      (fun j => Pk j (u j)) = Function.update u k (P (u k)) := by
    funext j
    by_cases hj : j = k
    · subst j
      simp [Pk]
    · simp [Pk, hj]
  have hmap : T.compLinearMap Pk = T := by
    apply Module.Basis.ext_multilinear (fun _ => coordinateBasis)
    intro I
    rw [MultilinearMap.compLinearMap_apply, hPk, Module.Basis.constr_basis]
    have hframe : frame q (I k) = coordinateBasis (I k) -
        (q (I k).1 : Amb n) (I k).2 • site (I k).1 (q (I k).1 : Amb n) := by
      change site (I k).1 (tang (q (I k).1 : Amb n) (basisVec (I k).2)) = _
      rw [tang, FormClasses.inner_basisVec, map_sub, map_smul, coordinateBasis_apply]
      rfl
    rw [hframe, T.map_update_sub, T.map_update_smul]
    have hz : T (Function.update (fun j => coordinateBasis (I j)) k
        (site (I k).1 (q (I k).1 : Amb n))) = 0 :=
      radial_on_basis q v hv I k (I k).1
    rw [hz, smul_zero, sub_zero, Function.update_eq_self]
  have he := DFunLike.congr_fun hmap w
  rw [MultilinearMap.compLinearMap_apply, hPk] at he
  exact he

private theorem tensor_on_frame (q : Config ι n) (v : Arr 𝕜 ι n p) (hv : v ∈ fibre 𝕜 q p)
    (I : Idx ι n p) : tensor v (frame q ∘ I) = v I := by
  classical
  let P := coordinateBasis.constr ℝ (frame q)
  let w (s : Finset (Fin p)) (k : Fin p) :=
    if k ∈ s then P (coordinateBasis (I k)) else coordinateBasis (I k)
  have h (s : Finset (Fin p)) : tensor v (w s) = v I := by
    induction s using Finset.induction_on with
    | empty => simpa [w, Function.comp_def] using tensor_on_basis v I
    | insert k s hk ih =>
      have hu : w (insert k s) = Function.update (w s) k (P (w s k)) := by
        funext j
        by_cases hj : j = k
        · subst j
          simp [w, hk]
        · simp [w, hj]
      rw [hu, tensor_frame_slot q v hv, ih]
  simpa [w, P, Module.Basis.constr_basis, Function.comp_def] using h Finset.univ

private theorem component_perm (q : Config ι n) (v : Arr 𝕜 ι n p) (hv : v ∈ fibre 𝕜 q p)
    (I : Idx ι n p) (σ : Equiv.Perm (Fin p)) :
    v (I ∘ σ) = Equiv.Perm.sign σ • v I := by
  induction σ using Equiv.Perm.swap_induction_on' with
  | one => simp
  | mul_swap σ k l hkl ih =>
    change v ((I ∘ σ) ∘ Equiv.swap k l) = Equiv.Perm.sign (σ * Equiv.swap k l) • v I
    rw [hv.1 (I ∘ σ) k l hkl, ih, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hkl, mul_smul]
    simp

private def monomialForm (I : Idx ι n p) : Ambient ι n [⋀^Fin p]→L[ℝ] 𝕜 :=
  (Real.sqrt (p.factorial : ℝ) / p.factorial) •
    ContinuousMultilinearMap.alternatization ((coordinateMonomial I).smulRight (1 : 𝕜))

private def lift (v : Arr 𝕜 ι n p) : Ambient ι n [⋀^Fin p]→L[ℝ] 𝕜 :=
  ∑ I, v I • monomialForm I

private theorem lift_eq (v : Arr 𝕜 ι n p) :
    lift v = (Real.sqrt (p.factorial : ℝ) / p.factorial) •
      ContinuousMultilinearMap.alternatization (tensor v) := by
  rw [lift, tensor, _root_.map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [monomialForm, smul_comm (v I) (Real.sqrt (p.factorial : ℝ) / p.factorial)]
  congr 1
  apply ContinuousAlternatingMap.ext
  intro w
  simp only [ContinuousAlternatingMap.smul_apply, Finset.smul_sum,
    ContinuousMultilinearMap.alternatization_apply_apply, ContinuousMultilinearMap.smulRight_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [smul_comm (v I) (Equiv.Perm.sign σ), smul_comm (v I), smul_eq_mul, mul_one]

private theorem lift_on_frame (q : Config ι n) (v : Arr 𝕜 ι n p)
    (hv : v ∈ fibre 𝕜 q p) (I : Idx ι n p) :
    lift v (frame q ∘ I) = (Real.sqrt (p.factorial : ℝ)) • v I := by
  have hterm (σ : Equiv.Perm (Fin p)) :
      Equiv.Perm.sign σ • tensor v ((frame q ∘ I) ∘ σ) = v I := by
    change Equiv.Perm.sign σ • tensor v (frame q ∘ (I ∘ σ)) = v I
    rw [tensor_on_frame q v hv, component_perm q v hv, ← mul_smul,
      Int.units_mul_self, one_smul]
  rw [lift_eq, ContinuousAlternatingMap.smul_apply,
    ContinuousMultilinearMap.alternatization_apply_apply]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  rw [div_mul_cancel₀ _ (by positivity : (p.factorial : ℝ) ≠ 0)]

private def project (q : Config ι n) (v : Arr 𝕜 ι n p) : Arr 𝕜 ι n p :=
  arr fun I => lift v (frame q ∘ I)

private theorem project_fix (q : Config ι n) (v : Arr 𝕜 ι n p) (hv : v ∈ fibre 𝕜 q p) :
    project q v = v := by
  apply PiLp.ext
  intro I
  change (((Real.sqrt (p.factorial : ℝ))⁻¹ : ℝ) : 𝕜) * lift v (frame q ∘ I) = v I
  rw [lift_on_frame q v hv, ← RCLike.real_smul_eq_coe_mul, smul_smul,
    inv_mul_cancel₀ (by positivity : Real.sqrt (p.factorial : ℝ) ≠ 0), one_smul]

private def sectionAt (I : Idx ι n p) : C(Config ι n, Arr 𝕜 ι n p) :=
  let a : Smooth 𝕜 ι n p := ⟨fun _ => monomialForm I, contDiff_const⟩
  ⟨fun q => arr (a.val q), (PiLp.continuous_toLp 2 _).comp (continuous_pi fun J =>
    continuous_const.mul ((continuous_apply J).comp
      (SmoothFormClass.proof 𝕜 ι n p a (fun _ => 1)).2.1))⟩

private theorem project_sum (q : Config ι n) (v : Arr 𝕜 ι n p) :
    project q v = ∑ I, v I • sectionAt I q := by
  apply PiLp.ext
  intro J
  let e := PiLp.proj (𝕜 := 𝕜) 2 (fun _ : Idx ι n p => 𝕜) J
  let c : 𝕜 := ((Real.sqrt (p.factorial : ℝ))⁻¹ : ℝ)
  change c * lift v (frame q ∘ J) = e (∑ I, v I • sectionAt I q)
  rw [lift, _root_.map_sum, ContinuousAlternatingMap.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [ContinuousAlternatingMap.smul_apply, _root_.map_smul]
  change c * (v I * monomialForm I (frame q ∘ J)) =
    v I * (c * monomialForm I (frame q ∘ J))
  exact mul_left_comm _ _ _

private def smoothArrayForm (C : Idx ι n p → Ambient ι n → 𝕜)
    (hC : ∀ I, ContDiff ℝ (↑(⊤ : ℕ∞)) (C I)) : Smooth 𝕜 ι n p where
  toFun u := lift (WithLp.toLp 2 (fun I => C I u))
  smooth := by
    change ContDiff ℝ (↑(⊤ : ℕ∞)) (fun u => ∑ I, C I u • monomialForm I)
    exact ContDiff.sum fun I _ => (hC I).smul contDiff_const

private def ambientPolynomial (S : Finset ι) (r : MvPolynomial (S × Fin n) 𝕜)
    (u : Ambient ι n) : 𝕜 :=
  r.eval fun xi => RCLike.ofReal (u xi.1 xi.2)

private theorem smooth_polynomial (S : Finset ι) (r : MvPolynomial (S × Fin n) 𝕜) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (ambientPolynomial S r) := by
  induction r using MvPolynomial.induction_on with
  | C a =>
    rw [show ambientPolynomial S (MvPolynomial.C a) = fun _ => a from
      funext fun _ => MvPolynomial.eval_C _]
    exact contDiff_const
  | add r s hr hs =>
    rw [show ambientPolynomial S (r + s) =
      fun u => ambientPolynomial S r u + ambientPolynomial S s u from
      funext fun _ => MvPolynomial.eval_add]
    exact hr.add hs
  | mul_X r i hr =>
    let coord : Ambient ι n →L[ℝ] ℝ := Codifferential.coord (↑i.1 : ι) i.2
    rw [show ambientPolynomial S (r * MvPolynomial.X i) =
      fun u => ambientPolynomial S r u * (RCLike.ofReal (coord u) : 𝕜) by
        funext u
        unfold ambientPolynomial
        rw [MvPolynomial.eval_mul, MvPolynomial.eval_X]
        simp only [coord, Codifferential.coord_apply]]
    exact hr.mul ((RCLike.ofRealCLM (K := 𝕜)).contDiff.comp coord.contDiff)

private theorem scalar_approx (ν : Measure (Config ι n)) [IsFiniteMeasure ν]
    (F : Config ι n → 𝕜) (hF : MemLp F 2 ν) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : Ambient ι n → 𝕜, ContDiff ℝ (↑(⊤ : ℕ∞)) C ∧
      eLpNorm (fun q => C (ambient q) - F q) 2 ν < ENNReal.ofReal δ := by
  obtain ⟨S, r, hr⟩ := PolyDense.proof ι 𝕜 n ν F hF δ hδ
  exact ⟨ambientPolynomial S r, smooth_polynomial S r, hr⟩

private theorem approx_form (ν : Measure (Config ι n)) [IsFiniteMeasure ν]
    (V : FormSp 𝕜 ν p) (ε : ℝ) (hε : 0 < ε) :
    ∃ a : Smooth 𝕜 ι n p, edist (cls ν a.val) V < ENNReal.ofReal ε := by
  classical
  let b : Idx ι n p → C(Config ι n, Arr 𝕜 ι n p) := sectionAt
  let B : ℝ := 1 + ∑ I, ‖b I‖
  have hB : 0 < B := by dsimp [B]; positivity
  let N : ℝ := Fintype.card (Idx ι n p) + 1
  have hN : 0 < N := by dsimp [N]; positivity
  let δ := ε / (N * B)
  have hδ : 0 < δ := div_pos hε (mul_pos hN hB)
  let F (I : Idx ι n p) (q : Config ι n) := V.val q I
  have hF (I : Idx ι n p) : MemLp (F I) 2 ν :=
    (PiLp.proj (𝕜 := 𝕜) 2 (fun _ : Idx ι n p => 𝕜) I).comp_memLp V.val
  choose C hC happrox using fun I => scalar_approx ν (F I) (hF I) δ hδ
  let a := smoothArrayForm C hC
  refine ⟨a, ?_⟩
  let g (I : Idx ι n p) (q : Config ι n) := (C I (ambient q) - F I q) • b I q
  have hcont : Continuous (ambient : Config ι n → Ambient ι n) :=
    continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x)
  have hmeas (I : Idx ι n p) :
      AEStronglyMeasurable (fun q => C I (ambient q) - F I q) ν :=
    ((hC I).continuous.comp hcont).aestronglyMeasurable.sub (hF I).aestronglyMeasurable
  have hg (I : Idx ι n p) : AEStronglyMeasurable (g I) ν :=
    (hmeas I).smul (b I).continuous.aestronglyMeasurable
  have hbound (I : Idx ι n p) (q : Config ι n) : ‖b I q‖ ≤ B := by
    have h := Finset.single_le_sum (f := fun J => ‖b J‖)
      (fun J _ => norm_nonneg (b J)) (Finset.mem_univ I)
    exact (ContinuousMap.norm_coe_le_norm _ _).trans (h.trans (by dsimp [B]; linarith))
  have hterm (I : Idx ι n p) : eLpNorm (g I) 2 ν ≤ ENNReal.ofReal (ε / N) := by
    have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hg I)
      (g := fun q => C I (ambient q) - F I q)
      (c := B) (.of_forall fun q => by
        change ‖(C I (ambient q) - F I q) • b I q‖ ≤ B * ‖C I (ambient q) - F I q‖
        rw [norm_smul, mul_comm B]
        exact mul_le_mul_of_nonneg_left (hbound I q) (norm_nonneg _)) 2
    have he : B * δ = ε / N := by
      dsimp [δ]
      field_simp
    exact h.trans ((mul_le_mul_right (happrox I).le _).trans
      (by rw [← ENNReal.ofReal_mul hB.le, he]))
  have hclass := ((SmoothFormClass.proof 𝕜 ι n p a (fun _ => 1)).2.2 ν).1
  have ha : (fun q => (cls ν a.val).val q - V.val q) =ᵐ[ν] ∑ I, g I := by
    have hv : ∀ᵐ q ∂ν, V.val q ∈ fibre 𝕜 q p := V.property
    filter_upwards [hclass, hv] with q hq hV
    rw [show (cls ν a.val).val q = arr (a.val q) from hq]
    have he : arr (a.val q) = ∑ I, C I (ambient q) • b I q :=
      project_sum q (WithLp.toLp 2 (fun I => C I (ambient q)))
    have he' : V.val q = ∑ I, F I q • b I q :=
      (project_fix q (V.val q) hV).symm.trans (project_sum q (V.val q))
    change arr (a.val q) - V.val q = (∑ I, g I) q
    rw [he, he', ← Finset.sum_sub_distrib]
    simp only [Finset.sum_apply, g, sub_smul]
  change edist (cls ν a.val).val V.val < _
  rw [Lp.edist_def]
  change eLpNorm (fun q => (cls ν a.val).val q - V.val q) 2 ν < _
  rw [eLpNorm_congr_ae ha]
  refine (eLpNorm_sum_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans_lt ?_
  refine (Finset.sum_le_sum fun I _ => hterm I).trans_lt ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  apply (ENNReal.ofReal_lt_ofReal_iff hε).2
  calc
    (Fintype.card (Idx ι n p) : ℝ) * (ε / N) < N * (ε / N) :=
      mul_lt_mul_of_pos_right (by dsimp [N]; linarith) (div_pos hε hN)
    _ = ε := by field_simp

end

end SmoothFormDense

theorem SmoothFormDense.proof : SmoothFormDense.Stmt := by
  intro 𝕜 _ ι _ n p ν _ V
  refine EMetric.mem_closure_iff.2 fun r hr => ?_
  have hr' : 0 < min r 1 := lt_min hr zero_lt_one
  have hfin : min r 1 ≠ ∞ := ne_of_lt (lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top)
  obtain ⟨a, ha⟩ := SmoothFormDense.approx_form ν V (min r 1).toReal
    (ENNReal.toReal_pos (ne_of_gt hr') hfin)
  refine ⟨cls ν a.val, ⟨a, rfl⟩, ?_⟩
  rw [edist_comm]
  exact (ENNReal.ofReal_toReal hfin ▸ ha).trans_le (min_le_left _ _)

end SigmaModel.Bg
