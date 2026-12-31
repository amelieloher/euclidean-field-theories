module

public import SigmaModel.Statements.Bg.Forms.Core
public import Mathlib.Topology.Algebra.Module.Alternating.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Tangential arrays and ambient forms for `FormAverageSmooth` (L228–L231). -/

public section

open SigmaModel.FormCalc ContinuousMultilinearMap
open scoped InnerProductSpace

namespace SigmaModel.Bg.HaarAverage

noncomputable section

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] {n p : ℕ}

private abbrev Ambient (ι : Type*) (n : ℕ) := ι → Amb n

private def coordinateBasis : Module.Basis (ι × Fin n) ℝ (Ambient ι n) :=
  (Pi.basis fun _ : ι => (EuclideanSpace.basisFun (Fin n) ℝ).toBasis).reindex
    (Equiv.sigmaEquivProd _ _)

private theorem coordinateBasis_apply [DecidableEq ι] (a : ι × Fin n) :
    coordinateBasis a = Pi.single a.1 (basisVec a.2) := by
  rw [coordinateBasis, Module.Basis.reindex_apply, Pi.basis_apply]
  simp [basisVec, EuclideanSpace.basisFun_apply]

private theorem spin_expansion [DecidableEq ι] (x : ι) (w : Amb n) :
    (∑ i, w i • coordinateBasis (x, i)) = Pi.single x w := by
  let L := ContinuousLinearMap.single ℝ (fun _ : ι => Amb n) x
  have h := congrArg L ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.sum_repr w)
  rw [_root_.map_sum] at h
  simpa only [map_smul, coordinateBasis_apply, basisVec, EuclideanSpace.basisFun_apply, L,
    ContinuousLinearMap.single_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr] using h

private def coordinateMonomial (I : Idx ι n p) : (Ambient ι n) [×p]→L[ℝ] ℝ :=
  (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin p) ℝ).compContinuousLinearMap
    (fun k => ((coordinateBasis (ι := ι) (n := n)).coord (I k)).toContinuousLinearMap)

private def arrayMultilinear (v : Arr 𝕜 ι n p) : (Ambient ι n) [×p]→L[ℝ] 𝕜 :=
  ∑ I, (coordinateMonomial I).smulRight (v I)

private theorem arrayMultilinear_basis (v : Arr 𝕜 ι n p) (I : Idx ι n p) :
    arrayMultilinear v (fun k => coordinateBasis (I k)) = v I := by
  classical
  simp only [arrayMultilinear, sum_apply, smulRight_apply, coordinateMonomial,
    compContinuousLinearMap_apply, mkPiAlgebra_apply, LinearMap.coe_toContinuousLinearMap',
    Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  rw [Finset.sum_eq_single_of_mem I (Finset.mem_univ I)]
  · simp
  · intro J _ hJ
    obtain ⟨k, hk⟩ : ∃ k, J k ≠ I k := Function.ne_iff.mp hJ
    rw [Finset.prod_eq_zero (Finset.mem_univ k) (ite_eq_right (Ne.symm hk)), zero_smul]

private theorem arrayMultilinear_sparse [DecidableEq ι] (v : Arr 𝕜 ι n p)
    (x : Fin p → ι) (w : Fin p → Amb n) :
    arrayMultilinear v (fun k => Pi.single (x k) (w k)) =
      ∑ J : Fin p → Fin n, (∏ k, w k (J k)) • v (fun k => (x k, J k)) := by
  simp_rw [← spin_expansion, ContinuousMultilinearMap.map_sum_finset,
    Fintype.piFinset_univ, map_smul_univ, arrayMultilinear_basis]

private theorem arrayMultilinear_swap (v : Arr 𝕜 ι n p)
    (hv : ∀ (I : Idx ι n p) (k l : Fin p), k ≠ l → v (I ∘ Equiv.swap k l) = -v I)
    (k l : Fin p) (hkl : k ≠ l) (w : Fin p → Ambient ι n) :
    arrayMultilinear v (w ∘ Equiv.swap k l) = -arrayMultilinear v w := by
  classical
  have he : (arrayMultilinear v).domDomCongr (Equiv.swap k l) = -arrayMultilinear v := by
    apply toMultilinearMap_injective
    apply (Module.Basis.ext_multilinear (fun _ => coordinateBasis))
    intro I
    change arrayMultilinear v (fun j => coordinateBasis ((I ∘ Equiv.swap k l) j)) =
      -arrayMultilinear v (fun j => coordinateBasis (I j))
    rw [arrayMultilinear_basis v (I ∘ Equiv.swap k l), arrayMultilinear_basis, hv I k l hkl]
  exact DFunLike.congr_fun he w

private theorem radial_basis_eval [DecidableEq ι] (v : Arr 𝕜 ι n p)
    (I : Idx ι n p) (k : Fin p) (x : ι) (z : Amb n) :
    arrayMultilinear v (Function.update (fun j => coordinateBasis (I j)) k (Pi.single x z)) =
      ∑ i, (z i : ℝ) • v (Function.update I k (x, i)) := by
  rw [← spin_expansion x z]
  change (arrayMultilinear v).toMultilinearMap
    (Function.update (fun j => coordinateBasis (I j)) k
      (∑ i, z i • coordinateBasis (x, i))) = _
  rw [MultilinearMap.map_update_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change arrayMultilinear v
    (Function.update (fun j => coordinateBasis (I j)) k (z i • coordinateBasis (x, i))) = _
  rw [map_update_smul]
  congr 1
  rw [← arrayMultilinear_basis v (Function.update I k (x, i))]
  congr 1
  funext j
  by_cases hj : j = k
  · subst j
    simp
  · simp [Function.update_of_ne hj]

private theorem radial_update_zero [DecidableEq ι] (q : Config ι n) (v : Arr 𝕜 ι n p)
    (hv : v ∈ fibre 𝕜 q p) (w : Fin p → Ambient ι n) (k : Fin p) (x : ι) :
    arrayMultilinear v (Function.update w k (Pi.single x (q x : Amb n))) = 0 := by
  cases p with
  | zero => exact k.elim0
  | succ p =>
    have hn : 0 < n := by
      by_contra! h
      have h0 : n = 0 := by omega
      subst n
      have hz : (q x : Amb 0) = 0 := Subsingleton.elim _ _
      have hq : ‖(q x : Amb 0)‖ = 1 := by simp
      simp [hz] at hq
    let R := (arrayMultilinear v).toMultilinearMap.curryMid k (Pi.single x (q x : Amb n))
    have hr : R = 0 := by
      apply Module.Basis.ext_multilinear (fun _ => coordinateBasis)
      intro I
      let J : Idx ι n (p + 1) := k.insertNth (α := fun _ => ι × Fin n) (x, ⟨0, hn⟩) I
      have hzero : arrayMultilinear v
          (Function.update (fun j => coordinateBasis (J j)) k (Pi.single x (q x : Amb n))) =
          0 := by
        rw [radial_basis_eval]
        simpa only [RCLike.real_smul_eq_coe_mul] using (hv.2 J k x)
      change arrayMultilinear v (k.insertNth (Pi.single x (q x : Amb n))
        (fun j => coordinateBasis (I j))) = 0
      convert hzero using 2
      funext j
      refine Fin.succAboveCases k ?_ (fun i => ?_) j
      · simp
      · simp [J]
    have he := DFunLike.congr_fun hr (fun i => w (k.succAbove i))
    change arrayMultilinear v (k.insertNth (Pi.single x (q x : Amb n))
      (fun i => w (k.succAbove i))) = 0 at he
    convert he using 2
    funext j
    refine Fin.succAboveCases k ?_ (fun i => ?_) j
    · simp
    · simp

private def siteMap (g : ι → Matrix (Fin n) (Fin n) ℝ) : Ambient ι n →L[ℝ] Ambient ι n :=
  ContinuousLinearMap.pi fun x => ((Matrix.toEuclideanLin (g x)).toContinuousLinearMap).comp
    (ContinuousLinearMap.proj x)

omit [Fintype ι] in
private theorem siteMap_single [DecidableEq ι] (g : ι → Matrix (Fin n) (Fin n) ℝ)
    (x : ι) (w : Amb n) :
    siteMap g (Pi.single x w) = Pi.single x (Matrix.toEuclideanLin (g x) w) := by
  funext y
  change Matrix.toEuclideanLin (g y) ((Pi.single x w : Ambient ι n) y) = _
  by_cases h : y = x
  · subst y
    simp
  · simp [Pi.single_eq_of_ne h]

private theorem matrix_basisVec (g : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    Matrix.toEuclideanLin g (basisVec i) j = g j i := by
  change (Matrix.mulVec g (Pi.single i 1)) j = _
  rw [Matrix.mulVec_single_one]
  rfl

private theorem arrayMultilinear_pull (g : ι → Matrix (Fin n) (Fin n) ℝ) (v : Arr 𝕜 ι n p) :
    arrayMultilinear (pullArr g v) =
      (arrayMultilinear v).compContinuousLinearMap (fun _ => siteMap g) := by
  classical
  apply toMultilinearMap_injective
  apply Module.Basis.ext_multilinear (fun _ => coordinateBasis)
  intro I
  change arrayMultilinear (pullArr g v) (fun k => coordinateBasis (I k)) =
    arrayMultilinear v (fun k => siteMap g (coordinateBasis (I k)))
  rw [arrayMultilinear_basis]
  simp only [coordinateBasis_apply, siteMap_single, arrayMultilinear_sparse, matrix_basisVec,
    RCLike.real_smul_eq_coe_mul]
  rfl

/-- Matrix pullback takes a tangential alternating array to one at the source spin. -/
theorem pullArr_mem_fibre (g : ι → Matrix (Fin n) (Fin n) ℝ) (q r : Config ι n)
    (hg : ∀ x, Matrix.toEuclideanLin (g x) (q x : Amb n) = (r x : Amb n))
    (v : Arr 𝕜 ι n p) (hv : v ∈ fibre 𝕜 r p) : pullArr g v ∈ fibre 𝕜 q p := by
  classical
  refine ⟨fun I k l hkl => ?_, fun I k x => ?_⟩
  · simp only [← arrayMultilinear_basis (pullArr g v), arrayMultilinear_pull,
      compContinuousLinearMap_apply]
    exact arrayMultilinear_swap v hv.1 k l hkl (fun j => siteMap g (coordinateBasis (I j)))
  · simp only [← RCLike.real_smul_eq_coe_mul, ← radial_basis_eval, arrayMultilinear_pull,
      compContinuousLinearMap_apply]
    have he : (fun j => siteMap g
        (Function.update (fun j => coordinateBasis (I j)) k (Pi.single x (q x : Amb n)) j)) =
        Function.update (fun j => siteMap g (coordinateBasis (I j))) k
          (Pi.single x (r x : Amb n)) := by
      funext j
      by_cases hj : j = k
      · subst j
        simp [siteMap_single, hg]
      · simp [Function.update_of_ne hj]
    rw [he]
    exact radial_update_zero r v hv _ k x

private theorem arrayMultilinear_frame (q : Config ι n) (v : Arr 𝕜 ι n p)
    (hv : v ∈ fibre 𝕜 q p) (I : Idx ι n p) :
    arrayMultilinear v (fun k => frame q (I k)) = v I := by
  classical
  let w (s : Finset (Fin p)) (k : Fin p) :=
    if k ∈ s then frame q (I k) else coordinateBasis (I k)
  have h (s : Finset (Fin p)) : arrayMultilinear v (w s) = v I := by
    induction s using Finset.induction_on with
    | empty => simpa only [w, Finset.notMem_empty, ite_false] using arrayMultilinear_basis v I
    | @insert k s hk ih =>
      have hu : w (insert k s) = Function.update (w s) k (frame q (I k)) := by
        funext j
        by_cases hj : j = k
        · subst j
          simp [w]
        · simp [w, hj]
      have huv : Function.update (w s) k (coordinateBasis (I k)) = w s := by
        conv_rhs => rw [← Function.update_eq_self k (w s)]
        simp [w, hk]
      have hframe : frame q (I k) = coordinateBasis (I k) -
          inner ℝ (q (I k).1 : Amb n) (basisVec (I k).2) •
            (Pi.single (I k).1 (q (I k).1 : Amb n) : Ambient ι n) := by
        simp [frame, ambFrame, ambient, tang, coordinateBasis_apply, Pi.single_sub, Pi.single_smul]
      rw [hu, hframe, map_update_sub, map_update_smul, radial_update_zero q v hv, smul_zero,
        sub_zero, huv, ih]
  simpa only [w, Finset.mem_univ, ite_true] using h Finset.univ

private def liftArray : Arr 𝕜 ι n p →ₗ[ℝ] (Ambient ι n) [⋀^Fin p]→L[ℝ] 𝕜 where
  toFun v := (Real.sqrt p.factorial / (p.factorial : ℝ)) •
    ContinuousMultilinearMap.alternatization (arrayMultilinear v)
  map_add' v w := by
    ext m
    simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.add_apply,
      alternatization_apply_apply, arrayMultilinear, sum_apply, PiLp.add_apply,
      ContinuousMultilinearMap.smulRight_apply, smul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    ext m
    simp only [RingHom.id_apply, ContinuousAlternatingMap.smul_apply,
      alternatization_apply_apply, arrayMultilinear, sum_apply, PiLp.smul_apply,
      ContinuousMultilinearMap.smulRight_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun I _ => ?_
    rw [smul_comm ((coordinateMonomial I) (m ∘ ⇑σ)) c, smul_comm (Equiv.Perm.sign σ) c,
      smul_comm (Real.sqrt p.factorial / (p.factorial : ℝ)) c]

private theorem liftArray_frame (q : Config ι n) (v : Arr 𝕜 ι n p)
    (hv : v ∈ fibre 𝕜 q p) (I : Idx ι n p) :
    liftArray v (fun k => frame q (I k)) = (Real.sqrt p.factorial) • v I := by
  classical
  let a : (Ambient ι n) [⋀^Fin p]→L[ℝ] 𝕜 :=
    { arrayMultilinear v with
      map_eq_zero_of_eq' := fun w k l hw hkl => by
        have he : w ∘ Equiv.swap k l = w := by
          funext j
          by_cases hj : j = k
          · subst j
            simpa using hw.symm
          · by_cases hj' : j = l
            · subst j
              simpa using hw
            · simp [Equiv.swap_apply_of_ne_of_ne hj hj']
        have h := arrayMultilinear_swap v hv.1 k l hkl w
        rw [he] at h
        have hz : (2 : ℝ) • arrayMultilinear v w = 0 := by
          rw [two_smul, ← eq_neg_iff_add_eq_zero]
          exact h
        exact (smul_eq_zero.mp hz).resolve_left (by norm_num) }
  have ha : ContinuousMultilinearMap.alternatization (arrayMultilinear v) = p.factorial • a := by
    apply ContinuousAlternatingMap.toAlternatingMap_injective
    rw [ContinuousMultilinearMap.alternatization_apply_toAlternatingMap]
    change MultilinearMap.alternatization a.toMultilinearMap = p.factorial • a.toAlternatingMap
    simpa only [Fintype.card_fin] using AlternatingMap.coe_alternatization a.toAlternatingMap
  change (Real.sqrt p.factorial / (p.factorial : ℝ)) •
    (ContinuousMultilinearMap.alternatization (arrayMultilinear v)) (fun k => frame q (I k)) = _
  rw [ha, ← Nat.cast_smul_eq_nsmul ℝ, ContinuousAlternatingMap.smul_apply, smul_smul]
  rw [div_mul_cancel₀ _ (by exact_mod_cast Nat.factorial_ne_zero p)]
  exact congrArg ((Real.sqrt p.factorial) • ·) (arrayMultilinear_frame q v hv I)

/-- A smooth ambient extension of tangential arrays yields a smooth ambient form. -/
theorem smooth_of_arrays (C : (ι → Amb n) → Arr 𝕜 ι n p)
    (hC : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) C)
    (hF : ∀ q : Config ι n, C (ambient q) ∈ fibre 𝕜 q p) :
    ∃ a : Smooth 𝕜 ι n p, ∀ q, arr (a.val q) = C (ambient q) := by
  let L : Arr 𝕜 ι n p →L[ℝ] (Ambient ι n) [⋀^Fin p]→L[ℝ] 𝕜 :=
    liftArray.toContinuousLinearMap
  refine ⟨⟨L ∘ C, L.contDiff.comp hC⟩, ?_⟩
  intro q
  apply WithLp.ofLp_injective 2
  funext I
  change (((Real.sqrt p.factorial)⁻¹ : ℝ) : 𝕜) *
    liftArray (C (ambient q)) (fun k => frame q (I k)) = C (ambient q) I
  rw [liftArray_frame q _ (hF q) I, ← RCLike.real_smul_eq_coe_mul, smul_smul,
    inv_mul_cancel₀ (Real.sqrt_ne_zero'.2 (by positivity)), one_smul]

end

end SigmaModel.Bg.HaarAverage
