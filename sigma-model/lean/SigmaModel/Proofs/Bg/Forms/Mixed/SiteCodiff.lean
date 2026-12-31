module

public import SigmaModel.Proofs.Bg.Forms.Mixed.SiteProjection
import SigmaModel.Proofs.Bg.Forms.Codifferential.Smooth

/-!
The codifferential at one site in a representative with vanishing radial
components, for `Bg.MixedSmooth` (L5456–L5463).
-/

public section

open scoped InnerProductSpace
open ContinuousAlternatingMap ContinuousLinearMap

namespace SigmaModel.Bg.MixedSmooth

open FormCalc Codifferential

variable {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜] {n p : ℕ}

local notation "E" => (ι → Amb n)

open Classical in
omit [Fintype ι] in
private theorem frame_atSite (q : Config ι n) (x : ι) (b : ι × Fin n) :
    atSite x (frame q b x) = if x = b.1 then frame q b else 0 := by
  classical
  rw [frame, ambFrame_eq, siteInclusion_apply]
  split_ifs with h
  · subst x
    rfl
  · exact _root_.map_zero _

/-- Insertion into the first slot, as a continuous linear map of alternating forms. -/
private noncomputable def insertFirst (v : E) :
    (E [⋀^Fin (p + 1)]→L[ℝ] 𝕜) →L[ℝ] (E [⋀^Fin p]→L[ℝ] 𝕜) :=
  (ContinuousLinearMap.apply ℝ _ v).comp curryLeftLI.toContinuousLinearMap

private theorem insertFirst_apply (A : E [⋀^Fin (p + 1)]→L[ℝ] 𝕜) (v : E)
    (J : Fin p → E) : insertFirst v A J = A (Matrix.vecCons v J) := by
  change A.curryLeft v J = _
  exact curryLeft_apply_apply A v J

omit [Fintype ι] in
theorem frame_cons (q : Config ι n) (b : ι × Fin n) (I : Idx ι n p) :
    (frame q ∘ Fin.cons b I) = Matrix.vecCons (frame q b) (frame q ∘ I) := by
  funext j
  exact Fin.cases rfl (fun _ => rfl) j

/-- A directional derivative along the ambient extension of a frame vector. -/
private noncomputable def along {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (b : ι × Fin n) (u : E) : F :=
  fderiv ℝ f u (ambFrame u b)

private theorem smooth_along {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) (b : ι × Fin n) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (along f b) :=
  (hf.fderiv_right (by simp)).clm_apply (smooth_ambFrame b)

private noncomputable def contract (x : ι) (i : Fin n)
    (A : E → E [⋀^Fin (p + 1)]→L[ℝ] 𝕜) (u : E) : E [⋀^Fin p]→L[ℝ] 𝕜 :=
  insertFirst (ambFrame u (x, i)) (A u)

private theorem smooth_contract (x : ι) (i : Fin n)
    {A : E → E [⋀^Fin (p + 1)]→L[ℝ] 𝕜} (hA : ContDiff ℝ (↑(⊤ : ℕ∞)) A) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (contract x i A) := by
  let B := Module.finBasis ℝ E
  let c (k : Fin (Module.finrank ℝ E)) : E →L[ℝ] ℝ :=
    (B.coord k).toContinuousLinearMap
  have he : contract x i A = fun u =>
      ∑ k, c k (ambFrame u (x, i)) • insertFirst (B k) (A u) := by
    funext u
    let v := ambFrame u (x, i)
    change (A u).curryLeft v = _
    calc
      _ = (A u).curryLeft (∑ k, B.repr v k • B k) :=
        congrArg (A u).curryLeft (B.sum_repr v).symm
      _ = _ := by
        simp only [_root_.map_sum, map_smul]
        rfl
  rw [he]
  refine ContDiff.sum fun k _ => ?_
  have hc : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun u => c k (ambFrame u (x, i))) :=
    (c k).contDiff.comp (smooth_ambFrame (x, i))
  have hI : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun u => insertFirst (B k) (A u)) :=
    (insertFirst (p := p) (𝕜 := 𝕜) (B k)).contDiff.comp hA
  exact hc.smul hI

/-- The ambient weighted contraction, before summation over frame directions. -/
private noncomputable def codiffTerm (U : E → ℝ) (x : ι) (i : Fin n) (a : Smooth 𝕜 ι n (p + 1))
    (u : E) : E [⋀^Fin p]→L[ℝ] 𝕜 :=
  along U (x, i) u • contract x i a.toFun u - contract x i (along a.toFun (x, i)) u

private theorem smooth_codiffTerm {U : E → ℝ} (hU : ContDiff ℝ (↑(⊤ : ℕ∞)) U)
    (x : ι) (i : Fin n) (a : Smooth 𝕜 ι n (p + 1)) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (codiffTerm U x i a) :=
  ((smooth_along hU _).smul (smooth_contract x i a.smooth)).sub
    (smooth_contract x i (smooth_along a.smooth _))

/-- Ambient form implementing the site codifferential on radial-vanishing representatives. -/
noncomputable def siteCodiff (U : E → ℝ) (hU : ContDiff ℝ (↑(⊤ : ℕ∞)) U) (x : ι)
    (a : Smooth 𝕜 ι n (p + 1)) : Smooth 𝕜 ι n p :=
  ⟨fun u => ∑ i, codiffTerm U x i a u, ContDiff.sum fun i _ => smooth_codiffTerm hU x i a⟩

open Classical in
private theorem vanish_update {x : ι} {a : Smooth 𝕜 ι n (p + 1)} (ha : RadialVanishing x a)
    (q : Config ι n) (V : Fin (p + 1) → E) (k : Fin (p + 1)) :
    a.toFun (ambient q) (Function.update V k (atSite x (ambient q x))) = 0 := by
  classical
  exact ha (ambient q) (by simp [ambient]) _ k (Function.update_self _ _ _)

open Classical in
private theorem head_derivative {x : ι} {a : Smooth 𝕜 ι n (p + 1)}
    (ha : RadialVanishing x a) (q : Config ι n) (I : Idx ι n p) (i : Fin n) :
    let b := (x, i)
    let V := frame q ∘ Fin.cons b I
    a.toFun (ambient q) (Function.update V 0 (fderiv ℝ (ambFrame · b) (ambient q) (frame q b))) =
      -(q x : Amb n) i • a.val q (Fin.cons b I) := by
  classical
  let V := frame q ∘ Fin.cons (x, i) I
  let A := (a.toFun (ambient q)).toAlternatingMap.toMultilinearMap
  change A (Function.update V 0 _) = _
  rw [fderiv_ambFrame, ← neg_smul, A.map_update_sub, A.map_update_smul, A.map_update_smul]
  have hz : A (Function.update V 0 (atSite x (ambient q x))) = 0 := vanish_update ha q V 0
  rw [hz, smul_zero, zero_sub, frame_atSite, ite_eq_left rfl]
  change -(coord x i (ambient q) • A (Function.update V 0 (V 0))) = _
  rw [Function.update_eq_self, coord_apply, neg_smul]
  rfl

open Classical in
private theorem tail_derivative {x : ι} {a : Smooth 𝕜 ι n (p + 1)}
    (ha : RadialVanishing x a) (q : Config ι n) (I : Idx ι n p) (i : Fin n) (k : Fin p) :
    let V := frame q ∘ Fin.cons (x, i) I
    a.toFun (ambient q) (Function.update V k.succ
      (fderiv ℝ (ambFrame · (I k)) (ambient q) (frame q (x, i)))) = 0 := by
  classical
  let V := frame q ∘ Fin.cons (x, i) I
  let A := (a.toFun (ambient q)).toAlternatingMap
  change A (Function.update V k.succ _) = 0
  rw [fderiv_ambFrame, ← neg_smul]
  change A.toMultilinearMap (Function.update V k.succ (_ - _)) = 0
  rw [A.toMultilinearMap.map_update_sub]
  simp only [A.toMultilinearMap.map_update_smul, frame_atSite]
  by_cases hk : (I k).1 = x
  · rw [ite_eq_left hk, hk]
    have hz := A.map_update_self V (Fin.succ_ne_zero k)
    change A (Function.update V k.succ (frame q (x, i))) = 0 at hz
    change _ • a.toFun (ambient q) (Function.update V k.succ (atSite x (ambient q x))) -
      _ • A (Function.update V k.succ (frame q (x, i))) = 0
    rw [vanish_update ha, hz, smul_zero, smul_zero, sub_self]
  · rw [ite_eq_right hk]
    have hz : coord (I k).1 (I k).2 (frame q (x, i)) = 0 := by
      rw [coord_apply, frame, ambFrame_eq, siteInclusion_apply, ite_eq_right hk]
      rfl
    rw [hz, neg_zero, zero_smul, A.toMultilinearMap.map_update_zero, smul_zero, sub_self]

omit [Fintype ι] in
private theorem ambFrame_ambient (q : Config ι n) (c : ι × Fin n) :
    ambFrame (ambient q) c = frame q c := rfl

private theorem coeff_derivative {x : ι} {a : Smooth 𝕜 ι n (p + 1)}
    (ha : RadialVanishing x a) (q : Config ι n) (I : Idx ι n p) (i : Fin n) :
    fderiv ℝ (a.coeff (Fin.cons (x, i) I)) (ambient q) (frame q (x, i)) =
      fderiv ℝ a.toFun (ambient q) (frame q (x, i)) (frame q ∘ Fin.cons (x, i) I) -
        (q x : Amb n) i • a.val q (Fin.cons (x, i) I) := by
  rw [fderiv_coeff, Fin.sum_univ_succ]
  simp only [ambFrame_ambient, Fin.cons_zero, Fin.cons_succ]
  let V := frame q ∘ Fin.cons (x, i) I
  change fderiv ℝ a.toFun (ambient q) (frame q (x, i)) V +
      (a.toFun (ambient q) (Function.update V 0
        (fderiv ℝ (ambFrame · (x, i)) (ambient q) (frame q (x, i)))) +
      ∑ k : Fin p, a.toFun (ambient q) (Function.update V k.succ
        (fderiv ℝ (ambFrame · (I k)) (ambient q) (frame q (x, i))))) = _
  have h := head_derivative ha q I i
  change a.toFun (ambient q) (Function.update V 0 _) = _ at h
  rw [h]
  have ht : (∑ k : Fin p, a.toFun (ambient q) (Function.update V k.succ
      (fderiv ℝ (ambFrame · (I k)) (ambient q) (frame q (x, i))))) = 0 :=
    Finset.sum_eq_zero fun k _ => tail_derivative ha q I i k
  rw [ht, add_zero, neg_smul, sub_eq_add_neg]

theorem siteCodiff_val {U : E → ℝ} (hU : ContDiff ℝ (↑(⊤ : ℕ∞)) U)
    {x : ι} {a : Smooth 𝕜 ι n (p + 1)} (ha : RadialVanishing x a) :
    (siteCodiff U hU x a).val = a.codiff U (siteSpeed x) := by
  classical
  funext q I
  rw [Smooth.codiff, Fintype.sum_prod_type, Finset.sum_eq_single x]
  rotate_left
  · intro y _ hy
    simp [siteSpeed, hy]
  · simp
  simp only [siteSpeed, ite_true, RCLike.ofReal_one, one_mul, coeff_derivative ha,
    ← RCLike.real_smul_eq_coe_mul]
  have he (i : Fin n) : codiffTerm U x i a (ambient q) (frame q ∘ I) =
      fderiv ℝ U (ambient q) (frame q (x, i)) • a.val q (Fin.cons (x, i) I) -
        fderiv ℝ a.toFun (ambient q) (frame q (x, i)) (frame q ∘ Fin.cons (x, i) I) := by
    simp only [codiffTerm, ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply,
      contract, insertFirst_apply, along, ambFrame_ambient, ← frame_cons]
    rfl
  change (∑ i, codiffTerm U x i a (ambient q)) (frame q ∘ I) = _
  simp only [ContinuousAlternatingMap.sum_apply, he,
    show ∀ A B C : 𝕜, A - (B - C) = A - B + C from by intros; abel,
    Finset.sum_add_distrib]
  have hz : ∑ i, (q x : Amb n) i • a.val q (Fin.cons (x, i) I) = 0 := by
    rw [sum_val_head, radial_frame_sum, _root_.map_zero]
    rfl
  -- The derivative of the contraction slot, summed over the Parseval frame, vanishes.
  rw [hz, add_zero]

private theorem frame_deriv_of_site_zero (u d : E) (x : ι) (i : Fin n) (hd : d x = 0) :
    fderiv ℝ (ambFrame · (x, i)) u d = 0 := by
  rw [fderiv_ambFrame, coord_apply, hd]
  simp

private theorem along_deriv_of_site_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) (x : ι) (i : Fin n) (u d : E)
    (hd : d x = 0) :
    fderiv ℝ (along f (x, i)) u d = fderiv ℝ (fderiv ℝ f) u d (ambFrame u (x, i)) := by
  change fderiv ℝ (fun z => fderiv ℝ f z (ambFrame z (x, i))) u d = _
  rw [fderiv_clm_apply ((hf.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero u)
    ((smooth_ambFrame (x, i)).differentiable (by simp) u)]
  simp [frame_deriv_of_site_zero u d x i hd]

private theorem contract_deriv_of_site_zero {A : E → E [⋀^Fin (p + 1)]→L[ℝ] 𝕜}
    (hA : ContDiff ℝ (↑(⊤ : ℕ∞)) A) (x : ι) (i : Fin n) (u d : E) (hd : d x = 0) :
    fderiv ℝ (contract x i A) u d = insertFirst (ambFrame u (x, i)) (fderiv ℝ A u d) := by
  apply ContinuousAlternatingMap.ext
  intro v
  let V (z : E) := Matrix.vecCons (ambFrame z (x, i)) v
  have hV (k : Fin (p + 1)) : DifferentiableAt ℝ (fun z => V z k) u := by
    refine Fin.cases ?_ (fun j => ?_) k
    · exact (smooth_ambFrame (x, i)).differentiable (by simp) u
    · exact differentiableAt_const (v j)
  have hz (k : Fin (p + 1)) : fderiv ℝ (fun z => V z k) u d = 0 := by
    refine Fin.cases ?_ (fun j => ?_) k
    · exact frame_deriv_of_site_zero u d x i hd
    · change fderiv ℝ (fun _ : E => v j) u d = 0
      simp
  let P := ContinuousAlternatingMap.apply ℝ E 𝕜 v
  have hf := (smooth_contract x i hA).differentiable (by simp) u
  have h := (P.hasFDerivAt.comp u hf.hasFDerivAt).fderiv
  have he : P ∘ contract x i A = fun z => A z (V z) := by
    funext z
    exact insertFirst_apply (A z) (ambFrame z (x, i)) v
  rw [he] at h
  calc
    _ = fderiv ℝ (fun z => A z (V z)) u d :=
      (congrArg (fun (L : E →L[ℝ] 𝕜) => L d) h).symm
    _ = _ := by
      rw [fderiv_continuousAlternatingMap_apply_apply
        (hA.differentiable (by simp) u) hV d]
      simp only [hz, insertFirst_apply]
      have hs : (∑ k, A u (Function.update (V u) k 0)) = 0 :=
        Finset.sum_eq_zero fun k _ =>
          (A u).toAlternatingMap.toMultilinearMap.map_update_zero _ _
      rw [hs, add_zero]

private theorem codiffTerm_deriv {U : E → ℝ} (hU : ContDiff ℝ (↑(⊤ : ℕ∞)) U)
    (a : Smooth 𝕜 ι n (p + 1)) (x : ι) (i : Fin n) (u d : E) (hd : d x = 0) :
    fderiv ℝ (codiffTerm U x i a) u d =
      along U (x, i) u • insertFirst (ambFrame u (x, i)) (fderiv ℝ a.toFun u d) +
      fderiv ℝ (fderiv ℝ U) u d (ambFrame u (x, i)) • contract x i a.toFun u -
      insertFirst (ambFrame u (x, i)) (fderiv ℝ (fderiv ℝ a.toFun) u d (ambFrame u (x, i))) := by
  have h₁ := (smooth_along hU (x, i)).differentiable (by simp) u
  have h₂ := (smooth_contract x i a.smooth).differentiable (by simp) u
  have h₃ := (smooth_contract x i (smooth_along a.smooth (x, i))).differentiable (by simp) u
  change fderiv ℝ (along U (x, i) • contract x i a.toFun -
    contract x i (along a.toFun (x, i))) u d = _
  rw [fderiv_sub (h₁.smul h₂) h₃, fderiv_smul h₁ h₂]
  simp only [_root_.sub_apply, _root_.add_apply,
    ContinuousLinearMap.smulRight_apply, _root_.smul_apply,
    contract_deriv_of_site_zero a.smooth x i u d hd,
    contract_deriv_of_site_zero (smooth_along a.smooth (x, i)) x i u d hd,
    along_deriv_of_site_zero hU x i u d hd, along_deriv_of_site_zero a.smooth x i u d hd]

private noncomputable def exteriorMap (w : ι → ℝ) :
    (E →L[ℝ] E [⋀^Fin p]→L[ℝ] 𝕜) →L[ℝ] (E [⋀^Fin (p + 1)]→L[ℝ] 𝕜) :=
  (alternatizeUncurryFinCLM ℝ E 𝕜).comp
    ((compL ℝ E E (E [⋀^Fin p]→L[ℝ] 𝕜)).flip (speedMap w))

private theorem exterior_deriv (w : ι → ℝ) (a : Smooth 𝕜 ι n p) (u : E) :
    fderiv ℝ (a.d w).toFun u = (exteriorMap w).comp (fderiv ℝ (fderiv ℝ a.toFun) u) := by
  have hd := (a.smooth.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero u
  change fderiv ℝ (exteriorMap w ∘ fderiv ℝ a.toFun) u = _
  exact ((exteriorMap w).hasFDerivAt (x := fderiv ℝ a.toFun u).comp u hd.hasFDerivAt).fderiv

private theorem exterior_insertFirst (L : E →L[ℝ] E)
    (K : E →L[ℝ] E [⋀^Fin (p + 1)]→L[ℝ] 𝕜)
    (X : E) (hX : L X = 0) (v : Fin (p + 1) → E) :
    alternatizeUncurryFin (K.comp L) (Matrix.vecCons X v) =
      -(∑ k, (-1 : ℤ) ^ k.val • K (L (v k)) (Matrix.vecCons X (k.removeNth v))) := by
  rw [alternatizeUncurryFin_apply, Fin.sum_univ_succ]
  simp only [Matrix.cons_val_zero, comp_apply, hX, _root_.map_zero]
  have hz : ((0 : E [⋀^Fin (p + 1)]→L[ℝ] 𝕜) (Fin.removeNth 0 (Matrix.vecCons X v))) = 0 := rfl
  rw [hz, smul_zero, zero_add, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have he : k.succ.removeNth (Matrix.vecCons X v) = Matrix.vecCons X (k.removeNth v) := by
    funext j
    refine Fin.cases ?_ (fun l => ?_) j
    · simp [Fin.removeNth]
    · simp [Fin.removeNth, Fin.succ_succAbove_succ]
  rw [he]
  simp [Fin.val_succ, pow_succ, mul_neg, neg_smul]

private theorem codiff_exterior_term {U : E → ℝ} (hU : ContDiff ℝ (↑(⊤ : ℕ∞)) U)
    (a : Smooth 𝕜 ι n (p + 1)) {x y : ι} (hxy : x ≠ y) (i : Fin n)
    (u : E) (v : Fin (p + 1) → E) :
    codiffTerm U x i (a.d (siteSpeed y)) u v +
      (∑ k, (-1 : ℤ) ^ k.val • fderiv ℝ (codiffTerm U x i a) u
        (speedMap (siteSpeed y) (v k)) (k.removeNth v)) =
      ∑ k, (-1 : ℤ) ^ k.val •
        (fderiv ℝ (fderiv ℝ U) u (speedMap (siteSpeed y) (v k)) (ambFrame u (x, i)) •
          a.toFun u (Matrix.vecCons (ambFrame u (x, i)) (k.removeNth v))) := by
  let X := ambFrame u (x, i)
  let L := speedMap (n := n) (siteSpeed y)
  have hX : L X = 0 := by
    rw [show X = atSite x _ from ambFrame_eq (x, i) u]
    exact speedMap_site_zero x y hxy _
  have h₁ : (a.d (siteSpeed y)).toFun u (Matrix.vecCons X v) =
      -(∑ k, (-1 : ℤ) ^ k.val •
        fderiv ℝ a.toFun u (L (v k)) (Matrix.vecCons X (k.removeNth v))) :=
    exterior_insertFirst L _ X hX v
  have h₂ : fderiv ℝ (a.d (siteSpeed y)).toFun u X (Matrix.vecCons X v) =
      -(∑ k, (-1 : ℤ) ^ k.val •
        fderiv ℝ (fderiv ℝ a.toFun) u X (L (v k)) (Matrix.vecCons X (k.removeNth v))) := by
    rw [exterior_deriv]
    exact exterior_insertFirst L _ X hX v
  have hs : IsSymmSndFDerivAt ℝ a.toFun u :=
    a.smooth.contDiffAt.isSymmSndFDerivAt (by simp)
  have hd (k : Fin (p + 1)) := codiffTerm_deriv hU a x i u (L (v k))
    (speedMap_site_apply x y hxy _)
  change codiffTerm U x i (a.d (siteSpeed y)) u v +
    (∑ k, (-1 : ℤ) ^ k.val • fderiv ℝ (codiffTerm U x i a) u (L (v k)) (k.removeNth v)) =
    ∑ k, (-1 : ℤ) ^ k.val •
      (fderiv ℝ (fderiv ℝ U) u (L (v k)) X • a.toFun u (Matrix.vecCons X (k.removeNth v)))
  simp only [hd, ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, contract, insertFirst_apply]
  have he : codiffTerm U x i (a.d (siteSpeed y)) u v =
      fderiv ℝ U u X • (a.d (siteSpeed y)).toFun u (Matrix.vecCons X v) -
      fderiv ℝ (a.d (siteSpeed y)).toFun u X (Matrix.vecCons X v) := by
    simp only [codiffTerm, contract, insertFirst_apply, along, ContinuousAlternatingMap.sub_apply,
      ContinuousAlternatingMap.smul_apply, X]
  rw [he, h₁, h₂]
  rw [smul_neg, Finset.smul_sum]
  simp only [smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    smul_comm (fderiv ℝ U u X : ℝ) (_ : ℤ)]
  simp only [hs X, along, X]
  abel

/-- The two orders of site differentiation leave only the mixed derivative of the density. -/
theorem mixed_pointwise {U : E → ℝ} (hU : ContDiff ℝ (↑(⊤ : ℕ∞)) U)
    {x y : ι} (hxy : x ≠ y) {a : Smooth 𝕜 ι n (p + 1)} (ha : RadialVanishing x a)
    (q : Config ι n) (J : Idx ι n (p + 1)) :
    (a.d (siteSpeed y)).codiff U (siteSpeed x) q J + (siteCodiff U hU x a).ext (siteSpeed y) q J =
      ∑ i : Fin n, ∑ k : Fin (p + 1), (-1 : ℤ) ^ k.val •
        (fderiv ℝ (fderiv ℝ U) (ambient q)
          (speedMap (siteSpeed y) (frame q (J k))) (frame q (x, i)) •
          a.val q (Fin.cons (x, i) (k.removeNth J))) := by
  rw [← siteCodiff_val hU (radial_exterior hxy ha), ← Smooth.val_d]
  change (∑ i, codiffTerm U x i (a.d (siteSpeed y)) (ambient q)) (frame q ∘ J) +
    (alternatizeUncurryFin ((fderiv ℝ (fun u => ∑ i, codiffTerm U x i a u) (ambient q)).comp
      (speedMap (siteSpeed y)))) (frame q ∘ J) = _
  have hsum : (fun u => ∑ i, codiffTerm U x i a u) = ∑ i, codiffTerm U x i a := by
    funext u
    rw [Finset.sum_apply]
  rw [hsum, fderiv_sum (fun i _ => (smooth_codiffTerm hU x i a).differentiable (by simp) _)]
  simp only [alternatizeUncurryFin_apply, ContinuousLinearMap.comp_apply,
    _root_.sum_apply, ContinuousAlternatingMap.sum_apply, Finset.smul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := Fin (p + 1))), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hv (k : Fin (p + 1)) : k.removeNth (frame q ∘ J) = frame q ∘ k.removeNth J := rfl
  have h := codiff_exterior_term hU a hxy i (ambient q) (frame q ∘ J)
  simp only [ambFrame_ambient, hv, ← frame_cons] at h
  simp only [Smooth.val, Smooth.coeff, ambFrame_ambient]
  exact h

end SigmaModel.Bg.MixedSmooth



