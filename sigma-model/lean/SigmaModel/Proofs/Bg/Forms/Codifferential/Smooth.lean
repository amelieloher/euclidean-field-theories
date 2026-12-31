module

public import SigmaModel.Proofs.Bg.Forms.Codifferential.Frame
public import SigmaModel.Proofs.Bg.Forms.Classes.SmoothFormOfArray

/-!
The smooth representative of the codifferential in `SmoothFormCodiff`
(L229–L231, L5456–L5463, L5735).
-/

public section

open scoped InnerProductSpace

namespace SigmaModel.Bg.Codifferential

open FormCalc ContinuousAlternatingMap

variable {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜] {n p : ℕ}

/-- Component sums become sums of vectors in an alternating slot. -/
theorem sum_val_slot (a : Smooth 𝕜 ι n p) (q : Config ι n) (I : Idx ι n p)
    (k : Fin p) (x : ι) (c : Fin n → ℝ) :
    ∑ i, c i • a.val q (Function.update I k (x, i)) =
      a.toFun (ambient q) (Function.update (frame q ∘ I) k (∑ i, c i • frame q (x, i))) := by
  let A := (a.toFun (ambient q)).toAlternatingMap
  have he (i : Fin n) : frame q ∘ Function.update I k (x, i) =
      Function.update (frame q ∘ I) k (frame q (x, i)) := by
    funext j
    by_cases hj : j = k <;> simp [hj]
  change ∑ i, c i • A (frame q ∘ Function.update I k (x, i)) = _
  simp_rw [he, ← A.map_update_smul, ← A.map_update_sum]
  rfl

theorem radial_val (a : Smooth 𝕜 ι n p) (q : Config ι n) (I : Idx ι n p)
    (k : Fin p) (x : ι) :
    ∑ i, (q x : Amb n) i • a.val q (Function.update I k (x, i)) = 0 := by
  rw [sum_val_slot, radial_frame_sum]
  exact (a.toFun (ambient q)).toAlternatingMap.toMultilinearMap.map_update_zero _ _

theorem sum_val_head (a : Smooth 𝕜 ι n (p + 1)) (q : Config ι n) (I : Idx ι n p)
    (x : ι) (c : Fin n → ℝ) :
    ∑ i, c i • a.val q (Fin.cons (x, i) I) =
      (a.toFun (ambient q)).curryLeft (∑ i, c i • frame q (x, i)) (frame q ∘ I) := by
  let L := (ContinuousAlternatingMap.apply ℝ (ι → Amb n) 𝕜 (frame q ∘ I)).comp
    (a.toFun (ambient q)).curryLeft
  have h (i : Fin n) : a.val q (Fin.cons (x, i) I) = L (frame q (x, i)) := by
    change a.toFun (ambient q) (frame q ∘ Fin.cons (x, i) I) =
      a.toFun (ambient q) (Matrix.vecCons (frame q (x, i)) (frame q ∘ I))
    congr 1
    funext j
    exact Fin.cases rfl (fun _ => rfl) j
  simp_rw [h]
  change ∑ i, c i • L (frame q (x, i)) = L _
  simp_rw [_root_.map_sum, map_smul]

omit [Fintype ι] in
theorem cons_updated (b c : ι × Fin n) (I : Idx ι n p) (k : Fin p) :
    Fin.cons (α := fun _ => ι × Fin n) b (Function.update I k c) =
      Function.update (Fin.cons (α := fun _ => ι × Fin n) b I) k.succ c := by
  funext j
  refine Fin.cases ?_ (fun l => ?_) j
  · simp [Function.update_of_ne (Fin.succ_ne_zero k).symm]
  · by_cases hl : l = k <;> simp [hl]

private theorem directional_val (a : Smooth 𝕜 ι n (p + 1)) (q : Config ι n)
    (b : ι × Fin n) (I : Idx ι n p) (k : Fin p) (x : ι) :
    ∑ i, frame q b x i • a.val q (Fin.cons b (Function.update I k (x, i))) = 0 := by
  classical
  obtain ⟨y, j⟩ := b
  simp_rw [cons_updated]
  rw [sum_val_slot, frame_project_sum]
  by_cases hx : x = y
  · rw [ite_eq_left hx]
    apply (a.toFun (ambient q)).toAlternatingMap.map_eq_zero_of_eq _ (i := k.succ) (j := 0)
    · simp [Function.update_of_ne (Fin.succ_ne_zero k).symm]
    · exact Fin.succ_ne_zero _
  · rw [ite_eq_right hx]
    exact (a.toFun (ambient q)).toAlternatingMap.toMultilinearMap.map_update_zero _ _

private theorem radial_fderiv (a : Smooth 𝕜 ι n (p + 1)) (q : Config ι n)
    (b : ι × Fin n) (I : Idx ι n p) (k : Fin p) (x : ι) :
    ∑ i, (q x : Amb n) i •
      fderiv ℝ (a.coeff (Fin.cons b (Function.update I k (x, i)))) (ambient q) (frame q b) =
        0 := by
  let J (i : Fin n) : Idx ι n (p + 1) := Fin.cons b (Function.update I k (x, i))
  let F : (ι → Amb n) → 𝕜 := ∑ i, (coord x i : (ι → Amb n) → ℝ) • a.coeff (J i)
  have hzero (r : Config ι n) : F (ambient r) = 0 := by
    simp only [F, Finset.sum_apply, Pi.smul_apply', J, coord_apply, ambient, cons_updated]
    exact radial_val a r (Fin.cons b I) k.succ x
  have hd (i : Fin n) :=
    (coord x i).hasFDerivAt.smul
      ((smooth_coeff a (J i)).differentiable (by simp) (ambient q)).hasFDerivAt
  have h := HasFDerivAt.sum (u := Finset.univ) (fun i _ => hd i)
  have hz := fderiv_frame_eq_zero hzero q b h.differentiableAt
  rw [show fderiv ℝ F (ambient q) = _ from h.fderiv] at hz
  simp only [_root_.sum_apply, _root_.add_apply,
    ContinuousLinearMap.smulRight_apply, _root_.smul_apply, coord_apply,
    Finset.sum_add_distrib, ambient] at hz
  change (∑ i, (q x : Amb n) i • fderiv ℝ (a.coeff (J i)) (ambient q) (frame q b)) +
    (∑ i, frame q b x i • a.val q (J i)) = 0 at hz
  rw [show (∑ i, frame q b x i • a.val q (J i)) = 0 from directional_val a q b I k x,
    add_zero] at hz
  exact hz

private noncomputable def ambientCodiff (U : (ι → Amb n) → ℝ) (w : ι → ℝ)
    (a : Smooth 𝕜 ι n (p + 1)) (I : Idx ι n p) (u : ι → Amb n) : 𝕜 :=
  ∑ b : ι × Fin n, w b.1 •
    (fderiv ℝ U u (ambFrame u b) • a.coeff (Fin.cons b I) u -
      fderiv ℝ (a.coeff (Fin.cons b I)) u (ambFrame u b))

private theorem ambientCodiff_eq (U : (ι → Amb n) → ℝ) (w : ι → ℝ)
    (a : Smooth 𝕜 ι n (p + 1)) (q : Config ι n) (I : Idx ι n p) :
    ambientCodiff U w a I (ambient q) = a.codiff U w q I := by
  simp only [ambientCodiff, Smooth.codiff, RCLike.real_smul_eq_coe_mul]
  rfl

private theorem smooth_ambientCodiff {U : (ι → Amb n) → ℝ}
    (hU : ContDiff ℝ (↑(⊤ : ℕ∞)) U) (w : ι → ℝ)
    (a : Smooth 𝕜 ι n (p + 1)) (I : Idx ι n p) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (ambientCodiff U w a I) := by
  apply ContDiff.sum
  intro b _
  exact ((((hU.fderiv_right (by simp)).clm_apply (smooth_ambFrame b)).smul
      (smooth_coeff a (Fin.cons b I))).sub
        (((smooth_coeff a (Fin.cons b I)).fderiv_right (by simp)).clm_apply
          (smooth_ambFrame b))).const_smul (w b.1)

private theorem ambientCodiff_swap (U : (ι → Amb n) → ℝ) (w : ι → ℝ)
    (a : Smooth 𝕜 ι n (p + 1)) (I : Idx ι n p) (k l : Fin p) (hkl : k ≠ l)
    (u : ι → Amb n) :
    ambientCodiff U w a (I ∘ Equiv.swap k l) u = -ambientCodiff U w a I u := by
  have hs (b : ι × Fin n) :
      a.coeff (Fin.cons b (I ∘ Equiv.swap k l)) = -a.coeff (Fin.cons b I) := by
    funext v
    have he : Fin.cons b (I ∘ Equiv.swap k l) = (Fin.cons b I) ∘ Equiv.swap k.succ l.succ := by
      funext j
      refine Fin.cases ?_ (fun j => ?_) j
      · simp [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero k).symm
          (Fin.succ_ne_zero l).symm]
      · by_cases hj : j = k
        · simp [hj]
        · by_cases hj' : j = l
          · simp [hj']
          · simp [Equiv.swap_apply_of_ne_of_ne hj hj',
              Equiv.swap_apply_of_ne_of_ne (show j.succ ≠ k.succ from by simpa)
                (show j.succ ≠ l.succ from by simpa)]
    rw [he]
    change a.toFun v ((ambFrame v ∘ Fin.cons b I) ∘ Equiv.swap k.succ l.succ) =
      -a.toFun v (ambFrame v ∘ Fin.cons b I)
    exact (a.toFun v).toAlternatingMap.map_swap _ (i := k.succ) (j := l.succ)
      (Fin.succ_injective _ |>.ne hkl)
  simp only [ambientCodiff, hs, fderiv_neg, Pi.neg_apply, _root_.neg_apply, smul_neg, neg_sub_neg,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← smul_neg]
  congr 1
  abel

private theorem ambientCodiff_radial (U : (ι → Amb n) → ℝ) (w : ι → ℝ)
    (a : Smooth 𝕜 ι n (p + 1)) (q : Config ι n) (I : Idx ι n p) (k : Fin p) (x : ι) :
    ∑ i, (q x : Amb n) i • ambientCodiff U w a (Function.update I k (x, i)) (ambient q) =
      0 := by
  simp only [ambientCodiff, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun b _ => ?_
  simp only [smul_comm ((q x : Amb n) _) (w b.1), ← Finset.smul_sum, smul_sub,
    Finset.sum_sub_distrib]
  change w b.1 • (∑ i, (q x : Amb n) i • (fderiv ℝ U (ambient q) (frame q b) •
    a.val q (Fin.cons b (Function.update I k (x, i))))) -
    w b.1 • (∑ i, (q x : Amb n) i •
      fderiv ℝ (a.coeff (Fin.cons b (Function.update I k (x, i)))) (ambient q) (frame q b)) = 0
  simp_rw [smul_comm ((q x : Amb n) _) (fderiv ℝ U (ambient q) (frame q b)),
    ← Finset.smul_sum, cons_updated]
  have hd := radial_fderiv a q b I k x
  simp only [cons_updated] at hd
  rw [radial_val, hd]
  simp

/-- The pointwise codifferential is represented by a smooth ambient form. -/
theorem codiff_smooth {ι 𝕜 : Type} [Fintype ι] [RCLike 𝕜]
    {U : (ι → Amb n) → ℝ} (hU : ContDiff ℝ (↑(⊤ : ℕ∞)) U) (w : ι → ℝ)
    (a : Smooth 𝕜 ι n (p + 1)) :
    ∃ b : Smooth 𝕜 ι n p, b.val = a.codiff U w := by
  classical
  have hfibre (q : Config ι n) : arr (fun I => ambientCodiff U w a I (ambient q)) ∈
      fibre 𝕜 q p := by
    constructor
    · intro I k l hkl
      simp [arr, ambientCodiff_swap U w a I k l hkl]
    · intro I k x
      simp only [arr, WithLp.ofLp_toLp, ← RCLike.real_smul_eq_coe_mul,
        smul_comm ((q x : Amb n) _) (Real.sqrt ↑p.factorial)⁻¹,
        ← Finset.smul_sum, ambientCodiff_radial, smul_zero]
  obtain ⟨b, hb⟩ := SmoothFormOfArray.proof 𝕜 ι n p (ambientCodiff U w a)
    (smooth_ambientCodiff hU w a) hfibre
  exact ⟨b, funext fun q => funext fun I => (hb q I).trans (ambientCodiff_eq U w a q I)⟩

end SigmaModel.Bg.Codifferential





