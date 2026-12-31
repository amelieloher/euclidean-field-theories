module

public import SigmaModel.Proofs.Bg.Forms.Codifferential.Smooth
public import SigmaModel.Proofs.Bg.Forms.Codifferential.Rotation

/-!
Contracting the exterior derivative against a smooth form for `SmoothFormCodiff`
(L228–L231, L5456–L5463, L5735).
-/

public section

namespace SigmaModel.Bg.Codifferential

open FormCalc

variable {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜] {n p : ℕ}

private theorem sum_slot {κ : Type*} [Fintype κ]
    (A : (Fin (p + 1) → κ) → 𝕜)
    (hA : ∀ (k : Fin (p + 1)) b I, A (k.insertNth b I) = (-1 : 𝕜)^k.val * A (Fin.cons b I))
    (F : κ → (Fin p → κ) → 𝕜) (k : Fin (p + 1)) :
    (∑ J, (-1 : 𝕜)^k.val * F (J k) (k.removeNth J) * A J) =
      ∑ I, ∑ b, F b I * A (Fin.cons b I) := by
  rw [Finset.sum_comm, ← Fintype.sum_prod_type
    (fun t : κ × (Fin p → κ) => F t.1 t.2 * A (Fin.cons t.1 t.2))]
  refine (Fintype.sum_equiv (Fin.insertNthEquiv (fun _ => κ) k) _ _ ?_).symm
  rintro ⟨b, I⟩
  have hs : (-1 : 𝕜)^k.val * (-1 : 𝕜)^k.val = 1 := by
    rw [← mul_pow]
    simp
  let J := Fin.insertNth (α := fun _ => κ) k b I
  change F b I * A (Fin.cons b I) = (-1 : 𝕜)^k.val * F (J k) (k.removeNth J) * A J
  simp only [J, Fin.insertNth_apply_same, Fin.removeNth_insertNth, hA]
  linear_combination - (F b I * A (Fin.cons b I)) * hs

private theorem val_insertNth (a : Smooth 𝕜 ι n (p + 1)) (q : Config ι n)
    (k : Fin (p + 1)) (b : ι × Fin n) (I : Idx ι n p) :
    a.val q (k.insertNth b I) = (-1 : 𝕜)^k.val * a.val q (Fin.cons b I) := by
  have he : frame q ∘ k.insertNth b I = k.insertNth (frame q b) (frame q ∘ I) := by
    ext j
    refine Fin.succAboveCases k ?_ (fun l => ?_) j <;> simp [Function.comp_def]
  change a.toFun (ambient q) (frame q ∘ k.insertNth b I) = _
  rw [he, ContinuousAlternatingMap.map_insertNth]
  simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  congr 2
  funext j
  exact Fin.cases rfl (fun _ => rfl) j

private theorem frozen_contraction (a : Smooth 𝕜 ι n (p + 1)) (b : Smooth 𝕜 ι n p)
    (w : ι → ℝ) (q : Config ι n) :
    ∑ J, star (b.ext w q J) * a.val q J =
      (p + 1 : 𝕜) * ∑ I, ∑ c : ι × Fin n, (w c.1 : 𝕜) *
        star (fderiv ℝ b.toFun (ambient q) (frame q c) (frame q ∘ I)) *
          a.val q (Fin.cons c I) := by
  simp only [← starRingEnd_apply, Smooth.ext, map_sum, map_mul, map_pow, map_neg, map_one,
    RCLike.conj_ofReal, Finset.sum_mul]
  rw [Finset.sum_comm]
  have h (k : Fin (p + 1)) := sum_slot (a.val q) (val_insertNth a q)
    (fun c I => (w c.1 : 𝕜) *
      star (fderiv ℝ b.toFun (ambient q) (frame q c) (frame q ∘ I))) k
  simp only [starRingEnd_apply]
  let S := ∑ I, ∑ c : ι × Fin n, (w c.1 : 𝕜) *
    star (fderiv ℝ b.toFun (ambient q) (frame q c) (frame q ∘ I)) *
      a.val q (Fin.cons c I)
  calc
    _ = ∑ _ : Fin (p + 1), S := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simpa only [S, mul_assoc, Function.comp_def, Fin.removeNth] using h k
    _ = _ := by simp [S, nsmul_eq_mul]

omit [Fintype ι] in
private theorem frame_entry_symm (q : Config ι n) (x : ι) (i j : Fin n) :
    frame q (x, i) x j = frame q (x, j) x i := by
  classical
  simp only [frame, ambFrame, Pi.single_eq_same, tang, ambient, FormClasses.inner_basisVec,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  simp only [basisVec, PiLp.single_apply]
  rw [mul_comm ((q x : Amb n) i)]
  congr 1
  by_cases h : i = j <;> simp [h, Ne.symm]

private theorem radial_correction (a : Smooth 𝕜 ι n (p + 1)) (q : Config ι n)
    (I : Idx ι n p) (k : Fin p) (w : ι → ℝ) :
    ∑ c : ι × Fin n, (w c.1 : 𝕜) *
      (coord (I k).1 (I k).2 (frame q c) : 𝕜) * a.val q (Fin.cons c I) = 0 := by
  classical
  generalize he : I k = d
  obtain ⟨x, j⟩ := d
  rw [Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun y _ => ?_
  by_cases hy : x = y
  · subst y
    have hz : ∑ i, frame q (x, j) x i • a.val q (Fin.cons (x, i) I) = 0 := by
      rw [sum_val_head, frame_project_sum]
      simp only [ite_true, ContinuousAlternatingMap.curryLeft_apply_apply]
      apply (a.toFun (ambient q)).toAlternatingMap.map_eq_zero_of_eq _ (i := 0) (j := k.succ)
      · simpa using (congrArg (frame q) he).symm
      · exact (Fin.succ_ne_zero _).symm
    change ∑ i, (w x : 𝕜) * (coord x j (frame q (x, i)) : 𝕜) *
      a.val q (Fin.cons (x, i) I) = 0
    simp only [coord_apply, frame_entry_symm q x _ j]
    simp_rw [mul_assoc (w x : 𝕜), ← RCLike.real_smul_eq_coe_mul
      (frame q (x, j) x _) (a.val q _)]
    rw [← Finset.mul_sum, hz, mul_zero]
  · refine Finset.sum_eq_zero fun i _ => ?_
    simp [coord_apply, frame, ambFrame, hy]

private theorem tangent_correction (a : Smooth 𝕜 ι n (p + 1)) (b : Smooth 𝕜 ι n p)
    (q : Config ι n) (c : ι × Fin n) (k : Fin p) :
    ∑ I : Idx ι n p, (coord (I k).1 (I k).2 (ambient q) : 𝕜) *
      star (b.toFun (ambient q) (Function.update (frame q ∘ I) k
        (atSite (I k).1 (frame q c (I k).1)))) * a.val q (Fin.cons c I) = 0 := by
  classical
  cases p with
  | zero => exact Fin.elim0 k
  | succ p =>
    let F (I : Idx ι n (p + 1)) := (coord (I k).1 (I k).2 (ambient q) : 𝕜) *
      star (b.toFun (ambient q) (Function.update (frame q ∘ I) k
        (atSite (I k).1 (frame q c (I k).1)))) * a.val q (Fin.cons c I)
    change ∑ I, F I = 0
    rw [← Fintype.sum_equiv (Fin.insertNthEquiv (fun _ => ι × Fin n) k)
      (fun t => F (k.insertNth t.1 t.2)) F (fun _ => rfl), Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun J _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun x _ => ?_
    let I : Idx ι n (p + 1) := k.insertNth (x, c.2) J
    have hI (i : Fin n) : k.insertNth (x, i) J = Function.update I k (x, i) := by simp [I]
    have he (i : Fin n) :
        Function.update (frame q ∘ k.insertNth (x, i) J) k (atSite x (frame q c x)) =
          Function.update (frame q ∘ I) k (atSite x (frame q c x)) := by
      funext l
      by_cases hl : l = k <;> simp [hI, hl]
    simp only [F, Fin.insertNth_apply_same, coord_apply, ambient, he]
    let K := star (b.toFun (ambient q) (Function.update (frame q ∘ I) k
      (atSite x (frame q c x))))
    change ∑ i, ((q x : Amb n) i : 𝕜) * K * a.val q (Fin.cons c (k.insertNth (x, i) J)) = 0
    simp_rw [hI, cons_updated]
    calc
      _ = K * ∑ i, (q x : Amb n) i •
          a.val q (Function.update (Fin.cons c I) k.succ (x, i)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [RCLike.real_smul_eq_coe_mul]
        ring
      _ = 0 := by rw [radial_val, mul_zero]

/-- Contraction of the exterior derivative can differentiate the moving coefficients. -/
theorem exterior_contraction (a : Smooth 𝕜 ι n (p + 1)) (b : Smooth 𝕜 ι n p)
    (w : ι → ℝ) (q : Config ι n) :
    ∑ J, star (b.ext w q J) * a.val q J =
      (p + 1 : 𝕜) * ∑ I, ∑ c : ι × Fin n, (w c.1 : 𝕜) *
        star (frameDeriv (b.coeff I) q c) * a.val q (Fin.cons c I) := by
  classical
  rw [frozen_contraction]
  congr 1
  have hf (I : Idx ι n p) (c : ι × Fin n) :
      frameDeriv (b.coeff I) q c =
        fderiv ℝ b.toFun (ambient q) (frame q c) (frame q ∘ I) +
          ∑ k, b.toFun (ambient q) (Function.update (frame q ∘ I) k
            (fderiv ℝ (ambFrame · (I k)) (ambient q) (frame q c))) :=
    fderiv_coeff b I (ambient q) (frame q c)
  symm
  simp only [← starRingEnd_apply, hf, map_add, map_sum, mul_add, add_mul, Finset.sum_add_distrib]
  rw [add_eq_left]
  simp only [Finset.mul_sum, Finset.sum_mul]
  have hmove (I : Idx ι n p) (c : ι × Fin n) (k : Fin p) :
      b.toFun (ambient q) (Function.update (frame q ∘ I) k
        (fderiv ℝ (ambFrame · (I k)) (ambient q) (frame q c))) =
      -(coord (I k).1 (I k).2 (frame q c)) •
        b.toFun (ambient q) (Function.update (frame q ∘ I) k
          (atSite (I k).1 (ambient q (I k).1))) -
      coord (I k).1 (I k).2 (ambient q) •
        b.toFun (ambient q) (Function.update (frame q ∘ I) k
          (atSite (I k).1 (frame q c (I k).1))) := by
    rw [fderiv_ambFrame, ← neg_smul]
    let B := (b.toFun (ambient q)).toAlternatingMap
    rw [show b.toFun (ambient q) (Function.update (frame q ∘ I) k _) = _ from
      B.toMultilinearMap.map_update_sub _ _ _ _]
    change B (Function.update (frame q ∘ I) k _) -
      B (Function.update (frame q ∘ I) k _) = _
    rw [B.map_update_smul, B.map_update_smul]
    rfl
  simp_rw [hmove, RCLike.real_smul_eq_coe_mul, map_sub, map_mul, map_neg,
    RCLike.conj_ofReal, starRingEnd_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]
  suffices
      ∑ I, ∑ c : ι × Fin n, ∑ k : Fin p,
        (w c.1 : 𝕜) * (-↑(coord (I k).1 (I k).2 (frame q c)) *
          star (b.toFun (ambient q) (Function.update (frame q ∘ I) k
            (atSite (I k).1 (ambient q (I k).1))))) * a.val q (Fin.cons c I) = 0 by
    rw [this, zero_sub, neg_eq_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp_rw [mul_assoc (w c.1 : 𝕜), ← Finset.mul_sum, tangent_correction, mul_zero]
  refine Finset.sum_eq_zero fun I _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ => ?_
  let K := star (b.toFun (ambient q) (Function.update (frame q ∘ I) k
    (atSite (I k).1 (ambient q (I k).1))))
  change ∑ c : ι × Fin n, (w c.1 : 𝕜) * (-↑(coord (I k).1 (I k).2 (frame q c)) * K) *
    a.val q (Fin.cons c I) = 0
  simp_rw [show ∀ (u v z : 𝕜), u * (-v * K) * z = -K * (u * v * z) from by
    intros; ring, ← Finset.mul_sum, radial_correction, mul_zero]

end SigmaModel.Bg.Codifferential




