module

public import YMFlow.M2.Proofs.FixedField.S1.Tk

/-!
# l.fixedfield, Step 1: the free coordinates of a field which vanishes on the tree

`crd A = (⟨lieBasis α, A_f⟩)_{f,α}`; `ι(crd A) = A` if `A = 0` on the tree; `‖A‖ ≤ ‖crd A‖`;
`‖a‖² = Σ_f ‖(ιa)_f‖² ≤ #free ‖ιa‖²`; a bilinear form at `ιw` in the basis directions, and the lower bound
`c‖w‖² ≤ D(ιw, ιw)` from `HessGeT`.
-/

@[expose] public section

noncomputable section

open YMFlow.Lib.SUChart (coordE_apply)

namespace YMFlow.M2.Proofs.FixedField.S1

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {Lc : ℕ+}

/-- The free coordinates of a fine field. -/
def crd (K : Construction N ε) (Lc : ℕ+) (A : Fld K Lc) : FE K Lc :=
  WithLp.toLp 2 (fun q : FreeT K.b (K.fineSide Lc) × LieIdx N => inner ℝ (lieBasis N q.2) (A q.1.1))

theorem iotaF_crd {A : Fld K Lc} (hA : ∀ e, inTreeT K.b e → A e = 0) : iotaF K Lc (crd K Lc A) = A := by
  funext e
  by_cases he : inTreeT K.b e
  · rw [iotaF_tree K Lc _ he, hA e he]
  · rw [iotaF_free K Lc _ ⟨e, he⟩, coordE_apply]
    exact (lieBasis N).sum_repr' (A e)

theorem norm_sq_crd (A : Fld K Lc) : ‖crd K Lc A‖ ^ 2 = ∑ f : FreeT K.b (K.fineSide Lc), ‖A f.1‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← (lieBasis N).sum_sq_inner_right (A f.1)]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp [crd]

theorem norm_le_crd {A : Fld K Lc} (hA : ∀ e, inTreeT K.b e → A e = 0) : ‖A‖ ≤ ‖crd K Lc A‖ := by
  have h0 : 0 ≤ ‖crd K Lc A‖ := norm_nonneg _
  refine (pi_norm_le_iff_of_nonneg h0).2 fun e => ?_
  by_cases he : inTreeT K.b e
  · rw [hA e he, norm_zero]; exact norm_nonneg _
  · refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [norm_sq_crd]
    have hs := Finset.single_le_sum (s := (Finset.univ : Finset (FreeT K.b (K.fineSide Lc))))
      (f := fun f => ‖A f.1‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ (⟨e, he⟩ : FreeT K.b (K.fineSide Lc)))
    exact hs

theorem crd_iotaF (a : FE K Lc) : crd K Lc (iotaF K Lc a) = a := by
  ext q
  simp only [crd, PiLp.toLp_apply]
  rw [iotaF_free K Lc a q.1, coordE_apply, inner_sum]
  simp only [inner_smul_right, (lieBasis N).inner_eq_ite]
  simp

theorem norm_sq_le_card (a : FE K Lc) :
    ‖a‖ ^ 2 ≤ Fintype.card (FreeT K.b (K.fineSide Lc)) * ‖iotaF K Lc a‖ ^ 2 := by
  conv_lhs => rw [← crd_iotaF a]
  rw [norm_sq_crd]
  calc ∑ f : FreeT K.b (K.fineSide Lc), ‖iotaF K Lc a f.1‖ ^ 2
      ≤ ∑ _f : FreeT K.b (K.fineSide Lc), ‖iotaF K Lc a‖ ^ 2 :=
        Finset.sum_le_sum fun f _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (iotaF K Lc a) f.1) 2
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]

/-- The basis direction of a free coordinate. -/
def vdir (p : FreeLinkT K.b (K.fineSide Lc) N) : Fld K Lc := atLink p.1.1 (lieBasis N p.1.2)

theorem bilin_iota (D : Fld K Lc →L[ℝ] Fld K Lc →L[ℝ] ℝ) (w : FE K Lc) :
    D (iotaF K Lc w) (iotaF K Lc w) =
      ∑ p, ∑ p', w (eqvF K Lc p) * D (vdir p) (vdir p') * w (eqvF K Lc p') := by
  have hR : (∑ p, ∑ p', w (eqvF K Lc p) * D (vdir p) (vdir p') * w (eqvF K Lc p')) =
      ∑ q : FreeT K.b (K.fineSide Lc) × LieIdx N, ∑ q' : FreeT K.b (K.fineSide Lc) × LieIdx N,
        w q * D (atLink q.1.1 (lieBasis N q.2)) (atLink q'.1.1 (lieBasis N q'.2)) * w q' :=
    Fintype.sum_equiv (eqvF K Lc) _ _ fun p => Fintype.sum_equiv (eqvF K Lc) _ _ fun p' => rfl
  rw [hR, iotaF_eq_sum]
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun q' _ => ?_
  ring

theorem quad_lb (D : Fld K Lc →L[ℝ] Fld K Lc →L[ℝ] ℝ)
    (M : Matrix (FreeLinkT K.b (K.fineSide Lc) N) (FreeLinkT K.b (K.fineSide Lc) N) ℝ) {c₀ : ℝ}
    (hM : ∀ p p', M p p' = D (vdir p) (vdir p')) (hH : HessGeT M c₀) (w : FE K Lc) :
    c₀ * ‖w‖ ^ 2 ≤ D (iotaF K Lc w) (iotaF K Lc w) := by
  rw [bilin_iota, norm_sq_FE]
  have := hH (fun p => w (eqvF K Lc p))
  simp only [hM] at this
  exact this

end YMFlow.M2.Proofs.FixedField.S1
