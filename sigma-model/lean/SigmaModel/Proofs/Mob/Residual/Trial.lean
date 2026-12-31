module

public import SigmaModel.Proofs.Mob.Residual.Gradient
public import SigmaModel.Proofs.Mob.Residual.Geometry
public import SigmaModel.Proofs.Mob.Residual.MatrixBounds
public import SigmaModel.Proofs.Mob.Residual.Gap

/-! # Trial norm and pairing on the embedded square, L5364–L5372. -/

public section

open MeasureTheory
open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace SigmaModel.MobResidualProof

open FormCalc CostTuples

noncomputable section

variable {R n L : ℕ} [NeZero L]

private theorem grad_component {ι : Type} [Fintype ι]
    (y : (ι → Amb n) → Amb n) (hy : ContDiff ℝ (↑(⊤ : ℕ∞)) y)
    (v : Amb n) (q : Config ι n) (I : Idx ι n 1) :
    gradArray (fun u => ⟪v, y u⟫_ℝ) q I =
      ⟪v, fderiv ℝ y (ambient q) (frame q (I 0))⟫_ℝ := by
  have hd := ((innerSL ℝ v).hasFDerivAt.comp (ambient q)
    (hy.differentiable (by simp) _).hasFDerivAt).fderiv
  change fderiv ℝ (fun u => ⟪v, y u⟫_ℝ) (ambient q) = _ at hd
  rw [gradArray, hd]
  rfl

/-- The Gram of a smooth vector-valued read is the quadratic norm of its scalar gradient. -/
theorem gram_gradient {ι : Type} [Fintype ι]
    (y : (ι → Amb n) → Amb n) (hy : ContDiff ℝ (↑(⊤ : ℕ∞)) y)
    (t : ℝ) (ht : 0 ≤ t) (v : Amb n) (q : Config ι n) :
    (t * Fintype.card ι) * ∑ I, gradArray (fun u => ⟪v, y u⟫_ℝ) q I ^ 2 =
      ⟪v, Matrix.toEuclideanLin (mobGram t y q) v⟫_ℝ := by
  rw [mobGram, mobDirectionAdjoint,
    gram_quad (mobJacobian y q) (t * Fintype.card ι) (by positivity)]
  congr 1
  let e := Equiv.funUnique (Fin 1) (ι × Fin n)
  rw [← e.symm.sum_comp (fun I => gradArray (fun u => ⟪v, y u⟫_ℝ) q I ^ 2)]
  apply Finset.sum_congr rfl
  intro b _
  rw [grad_component y hy]
  congr 1
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  simp only [dotProduct, mobJacobian, Matrix.of_apply]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- Identifying the labels of the two arrays preserves the Gram quadratic. -/
theorem box_gram (ρ : ℝ → ℝ) (c : ℝ) (B : ℕ → ℝ) (j : ℕ)
    (a : Site R R) (hs : L ^ j ≤ R)
    (hy : ContDiff ℝ (↑(⊤ : ℕ∞)) (mobDirection (n := n) (L := L) ρ c B j))
    (η : Config (Site R R) n) (q : Config (square a (L ^ j)) n)
    (t : ℝ) (ht : 0 ≤ t) (v : Amb n) :
    (t * (square a (L ^ j)).card) *
      ∑ I, gradArray (fun u => ⟪v, mobBoxDirection ρ c B j a u⟫_ℝ) q I ^ 2 =
      ⟪v, Matrix.toEuclideanLin (mobGram t (mobDirection (L := L) ρ c B j)
        (mobCellSpins a (glue (square a (L ^ j)) q η))) v⟫_ℝ := by
  let e := squareEquiv a hs
  let f : Idx (MobOffset (L ^ j)) n 1 ≃ Idx (square a (L ^ j)) n 1 :=
    Equiv.arrowCongr (Equiv.refl _) (Equiv.prodCongr e (Equiv.refl _))
  have hcard := Fintype.card_congr e
  rw [← Fintype.card_coe, ← hcard, ← gram_gradient _ hy t ht]
  congr 1
  rw [← f.sum_comp]
  apply Finset.sum_congr rfl
  intro I _
  congr 1
  rw [boxDirection_eq ρ c B j a hs]
  rw [grad_component _ (hy.comp (cellRead a hs).contDiff), grad_component _ hy]
  have hd := (hy.differentiable (by simp) (cellRead a hs (ambient q))).hasFDerivAt.comp
    (ambient q) (cellRead a hs).hasFDerivAt
  rw [hd.fderiv, ContinuousLinearMap.comp_apply, cellRead_ambient a hs η q]
  change ⟪v, fderiv ℝ (mobDirection (L := L) ρ c B j)
      (ambient (mobCellSpins a (glue _ q η)))
      (cellRead a hs (frame q (e (I 0).1, (I 0).2)))⟫_ℝ = _
  rw [cellRead_frame a hs η q]

/-- The variational identity on a square in the form used in L5366. -/
theorem trial_identity [NeZero R]
    (hn : 0 < n) (ρ : ℝ → ℝ) (c β : ℝ) (hβ : 0 < β)
    (B : ℕ → ℝ) (j : ℕ) (hB : 0 < B j) (a : Site R R) (hs : L ^ j ≤ R)
    (hQ : (square a (L ^ j)).Nonempty)
    (hy : ContDiff ℝ (↑(⊤ : ℕ∞)) (mobDirection (n := n) (L := L) ρ c B j))
    (he : ∀ (g : Amb n ≃ₗᵢ[ℝ] Amb n) (q : Config (MobOffset (L ^ j)) n),
      mobDirection (L := L) ρ c B j (ambient (rotConfig g q)) =
        g (mobDirection (L := L) ρ c B j (ambient q)))
    (η : Config (Site R R) n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.transpose = -A) (h : Option ℝ) (hh : ∀ r, h = some r → 0 < r) :
    let Q := square a (L ^ j)
    let ν := condLaw β Q η
    let t := B j / β
    let v := Matrix.toEuclideanLin A (mobRightDir a (L ^ j) η)
    let y := mobBoxDirection (n := n) ρ c B j a
    let Y := mobResidualPair β Q η A h
    let w := h.elim 0 (fun r => β / r ^ 2)
    (‖Y.fst - mobResidualTrial (L := L) ρ c B β j a η A‖ ^ 2 + ‖Y.snd‖ ^ 2) /
        (t * Q.card) =
      rotCost ν w A / t -
        2 * (∫ q, ⟪v, Matrix.toEuclideanLin A (y (ambient q))⟫_ℝ ∂ν) +
        ∫ q, ⟪v, Matrix.toEuclideanLin (mobGram t (mobDirection (L := L) ρ c B j)
          (mobCellSpins a (glue Q q η))) v⟫_ℝ ∂ν := by
  intro Q ν t v y Y w
  let : IsProbabilityMeasure ν := isProbabilityMeasure_condLaw hn β Q η
  let : Nonempty Q := hQ.to_subtype
  let F := fun u => ⟪v, y u⟫_ℝ
  have hy' : ContDiff ℝ (↑(⊤ : ℕ∞)) y := by
    dsimp [y]
    rw [boxDirection_eq ρ c B j a hs]
    exact hy.comp (cellRead a hs).contDiff
  have hF : ContDiff ℝ (↑(⊤ : ℕ∞)) F := ContDiff.inner ℝ contDiff_const hy'
  let V : FormSp ℝ ν 1 := cls ν (gradArray F)
  let k : ℝ := t * Q.card
  have hk : 0 < k := mul_pos (div_pos hB hβ) (by exact_mod_cast hQ.card_pos)
  obtain ⟨hclass, hclosed⟩ := gradient_closed ν F hF
  have htest : WithLp.toLp 2 (k • V, 0) ∈ extGraph ℝ ν (fun _ => 1) 1 := by
    rw [← show k • (V, (0 : FormSp ℝ ν 2)) = (k • V, 0) by simp, WithLp.toLp_smul]
    exact (extGraph ℝ ν (fun _ => 1) 1).smul_mem k hclosed
  have hgap := residual_gap hn hβ Q hQ η A hA h hh (k • V) htest
  change (‖Y.fst - k • V‖ ^ 2 + ‖Y.snd‖ ^ 2) = _ at hgap
  change (‖Y.fst - k • V‖ ^ 2 + ‖Y.snd‖ ^ 2) / k = _
  rw [hgap, rotation_box_class]
  change ((Q.card : ℝ) * rotCost ν w A - 2 * ⟪oneCls ℝ ν (rotField A), k • V⟫_ℝ +
    ‖k • V‖ ^ 2) / k = _
  rw [real_inner_smul_right (oneCls ℝ ν (rotField A)) V k]
  have hpair := rotation_gradient_pairing ν y hy' (boxDirection_equivariant ρ c B j a hs he) A hA v
  change ⟪oneCls ℝ ν (rotField A), V⟫_ℝ = _ at hpair
  rw [hpair, norm_smul, Real.norm_eq_abs, abs_of_pos hk, mul_pow]
  have hnorm : ‖V‖ ^ 2 = ∫ q, ∑ I, gradArray F q I ^ 2 ∂ν := by
    rw [← real_inner_self_eq_norm_sq, one_class_inner hclass hclass]
    simp only [pow_two]
    congr 1
  rw [hnorm]
  have hg : (k * (∫ q, ∑ I, gradArray F q I ^ 2 ∂ν)) =
      ∫ q, ⟪v, Matrix.toEuclideanLin (mobGram t (mobDirection (L := L) ρ c B j)
        (mobCellSpins a (glue Q q η))) v⟫_ℝ ∂ν := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun q => box_gram ρ c B j a hs hy η q t
      (div_nonneg hB.le hβ.le) v)
  rw [← hg]
  have ht : 0 < t := div_pos hB hβ
  have hcard : 0 < (Q.card : ℝ) := by exact_mod_cast hQ.card_pos
  dsimp [k]
  field_simp

end

end SigmaModel.MobResidualProof
