module

public import SigmaModel.Defs.Spin.Harmonic
public import SigmaModel.Proofs.Spin.Grouped.Derivative
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-!
# Products of tensor tests
L5192–L5194. Products can be formed in any tensor order, retaining the orthogonal
equivariance and the product of the two supremum bounds.
-/

public section

namespace SigmaModel.MobRadialReduction

noncomputable section

/-- Reindex and concatenate tensor slots according to a chosen splitting. -/
def tensorJoin {n a b c : ℕ} (e : Fin c ≃ Fin a ⊕ Fin b)
    (v : Tensor n a) (w : Tensor n b) : Tensor n c :=
  WithLp.toLp 2 fun I => v (fun i => I (e.symm (.inl i))) *
    w (fun j => I (e.symm (.inr j)))

theorem tensorJoin_apply {n a b c : ℕ} (e : Fin c ≃ Fin a ⊕ Fin b)
    (v : Tensor n a) (w : Tensor n b) (I : Fin c → Fin n) :
    tensorJoin e v w I = v (fun i => I (e.symm (.inl i))) *
      w (fun j => I (e.symm (.inr j))) := by
  rfl

private def slots {n a b c : ℕ} (e : Fin c ≃ Fin a ⊕ Fin b) :
    (Fin c → Fin n) ≃ (Fin a → Fin n) × (Fin b → Fin n) where
  toFun I := (fun i => I (e.symm (.inl i)), fun j => I (e.symm (.inr j)))
  invFun P := fun i => Sum.elim P.1 P.2 (e i)
  left_inv I := by
    funext i
    cases h : e i with
    | inl j =>
      simp only [h, Sum.elim_inl]
      rw [← h, Equiv.symm_apply_apply]
    | inr j =>
      simp only [h, Sum.elim_inr]
      rw [← h, Equiv.symm_apply_apply]
  right_inv P := by
    ext i <;> simp

theorem tensorJoin_norm {n a b c : ℕ} (e : Fin c ≃ Fin a ⊕ Fin b)
    (v : Tensor n a) (w : Tensor n b) :
    ‖tensorJoin e v w‖ = ‖v‖ * ‖w‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow]
  simp only [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ =>
    sq_nonneg _)]
  calc
    _ = ∑ P : (Fin a → Fin n) × (Fin b → Fin n), ‖v P.1‖^2 * ‖w P.2‖^2 := by
      refine Fintype.sum_equiv (slots e) _ _ fun i => ?_
      simp [tensorJoin, slots, Real.norm_eq_abs, mul_pow]
    _ = _ := by rw [Fintype.sum_prod_type, Finset.sum_mul_sum]

open scoped RealInnerProductSpace in
/-- The Euclidean inner product factors over concatenated tensors. -/
theorem tensorJoin_inner {n a b c : ℕ} (e : Fin c ≃ Fin a ⊕ Fin b)
    (v v' : Tensor n a) (w w' : Tensor n b) :
    inner ℝ (tensorJoin e v w) (tensorJoin e v' w') =
      inner ℝ v v' * inner ℝ w w' := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real]
  calc
    _ = ∑ P : (Fin a → Fin n) × (Fin b → Fin n), (v' P.1*v P.1)*(w' P.2*w P.2) := by
      refine Fintype.sum_equiv (slots e) _ _ fun i => ?_
      simp only [tensorJoin_apply, slots, Equiv.coe_fn_mk]
      ring
    _ = _ := by rw [Fintype.sum_prod_type, Finset.sum_mul_sum]

/-- Concatenating two powers of the same vector gives its full tensor power. -/
theorem tensorJoin_power {n a b c : ℕ} (e : Fin c ≃ Fin a ⊕ Fin b) (v : Amb n) :
    tensorJoin e (tensorPow a v) (tensorPow b v) = tensorPow c v := by
  ext I
  rw [tensorJoin_apply]
  change (∏ i, v (I (e.symm (.inl i)))) * (∏ j, v (I (e.symm (.inr j)))) =
    ∏ i, v (I i)
  rw [← Fintype.prod_sum_type (fun s : Fin a ⊕ Fin b => v (I (e.symm s)))]
  exact e.symm.prod_comp (fun i => v (I i))

private theorem rotation_apply {n l : ℕ} (g : Amb n ≃ₗᵢ[ℝ] Amb n)
    (v : Tensor n l) (I : Fin l → Fin n) :
    Bg.tensorRot g v I = ∑ J, v J * ∏ i, g (EuclideanSpace.single (J i) 1) (I i) :=
  rfl

/-- Concatenation commutes with the full tensor action of a global rotation. -/
theorem tensorJoin_rotate {n a b c : ℕ} (e : Fin c ≃ Fin a ⊕ Fin b)
    (g : Amb n ≃ₗᵢ[ℝ] Amb n) (v : Tensor n a) (w : Tensor n b) :
    tensorJoin e (Bg.tensorRot g v) (Bg.tensorRot g w) =
      Bg.tensorRot g (tensorJoin e v w) := by
  ext I
  simp only [tensorJoin, rotation_apply]
  rw [Finset.sum_mul_sum]
  symm
  calc
    _ = ∑ P : (Fin a → Fin n) × (Fin b → Fin n),
        (v P.1 * ∏ x, g (EuclideanSpace.single (P.1 x) 1) (I (e.symm (.inl x)))) *
          (w P.2 * ∏ x, g (EuclideanSpace.single (P.2 x) 1) (I (e.symm (.inr x)))) := by
      refine Fintype.sum_equiv (slots e) _ _ fun J => ?_
      rw [← (e.symm.prod_comp (fun i => g (EuclideanSpace.single (J i) 1) (I i)))]
      rw [Fintype.prod_sum_type]
      simp only [slots, Equiv.coe_fn_mk]
      ring
    _ = _ := Fintype.sum_prod_type _

/-- The tensor product as a continuous bilinear map. -/
def tensorJoinCLM {n a b c : ℕ} (e : Fin c ≃ Fin a ⊕ Fin b) :
    Tensor n a →L[ℝ] Tensor n b →L[ℝ] Tensor n c :=
  LinearMap.mkContinuous₂
    { toFun := fun v =>
        { toFun := tensorJoin e v
          map_add' := by
            intro x y
            ext I
            simp [tensorJoin, mul_add]
          map_smul' := by
            intro t x
            ext I
            simp [tensorJoin]
            ring }
      map_add' := by
        intro x y
        ext w I
        simp [tensorJoin, add_mul]
      map_smul' := by
        intro t x
        ext w I
        simp [tensorJoin]
        ring }
    1 (fun v w => by simp [tensorJoin_norm])

@[simp] theorem tensorJoinCLM_apply {n a b c : ℕ} (e : Fin c ≃ Fin a ⊕ Fin b)
    (v : Tensor n a) (w : Tensor n b) : tensorJoinCLM e v w = tensorJoin e v w := by
  unfold tensorJoinCLM
  rw [LinearMap.mkContinuous₂_apply]
  rfl

/-- Smoothness of tensor products on a neighbourhood of the sphere configurations. -/
theorem tensorJoin_cOne {G : Type} [Fintype G] {n a b c : ℕ}
    (e : Fin c ≃ Fin a ⊕ Fin b) {F : (G → Amb n) → Tensor n a}
    {H : (G → Amb n) → Tensor n b} (hF : SpinCOne F) (hH : SpinCOne H) :
    SpinCOne (fun q => tensorJoin e (F q) (H q)) := by
  obtain ⟨S,hS,hFs,hqS⟩ := hF
  obtain ⟨T,hT,hHt,hqT⟩ := hH
  refine ⟨S ∩ T,hS.inter hT,?_,fun q => ⟨hqS q,hqT q⟩⟩
  have h1 : ContDiffOn ℝ 1 ((tensorJoinCLM (n := n) e) ∘ F) (S ∩ T) :=
    (tensorJoinCLM (n := n) e).contDiff.comp_contDiffOn
      (hFs.mono Set.inter_subset_left)
  simpa only [Function.comp_apply, tensorJoinCLM_apply] using
    h1.clm_apply (hHt.mono Set.inter_subset_right)

/-- The tensor product of equivariant tests has full tensor equivariance. -/
theorem tensorJoin_equivariant {G : Type} {n a b c : ℕ} (e : Fin c ≃ Fin a ⊕ Fin b)
    {F : (G → Amb n) → Tensor n a} {H : (G → Amb n) → Tensor n b}
    (hF : SpinTensorEquivariant F) (hH : SpinTensorEquivariant H) :
    SpinTensorEquivariant (fun q => tensorJoin e (F q) (H q)) := by
  intro g q
  dsimp only
  rw [hF g q, hH g q, tensorJoin_rotate]

/-- Site derivative rule for the product, with the corresponding bounds for each factor. -/
theorem tensorJoin_siteDeriv {G : Type} [Fintype G] [DecidableEq G] {n a b c : ℕ}
    (e : Fin c ≃ Fin a ⊕ Fin b) {F : (G → Amb n) → Tensor n a}
    {H : (G → Amb n) → Tensor n b} (hF : SpinCOne F) (hH : SpinCOne H)
    (q : Config G n) (y : G) :
    (spinSiteDeriv (fun q => tensorJoin e (F q) (H q)) q y).toReal ≤
      (spinSiteDeriv F q y).toReal * ‖H (Bg.ambientConfig q)‖ +
      ‖F (Bg.ambientConfig q)‖ * (spinSiteDeriv H q y).toReal := by
  apply SpinGrouped.siteDeriv_le _ q y _ (by positivity)
  intro v hv ht
  let z := Bg.ambientConfig q
  let B := tensorJoinCLM (n := n) e
  have hF' := (SpinGrouped.cOne_diff hF q).hasFDerivAt
  have hH' := (SpinGrouped.cOne_diff hH q).hasFDerivAt
  have hD := (B.hasFDerivAt.comp z hF').clm_apply hH'
  change ‖fderiv ℝ (fun q => ((⇑B ∘ F) q) (H q)) z (Pi.single y v)‖ ≤ _
  rw [hD.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, Function.comp_apply, B, tensorJoinCLM_apply]
  exact (norm_add_le ..).trans (by
    rw [tensorJoin_norm, tensorJoin_norm, add_comm]
    gcongr
    · exact SpinGrouped.site_value_le F q y v hv ht
    · exact SpinGrouped.site_value_le H q y v hv ht)

end

end SigmaModel.MobRadialReduction
