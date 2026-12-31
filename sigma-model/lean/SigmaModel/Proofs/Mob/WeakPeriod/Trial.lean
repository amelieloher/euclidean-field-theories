module

public import SigmaModel.Proofs.Mob.WeakPeriod.Pullback
public import SigmaModel.Proofs.Mob.WeakPeriod.CellRead
public import SigmaModel.Proofs.Mob.WeakPeriod.Gram
public import SigmaModel.Proofs.FormCalc.Subdivision.Integral
public import SigmaModel.Proofs.Mass.Nondegenerate.Rotation
public import SigmaModel.Proofs.Bg.Forms.Codifferential.Frame

/-!
# The cell trial of MobCostWeakPeriod
L5390–L5398. Local pullbacks are summed on a tiling; their components have
disjoint cell labels.
-/

public section

open scoped InnerProductSpace

namespace SigmaModel.MobWeakPeriod

open FormCalc
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {I κ ι : Type} [Fintype I] [Fintype κ] [Fintype ι] {n : ℕ}

def cellTrial (e : I × κ ≃ ι) (c : ℝ) (A : Amb n →L[ℝ] Amb n)
    (y : (κ → Amb n) → Amb n) (hy : ContDiff ℝ (↑(⊤ : ℕ∞)) y) :
    Smooth ℝ ι n 1 :=
  sumForm c fun i => pullbackRotation A (y ∘ cellRead e i) (hy.comp (cellRead e i).contDiff)

def cellD (e : I × κ ≃ ι) (y : (κ → Amb n) → Amb n)
    (q : Config ι n) (i : I) (a : κ × Fin n) : Amb n :=
  fderiv ℝ y (ambient (cellConfig e i q)) (frame (cellConfig e i q) a)

@[expose] def cellY (e : I × κ ≃ ι) (y : (κ → Amb n) → Amb n)
    (q : Config ι n) (i : I) : Amb n := y (ambient (cellConfig e i q))

omit [Fintype I] in
open Classical in
private theorem val_single (e : I × κ ≃ ι) (A : Amb n →L[ℝ] Amb n)
    (y : (κ → Amb n) → Amb n) (hy : ContDiff ℝ (↑(⊤ : ℕ∞)) y)
    (q : Config ι n) (i j : I) (a : κ × Fin n) :
    (pullbackRotation A (y ∘ cellRead e i) (hy.comp (cellRead e i).contDiff)).val q
      (fun _ => (e (j, a.1), a.2)) =
      if i = j then ⟪A (cellY e y q i), cellD e y q i a⟫_ℝ else 0 := by
  classical
  unfold Smooth.val Smooth.coeff
  rw [pullbackRotation_apply]
  change ⟪A ((y ∘ cellRead e i) (ambient q)),
    fderiv ℝ (y ∘ cellRead e i) (ambient q) (frame q (e (j, a.1), a.2))⟫_ℝ = _
  rw [cellDerivative e i y (hy.differentiable (by simp))]
  change ⟪A (y (cellRead e i (ambient q))), _⟫_ℝ = _
  rw [cellRead_ambient]
  by_cases h : i = j
  · subst j
    rw [cellRead_frame_same, ite_eq_left rfl]
    rfl
  · rw [cellRead_frame_other e h, map_zero, inner_zero_right, ite_eq_right h]

theorem cellTrial_val (e : I × κ ≃ ι) (c : ℝ) (A : Amb n →L[ℝ] Amb n)
    (y : (κ → Amb n) → Amb n) (hy : ContDiff ℝ (↑(⊤ : ℕ∞)) y)
    (q : Config ι n) (j : I) (a : κ × Fin n) :
    (cellTrial e c A y hy).val q (fun _ => (e (j, a.1), a.2)) =
      c * ⟪A (cellY e y q j), cellD e y q j a⟫_ℝ := by
  classical
  unfold cellTrial
  rw [sumForm_val]
  congr 1
  calc
    _ = ∑ i : I, if i = j then ⟪A (cellY e y q i), cellD e y q i a⟫_ℝ else 0 :=
      Finset.sum_congr rfl fun i _ => val_single e A y hy q i j a
    _ = _ := by simp

omit [Fintype I] in
open Classical in
private theorem ext_single (e : I × κ ≃ ι) (A : Amb n →L[ℝ] Amb n)
    (hA : ∀ u v, ⟪A u, v⟫_ℝ = -⟪u, A v⟫_ℝ)
    (y : (κ → Amb n) → Amb n) (hy : ContDiff ℝ (↑(⊤ : ℕ∞)) y)
    (q : Config ι n) (i j k : I) (a b : κ × Fin n)
    (J : Idx ι n 2) (hJ₀ : J 0 = (e (j, a.1), a.2))
    (hJ₁ : J 1 = (e (k, b.1), b.2)) :
    (pullbackRotation A (y ∘ cellRead e i) (hy.comp (cellRead e i).contDiff)).ext
      (fun _ => 1) q J =
      if i = j ∧ i = k then 2 * ⟪A (cellD e y q i a), cellD e y q i b⟫_ℝ else 0 := by
  classical
  rw [pullbackRotation_ext A hA, hJ₀, hJ₁]
  simp_rw [cellDerivative e i y (hy.differentiable (by simp))]
  by_cases hj : i = j
  · subst j
    rw [cellRead_frame_same]
    by_cases hk : i = k
    · subst k
      rw [cellRead_frame_same]
      simp [cellD]
    · rw [cellRead_frame_other e hk, map_zero, inner_zero_right, mul_zero]
      simp [hk]
  · rw [cellRead_frame_other e hj, map_zero, map_zero, inner_zero_left, mul_zero]
    simp [hj]

open Classical in
theorem cellTrial_ext (e : I × κ ≃ ι) (c : ℝ) (A : Amb n →L[ℝ] Amb n)
    (hA : ∀ u v, ⟪A u, v⟫_ℝ = -⟪u, A v⟫_ℝ)
    (y : (κ → Amb n) → Amb n) (hy : ContDiff ℝ (↑(⊤ : ℕ∞)) y)
    (q : Config ι n) (j k : I) (a b : κ × Fin n)
    (J : Idx ι n 2) (hJ₀ : J 0 = (e (j, a.1), a.2))
    (hJ₁ : J 1 = (e (k, b.1), b.2)) (w : ℝ) :
    (cellTrial e c A y hy).ext (fun _ => w) q J =
      if j = k then (c * w) * (2 * ⟪A (cellD e y q j a), cellD e y q j b⟫_ℝ)
      else 0 := by
  classical
  have hw : (cellTrial e c A y hy).ext (fun _ => w) q J =
      w * (cellTrial e c A y hy).ext (fun _ => 1) q J := by
    simp only [Smooth.ext, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    change (-1 : ℝ) ^ k.val * w * _ = w * ((-1 : ℝ) ^ k.val * 1 * _)
    ring
  rw [hw]
  unfold cellTrial
  rw [sumForm_ext]
  simp_rw [ext_single e A hA y hy q _ j k a b J hJ₀ hJ₁]
  by_cases hj : j = k
  · subst k
    simp
    ring
  · have hh (i : I) : ¬(i = j ∧ i = k) := fun h => hj (h.1.symm.trans h.2)
    simp [hh, hj]

omit [Fintype I] [Fintype ι] in
theorem localPairing (A : Amb n →L[ℝ] Amb n) (hA : Bg.SpinSkew A)
    (y : (κ → Amb n) → Amb n) (hy : Differentiable ℝ y)
    (he : ∀ (g : Amb n ≃ₗᵢ[ℝ] Amb n) q,
      y (ambient (rotConfig g q)) = g (y (ambient q))) (q : Config κ n) :
    (∑ a : κ × Fin n, A (q a.1 : Amb n) a.2 *
      ⟪A (y (ambient q)), fderiv ℝ y (ambient q) (frame q a)⟫_ℝ) =
      ‖A (y (ambient q))‖ ^ 2 := by
  classical
  let v : κ → Amb n := fun x => A (q x : Amb n)
  have ht (x : κ) : tang (q x : Amb n) (v x) = v x := by
    have hh := hA (q x : Amb n) (q x : Amb n)
    change ⟪v x, (q x : Amb n)⟫_ℝ = -⟪(q x : Amb n), v x⟫_ℝ at hh
    have hz : ⟪(q x : Amb n), v x⟫_ℝ = 0 := by
      linarith [real_inner_comm (v x) (q x : Amb n)]
    simp [tang, hz]
  have hf : (∑ a : κ × Fin n, v a.1 a.2 • frame q a) = v := by
    rw [Fintype.sum_prod_type]
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, frame, ambFrame, Pi.single_apply, ambient]
    simp_rw [smul_ite, smul_zero]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    let P : Amb n →L[ℝ] Amb n :=
      ContinuousLinearMap.id ℝ _ - (innerSL ℝ (q x : Amb n)).smulRight (q x : Amb n)
    have hp (i : Fin n) : tang (q x : Amb n) (basisVec i) = P (basisVec i) := rfl
    simp_rw [hp, ← map_smul, ← map_sum, Bg.FormClasses.sum_smul_basisVec]
    exact ht x
  change (∑ a : κ × Fin n, v a.1 a.2 * _) = _
  simp_rw [← real_inner_smul_right, ← map_smul, ← inner_sum, ← map_sum]
  rw [hf]
  change ⟪A (y (ambient q)), fderiv ℝ y (ambient q) (fun x => A (ambient q x))⟫_ℝ = _
  rw [MassNondegenerate.equivariant_derivative y hy he A hA q,
    real_inner_self_eq_norm_sq]

omit [Fintype I] [Fintype κ] in
theorem arrInnerOne (f g : Idx ι n 1 → ℝ) :
    inner ℝ (arr f) (arr g) = ∑ a : ι × Fin n, f (fun _ => a) * g (fun _ => a) := by
  simp only [arr, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Nat.factorial_one, Nat.cast_one, Real.sqrt_one, inv_one]
  apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) (ι × Fin n))
  intro a
  have h : (fun _ => a 0) = a := funext fun i => congrArg a (Subsingleton.elim _ _)
  rw [show (Equiv.funUnique (Fin 1) (ι × Fin n)) a = a 0 from rfl, h]
  change (1 : ℝ) * g a * (1 * f a) = f a * g a
  ring

omit [Fintype I] [Fintype κ] in
theorem arrNormOne (f : Idx ι n 1 → ℝ) :
    ‖arr f‖ ^ 2 = ∑ a : ι × Fin n, f (fun _ => a) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, arrInnerOne]
  simp [pow_two]

omit [Fintype I] [Fintype κ] in
theorem arrNormTwo (f : Idx ι n 2 → ℝ) :
    ‖arr f‖ ^ 2 = (∑ a : ι × Fin n, ∑ b : ι × Fin n, f (![a, b]) ^ 2) / 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  have h (a : Idx ι n 2) :
      ‖(arr f).ofLp a‖ ^ 2 = (f a ^ 2) / 2 := by
    change ‖(√(2 : ℝ))⁻¹ * f a‖ ^ 2 = _
    rw [Real.norm_eq_abs, sq_abs, mul_pow, inv_pow, Real.sq_sqrt (by norm_num)]
    ring
  simp_rw [h]
  rw [← Finset.sum_div]
  congr 1
  calc
    _ = ∑ ab : (ι × Fin n) × (ι × Fin n), f ![ab.1, ab.2] ^ 2 := by
      apply Fintype.sum_equiv (finTwoArrowEquiv (ι × Fin n))
      intro J
      congr 1
      congr 1
      funext i
      fin_cases i <;> rfl
    _ = _ := Fintype.sum_prod_type _

private def labelEquiv (e : I × κ ≃ ι) : I × (κ × Fin n) ≃ ι × Fin n :=
  (Equiv.prodAssoc I κ (Fin n)).symm.trans (Equiv.prodCongr e (Equiv.refl _))

theorem sumLabels (e : I × κ ≃ ι) (f : ι × Fin n → ℝ) :
    ∑ a, f a = ∑ i : I, ∑ a : κ × Fin n, f (e (i, a.1), a.2) := by
  calc
    _ = ∑ a : I × (κ × Fin n), f (e (a.1, a.2.1), a.2.2) := by
      symm
      apply Fintype.sum_equiv (labelEquiv e)
      intro a
      rfl
    _ = _ := Fintype.sum_prod_type _

theorem cellTrial_pairing (e : I × κ ≃ ι) (c : ℝ) (p : Fin n × Fin n)
    (hp : p ∈ planes n) (y : (κ → Amb n) → Amb n)
    (hy : ContDiff ℝ (↑(⊤ : ℕ∞)) y)
    (he : ∀ (g : Amb n ≃ₗᵢ[ℝ] Amb n) q, y (ambient (rotConfig g q)) = g (y (ambient q)))
    (q : Config ι n) :
    let A := MassNondegenerate.generator p
    inner ℝ (arr (rotArr (fun _ => 1) (fun _ => planeGen p.1 p.2) q))
      (arr ((cellTrial e c A y hy).val q)) =
      c * ∑ i : I, ‖A (cellY e y q i)‖ ^ 2 := by
  dsimp only
  rw [arrInnerOne, sumLabels e]
  simp_rw [cellTrial_val]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold cellY cellD
  rw [← localPairing _ (MassNondegenerate.generator_skew hp) y
    (hy.differentiable (by simp)) he (cellConfig e i q), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  have ha : rotArr (𝕜 := ℝ) (fun _ => 1) (fun _ => planeGen p.1 p.2) q
      (fun _ => (e (i, a.1), a.2)) =
      MassNondegenerate.generator p (cellConfig e i q a.1 : Amb n) a.2 := by
    let b : Bg.RotPlane n := ⟨p, by simpa [planes] using hp⟩
    have hb : MassNondegenerate.generator p = -Bg.planeGenerator b :=
      MassNondegenerate.generator_eq b
    rw [hb]
    simp only [neg_apply, ← FormCalc.Cost.planeGen_eq_neg b, rotArr, oneArr, cellConfig]
    change (1 : ℝ) * _ = _
    rw [one_mul]
    rfl
  rw [ha]
  ring

theorem cellTrial_norm (e : I × κ ≃ ι) (c : ℝ) (A : Amb n →L[ℝ] Amb n)
    (y : (κ → Amb n) → Amb n) (hy : ContDiff ℝ (↑(⊤ : ℕ∞)) y)
    (q : Config ι n) :
    ‖arr ((cellTrial e c A y hy).val q)‖ ^ 2 =
      c ^ 2 * ∑ i : I, ∑ a : κ × Fin n, ⟪A (cellY e y q i), cellD e y q i a⟫_ℝ ^ 2 := by
  rw [arrNormOne, sumLabels e]
  simp_rw [cellTrial_val, mul_pow, ← Finset.mul_sum]

theorem cellTrial_ext_norm (e : I × κ ≃ ι) (c : ℝ) (A : Amb n →L[ℝ] Amb n)
    (hA : ∀ u v, ⟪A u, v⟫_ℝ = -⟪u, A v⟫_ℝ)
    (y : (κ → Amb n) → Amb n) (hy : ContDiff ℝ (↑(⊤ : ℕ∞)) y)
    (q : Config ι n) (w : ℝ) :
    ‖arr ((cellTrial e c A y hy).ext (fun _ => w) q)‖ ^ 2 =
      2 * (c * w) ^ 2 * ∑ i : I, ∑ a : κ × Fin n, ∑ b : κ × Fin n,
        ⟪A (cellD e y q i a), cellD e y q i b⟫_ℝ ^ 2 := by
  classical
  rw [arrNormTwo, sumLabels e]
  have hh (i : I) (a : κ × Fin n) :
      (∑ v : ι × Fin n, (cellTrial e c A y hy).ext (fun _ => w) q
        ![(e (i, a.1), a.2), v] ^ 2) =
      4 * (c * w) ^ 2 * ∑ b : κ × Fin n, ⟪A (cellD e y q i a), cellD e y q i b⟫_ℝ ^ 2 := by
    rw [sumLabels e, Finset.mul_sum, Finset.sum_eq_single i]
    · apply Finset.sum_congr rfl
      intro b _
      rw [cellTrial_ext e c A hA y hy q i i a b _ rfl rfl w]
      simp
      ring
    · intro j _ hj
      apply Finset.sum_eq_zero
      intro b _
      rw [cellTrial_ext e c A hA y hy q i j a b _ rfl rfl w]
      simp [Ne.symm hj]
    · simp
  simp_rw [hh, ← Finset.mul_sum]
  ring

private theorem genNorm_le {n : ℕ} {p : Fin n × Fin n}
    (hp : p ∈ planes n) (u : Amb n) :
    ‖MassNondegenerate.generator p u‖ ≤ 2 * ‖u‖ :=
  ((MassNondegenerate.generator p).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right (MassNondegenerate.generator_bound hp) (norm_nonneg _))

private theorem genSquare_le {n : ℕ} {p : Fin n × Fin n}
    (hp : p ∈ planes n) (u v : Amb n) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ‖MassNondegenerate.generator p v‖ ^ 2 - 8 * ‖u - v‖ ≤
      ‖MassNondegenerate.generator p u‖ ^ 2 := by
  let A := MassNondegenerate.generator p
  have h₁ : ‖A u‖ ≤ 2 := (genNorm_le hp u).trans (by linarith)
  have h₂ : ‖A v‖ ≤ 2 := (genNorm_le hp v).trans (by linarith)
  have hd : ‖A v‖ - ‖A u‖ ≤ 2 * ‖u - v‖ := by
    have h := norm_sub_norm_le (A v) (A u)
    rw [← map_sub] at h
    exact h.trans ((genNorm_le hp (v - u)).trans_eq (by rw [norm_sub_rev]))
  have h := mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ ‖A v‖ + ‖A u‖)
  have h' := mul_le_mul_of_nonneg_left (add_le_add h₂ h₁)
    (by positivity : 0 ≤ 2 * ‖u - v‖)
  change ‖A v‖ ^ 2 - 8 * ‖u - v‖ ≤ ‖A u‖ ^ 2
  nlinarith only [h, h']

omit [Fintype I] [Fintype ι] in
private theorem cellGram_norm {t : ℝ} (e : I × κ ≃ ι)
    (y : (κ → Amb n) → Amb n) (q : Config ι n) (i : I) (v : Amb n)
    (hv : ‖v‖ = 1) :
    ‖mobGram t y (cellConfig e i q)‖ ≤
      1 + ‖mobGram t y (cellConfig e i q) - mobProjection v‖ := by
  calc
    _ = ‖mobGram t y (cellConfig e i q) - mobProjection v + mobProjection v‖ := by
      rw [sub_add_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (by
      have := projection_norm_le v (Or.inr hv)
      linarith)

private theorem doubleSum_bound {α : Type} [Fintype α] (c M : ℝ)
    (hc : 0 ≤ c) (u : α → ℝ) (hu : ∀ a, 0 ≤ u a) (f : α → α → ℝ)
    (hf : ∀ a b, f a b ≤ 4 * u a * u b) (hM : c * ∑ a, u a ≤ M) :
    c ^ 2 * (∑ a, ∑ b, f a b) ≤ 4 * M ^ 2 := by
  calc
    _ ≤ c ^ 2 * (∑ a, ∑ b, 4 * u a * u b) := by
      gcongr with a b
      exact hf a b
    _ = 4 * (c * ∑ a, u a) ^ 2 := by
      have he : (∑ a, ∑ b, 4 * u a * u b) =
          4 * (∑ a, u a) * (∑ b, u b) := by
        simp_rw [← Finset.mul_sum]
        rw [← Finset.sum_mul, ← Finset.mul_sum]
      rw [he]
      ring
    _ ≤ _ := by
      gcongr
      exact mul_nonneg hc (Finset.sum_nonneg fun a _ => hu a)

omit [Fintype I] [Fintype ι] in
private theorem cellTrial_derivative_bound (e : I × κ ≃ ι) {t : ℝ} (ht : 0 ≤ t)
    (p : Fin n × Fin n) (hp : p ∈ planes n) (y : (κ → Amb n) → Amb n)
    (q : Config ι n) (i : I) (v : Amb n) (hv : ‖v‖ = 1) :
    let A := MassNondegenerate.generator p
    let c : ℝ := t * Fintype.card κ
    let G := ‖mobGram t y (cellConfig e i q) - mobProjection v‖
    c ^ 2 * (∑ a : κ × Fin n, ∑ b : κ × Fin n,
      ⟪A (cellD e y q i a), cellD e y q i b⟫_ℝ ^ 2) ≤
      4 * (n : ℝ) ^ 2 * (1 + G) ^ 2 := by
  dsimp only
  let A := MassNondegenerate.generator p
  let c : ℝ := t * Fintype.card κ
  let G := ‖mobGram t y (cellConfig e i q) - mobProjection v‖
  have htr : c * ∑ a : κ × Fin n, ‖cellD e y q i a‖ ^ 2 ≤ (n : ℝ) * (1 + G) :=
    (gramTrace_le y (cellConfig e i q) ht).trans
      (mul_le_mul_of_nonneg_left (cellGram_norm e y q i v hv) (Nat.cast_nonneg _))
  have hh (a b : κ × Fin n) :
      ⟪A (cellD e y q i a), cellD e y q i b⟫_ℝ ^ 2 ≤
        4 * ‖cellD e y q i a‖ ^ 2 * ‖cellD e y q i b‖ ^ 2 := by
    have he := (abs_real_inner_le_norm (A (cellD e y q i a)) (cellD e y q i b)).trans
      (mul_le_mul_of_nonneg_right (genNorm_le hp _) (norm_nonneg _))
    have h := pow_le_pow_left₀ (abs_nonneg _) he 2
    rw [sq_abs] at h
    convert h using 1
    ring
  have h := doubleSum_bound c ((n : ℝ) * (1 + G)) (by positivity)
    (fun a => ‖cellD e y q i a‖ ^ 2) (fun a => sq_nonneg _)
    (fun a b => ⟪A (cellD e y q i a), cellD e y q i b⟫_ℝ ^ 2) hh htr
  rw [show 4 * ((n : ℝ) * (1 + G)) ^ 2 = 4 * (n : ℝ) ^ 2 * (1 + G) ^ 2 by ring] at h
  exact h

private theorem firstBound {c D G a b S : ℝ} (hc : 0 ≤ c)
    (hG : 0 ≤ G) (ha : a ≤ 4)
    (h₁ : b - 8 * D ≤ a) (h₂ : c * S ≤ (1 + G) * a) :
    c * (b - 8 * D - 4 * G) ≤ 2 * c * a - c ^ 2 * S := by
  have h₃ := mul_le_mul_of_nonneg_left ha hG
  have h₄ := mul_le_mul_of_nonneg_left h₂ hc
  have h₅ := mul_le_mul_of_nonneg_left h₁ hc
  have h₆ := mul_le_mul_of_nonneg_left h₃ hc
  nlinarith only [h₄, h₅, h₆]

omit [Fintype I] [Fintype ι] in
private theorem cellTrial_first_bound (e : I × κ ≃ ι) {t : ℝ} (ht : 0 ≤ t)
    (p : Fin n × Fin n) (hp : p ∈ planes n) (y : (κ → Amb n) → Amb n)
    (q : Config ι n) (i : I) (v : Amb n) (hv : ‖v‖ = 1)
    (hyb : ‖cellY e y q i‖ ≤ 1) :
    let A := MassNondegenerate.generator p
    let c : ℝ := t * Fintype.card κ
    let G := ‖mobGram t y (cellConfig e i q) - mobProjection v‖
    c * (‖A v‖ ^ 2 - 8 * ‖cellY e y q i - v‖ - 4 * G) ≤
      2 * c * ‖A (cellY e y q i)‖ ^ 2 -
        c ^ 2 * ∑ a : κ × Fin n, ⟪A (cellY e y q i), cellD e y q i a⟫_ℝ ^ 2 := by
  dsimp only
  let A := MassNondegenerate.generator p
  have h₁ := genSquare_le hp (cellY e y q i) v hyb hv.le
  have hA : ‖A (cellY e y q i)‖ ≤ 2 := (genNorm_le hp _).trans (by linarith)
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) hA 2
  have h₃ := (gramQuad_le y (cellConfig e i q) (A (cellY e y q i)) ht).trans
    (mul_le_mul_of_nonneg_right (cellGram_norm e y q i v hv) (sq_nonneg _))
  exact firstBound (by positivity) (norm_nonneg _) (h₂.trans_eq (by norm_num)) h₁ h₃

/-- The pointwise energy bound for the tiled trial. -/
theorem cellTrial_energy (e : I × κ ≃ ι) {t : ℝ} (ht : 0 ≤ t)
    (p : Fin n × Fin n) (hp : p ∈ planes n)
    (y : (κ → Amb n) → Amb n) (hy : ContDiff ℝ (↑(⊤ : ℕ∞)) y)
    (he : ∀ (g : Amb n ≃ₗᵢ[ℝ] Amb n) q, y (ambient (rotConfig g q)) = g (y (ambient q)))
    (hyb : ∀ q, ‖y (ambient q)‖ ≤ 1)
    (q : Config ι n) (v : I → Amb n) (hv : ∀ i, ‖v i‖ = 1) (w : ℝ) :
    let A := MassNondegenerate.generator p
    let c : ℝ := t * Fintype.card κ
    let G := fun i => ‖mobGram t y (cellConfig e i q) - mobProjection (v i)‖
    let d := fun i => ‖cellY e y q i - v i‖
    (c * ∑ i : I, (‖A (v i)‖ ^ 2 - 8 * d i - 4 * G i)) -
      8 * w ^ 2 * (n : ℝ) ^ 2 * ∑ i : I, (1 + G i) ^ 2 ≤
      FormCalc.Subdivision.testDensity (fun _ => w)
        (rotArr (fun _ => 1) (fun _ => planeGen p.1 p.2))
        (cellTrial e c A y hy) q := by
  dsimp only
  let A := MassNondegenerate.generator p
  let c : ℝ := t * Fintype.card κ
  let G := fun i => ‖mobGram t y (cellConfig e i q) - mobProjection (v i)‖
  let d := fun i => ‖cellY e y q i - v i‖
  have hfirst (i : I) := cellTrial_first_bound e ht p hp y q i (v i) (hv i)
    (hyb (cellConfig e i q))
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hfirst i
  simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  have hder (i : I) := cellTrial_derivative_bound e ht p hp y q i (v i) (hv i)
  have hsum' := Finset.sum_le_sum (s := Finset.univ) fun i _ => hder i
  simp_rw [← Finset.mul_sum] at hsum'
  unfold FormCalc.Subdivision.testDensity
  rw [cellTrial_pairing e c p hp y hy he, cellTrial_norm, cellTrial_ext_norm e c A
    (MassNondegenerate.generator_skew hp)]
  change _ ≤ 2 * (c * _) - _ - _
  change c * (∑ i : I, (‖A (v i)‖ ^ 2 - 8 * d i - 4 * G i)) ≤
      2 * c * (∑ i : I, ‖A (cellY e y q i)‖ ^ 2) -
      c ^ 2 * (∑ i : I, ∑ a : κ × Fin n, ⟪A (cellY e y q i), cellD e y q i a⟫_ℝ ^ 2)
      at hsum
  change c ^ 2 * (∑ i : I, ∑ a : κ × Fin n, ∑ b : κ × Fin n,
      ⟪A (cellD e y q i a), cellD e y q i b⟫_ℝ ^ 2) ≤
      4 * (n : ℝ) ^ 2 * ∑ i : I, (1 + G i) ^ 2 at hsum'
  change c * (∑ i : I, (‖A (v i)‖ ^ 2 - 8 * d i - 4 * G i)) -
      8 * w ^ 2 * (n : ℝ) ^ 2 * (∑ i : I, (1 + G i) ^ 2) ≤
      2 * (c * ∑ i : I, ‖A (cellY e y q i)‖ ^ 2) -
      c ^ 2 * (∑ i : I, ∑ a : κ × Fin n, ⟪A (cellY e y q i), cellD e y q i a⟫_ℝ ^ 2) -
      2 * (c * w) ^ 2 * (∑ i : I, ∑ a : κ × Fin n, ∑ b : κ × Fin n,
        ⟪A (cellD e y q i a), cellD e y q i b⟫_ℝ ^ 2)
  have hpen' := mul_le_mul_of_nonneg_left hsum' (by positivity : 0 ≤ 2 * w ^ 2)
  nlinarith only [hsum, hpen']

private theorem sum_plane_velocities (v : Amb n) (hv : ‖v‖ = 1) :
    ∑ p ∈ planes n, ‖MassNondegenerate.generator p v‖ ^ 2 = (n : ℝ) - 1 := by
  have h (p : Fin n × Fin n) (hp : p ∈ planes n) :
      ‖MassNondegenerate.generator p v‖ =
        ‖Matrix.toEuclideanLin (planeGen p.1 p.2) v‖ := by
    let a : Bg.RotPlane n := ⟨p, by simpa [planes] using hp⟩
    rw [MassNondegenerate.generator_eq a, neg_apply, ← FormCalc.Cost.planeGen_eq_neg]
  calc
    _ = ∑ p ∈ planes n, ‖Matrix.toEuclideanLin (planeGen p.1 p.2) v‖ ^ 2 :=
      Finset.sum_congr rfl fun p hp => congrArg (· ^ 2) (h p hp)
    _ = _ := FormCalc.Cost.sum_planeGen_norm_sq
      (⟨v, by simpa [Metric.mem_sphere, dist_zero_right] using hv⟩ : Sph n)

/-- Summed pointwise lower estimate, with no rotational expectation needed. -/
theorem cellTrial_total_energy (e : I × κ ≃ ι) {t : ℝ} (ht : 0 ≤ t)
    (y : (κ → Amb n) → Amb n) (hy : ContDiff ℝ (↑(⊤ : ℕ∞)) y)
    (he : ∀ (g : Amb n ≃ₗᵢ[ℝ] Amb n) q, y (ambient (rotConfig g q)) = g (y (ambient q)))
    (hyb : ∀ q, ‖y (ambient q)‖ ≤ 1)
    (q : Config ι n) (v : I → Amb n) (hv : ∀ i, ‖v i‖ = 1) (w : ℝ) :
    let c : ℝ := t * Fintype.card κ
    let G := fun i => ‖mobGram t y (cellConfig e i q) - mobProjection (v i)‖
    let d := fun i => ‖cellY e y q i - v i‖
    c * ((Fintype.card I : ℝ) * ((n : ℝ) - 1) -
      (planes n).card * (8 * ∑ i : I, d i) - (planes n).card * (4 * ∑ i : I, G i)) -
      8 * w ^ 2 * (n : ℝ) ^ 2 * (planes n).card * ∑ i : I, (1 + G i) ^ 2 ≤
      ∑ p ∈ planes n, FormCalc.Subdivision.testDensity (fun _ => w)
        (rotArr (fun _ => 1) (fun _ => planeGen p.1 p.2))
        (cellTrial e c (MassNondegenerate.generator p) y hy) q := by
  dsimp only
  let c : ℝ := t * Fintype.card κ
  let G := fun i => ‖mobGram t y (cellConfig e i q) - mobProjection (v i)‖
  let d := fun i => ‖cellY e y q i - v i‖
  have h := Finset.sum_le_sum (s := planes n) fun p hp =>
    cellTrial_energy e ht p hp y hy he hyb q v hv w
  have hs : (∑ p ∈ planes n, ∑ i : I, ‖MassNondegenerate.generator p (v i)‖ ^ 2) =
      (Fintype.card I : ℝ) * ((n : ℝ) - 1) := by
    rw [Finset.sum_comm]
    simp [sum_plane_velocities _ (hv _), nsmul_eq_mul]
    ring
  change (∑ p ∈ planes n, (c *
    (∑ i : I, (‖MassNondegenerate.generator p (v i)‖ ^ 2 - 8 * d i - 4 * G i)) -
      8 * w ^ 2 * (n : ℝ) ^ 2 * ∑ i : I, (1 + G i) ^ 2)) ≤ _ at h
  simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h
  simp_rw [Finset.sum_sub_distrib] at h
  rw [hs] at h
  simp only [Finset.sum_const, nsmul_eq_mul] at h
  convert h using 1
  · change c * ((Fintype.card I : ℝ) * ((n : ℝ) - 1) -
      (planes n).card * (8 * ∑ i : I, d i) - (planes n).card * (4 * ∑ i : I, G i)) -
      8 * w ^ 2 * (n : ℝ) ^ 2 * (planes n).card * ∑ i : I, (1 + G i) ^ 2 = _
    ring

end

end SigmaModel.MobWeakPeriod
