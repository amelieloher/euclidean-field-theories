module

public import SigmaModel.Proofs.Geom.ImplicitDerivatives.Smooth
public import SigmaModel.Proofs.Geom.ImplicitDerivatives.Convolution
public import SigmaModel.Proofs.Geom.ImplicitDerivatives.LinearJets
public import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! Differentiating the force equation at its root, P2:L1053. -/

public section

namespace SigmaModel.ImplicitDerivatives

open Filter
open scoped ENat Matrix Topology

noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

private abbrev coord (v : (X → ℝ) × (Y → ℝ)) (s : X ⊕ Y) : ℝ :=
  Sum.elim v.1 v.2 s

private theorem expand_direction (v : (X → ℝ) × (Y → ℝ)) :
    v = ∑ s : X ⊕ Y, coord v s • implicitDirection s := by
  classical
  ext
  · simp [Fintype.sum_sum_type, implicitDirection, coord, Prod.fst_sum,
      Finset.sum_apply, Pi.single_apply]
  · simp [Fintype.sum_sum_type, implicitDirection, coord, Prod.snd_sum,
      Finset.sum_apply, Pi.single_apply]

private theorem expand_multilinear {k : ℕ}
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin k => (X → ℝ) × (Y → ℝ)) (X → ℝ))
    (v : Fin k → (X → ℝ) × (Y → ℝ)) (x : X) :
    T v x = ∑ s : Fin k → X ⊕ Y,
      T (implicitDirection ∘ s) x * ∏ j, coord (v j) (s j) := by
  classical
  conv_lhs =>
    rw [show v = fun j => ∑ s : X ⊕ Y, coord (v j) s • implicitDirection s from
      funext fun j => expand_direction (v j)]
    rw [ContinuousMultilinearMap.map_sum]
  simp only [ContinuousMultilinearMap.map_smul_univ, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Function.comp_def]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem partition_size_lt {m : ℕ} (c : OrderedFinpartition m)
    (h : 1 < c.length) (i : Fin c.length) : c.partSize i < m := by
  classical
  have he : ∑ j, c.partSize j = m := by
    simpa [Fintype.card_sigma] using Fintype.card_congr c.equivSigma
  obtain ⟨j, hj⟩ : ∃ j : Fin c.length, j ≠ i := by
    by_contra! hn
    have hsub : Subsingleton (Fin c.length) := ⟨fun a b => (hn a).trans (hn b).symm⟩
    have := Fintype.card_le_one_iff_subsingleton.mpr hsub
    simp at this
    omega
  have hsum : c.partSize j ≤ ∑ l ∈ Finset.univ.erase i, c.partSize l :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩)
  have h := Finset.sum_erase_add Finset.univ c.partSize (Finset.mem_univ i)
  have hp := c.partSize_pos j
  omega

omit [DecidableEq Y] in
private theorem id_deriv_one (p : Y → ℝ) (v : Fin 1 → Y → ℝ) :
    iteratedFDeriv ℝ 1 (id : (Y → ℝ) → Y → ℝ) p v = v 0 := by
  simp [iteratedFDeriv_one_apply]

omit [DecidableEq Y] in
private theorem id_deriv_high (p : Y → ℝ) (k : ℕ) (hk : 1 < k)
    (v : Fin k → Y → ℝ) : iteratedFDeriv ℝ k id p v = 0 := by
  have h := linear_higher_deriv (ContinuousLinearMap.id ℝ (Y → ℝ)) p k hk
  exact congrArg (fun T => T v) h


variable [PseudoMetricSpace (X ⊕ Y)]

omit [DecidableEq X] in
private theorem graph_bound (z : (Y → ℝ) → X → ℝ) (p : Y → ℝ)
    (hz : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) z p)
    {k : ℕ} (hk : 0 < k) (j : Fin k → Y) {a B : ℝ} (hB : 1 ≤ B)
    (h : ∀ x i, |iteratedFDeriv ℝ k z p (fun i => Pi.single (j i) 1) x| ≤
      B * Real.exp (-a * dist (Sum.inl x : X ⊕ Y) (Sum.inr (j i)))) :
    ∀ s i, |coord (iteratedFDeriv ℝ k (fun q => (z q, q)) p
      (fun i => Pi.single (j i) 1)) s| ≤
      B * Real.exp (-a * dist s (Sum.inr (j i))) := by
  intro s i
  have hid : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (id : (Y → ℝ) → Y → ℝ) p :=
    contDiffAt_id
  rw [show (fun q => (z q, q)) = (fun q => (z q, id q)) from rfl,
    iteratedFDeriv_prodMk hz hid (by simp), ContinuousMultilinearMap.prod_apply]
  cases s with
  | inl x => exact h x i
  | inr y =>
    change |iteratedFDeriv ℝ k id p (fun i => Pi.single (j i) 1) y| ≤ _
    by_cases h1 : k = 1
    · subst k
      rw [id_deriv_one]
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      by_cases hy : y = j 0
      · subst y
        simpa using hB
      · simp only [Pi.single_apply, ite_eq_right hy, abs_zero]
        positivity
    · rw [id_deriv_high p k (by omega)]
      simp only [Pi.zero_apply, abs_zero]
      positivity

omit [DecidableEq X] [DecidableEq Y] [PseudoMetricSpace (X ⊕ Y)] in
private theorem graph_deriv (z : (Y → ℝ) → X → ℝ) (p : Y → ℝ)
    (hz : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) z p)
    {k : ℕ} (v : Fin k → Y → ℝ) :
    iteratedFDeriv ℝ k (fun q => (z q, q)) p v =
      (iteratedFDeriv ℝ k z p v, iteratedFDeriv ℝ k id p v) := by
  rw [show (fun q => (z q, q)) = (fun q => (z q, id q)) from rfl,
    iteratedFDeriv_prodMk hz contDiffAt_id (by simp), ContinuousMultilinearMap.prod_apply]

private def unknownLinear (F : ((X → ℝ) × (Y → ℝ)) → X → ℝ)
    (u : (X → ℝ) × (Y → ℝ)) : (X → ℝ) →L[ℝ] X → ℝ :=
  (fderiv ℝ F u).comp (ContinuousLinearMap.inl ℝ (X → ℝ) (Y → ℝ))

private def residual (F : ((X → ℝ) × (Y → ℝ)) → X → ℝ)
    (u : (X → ℝ) × (Y → ℝ)) : ((X → ℝ) × (Y → ℝ)) → X → ℝ :=
  F - ⇑((unknownLinear F u).comp (ContinuousLinearMap.fst ℝ (X → ℝ) (Y → ℝ)))

omit [DecidableEq X] [DecidableEq Y] [PseudoMetricSpace (X ⊕ Y)] in
private theorem residual_first (F : ((X → ℝ) × (Y → ℝ)) → X → ℝ)
    (u : (X → ℝ) × (Y → ℝ)) (hf : DifferentiableAt ℝ F u)
    (v : Fin 1 → (X → ℝ) × (Y → ℝ)) :
    iteratedFDeriv ℝ 1 (residual F u) u v = fderiv ℝ F u (0, (v 0).2) := by
  rw [iteratedFDeriv_one_apply, residual, fderiv_sub hf
    (ContinuousLinearMap.differentiableAt _), ContinuousLinearMap.fderiv]
  change fderiv ℝ F u (v 0) - fderiv ℝ F u ((v 0).1, 0) = _
  rw [← map_sub]
  congr 1
  ext <;> simp

omit [DecidableEq X] [DecidableEq Y] [PseudoMetricSpace (X ⊕ Y)] in
private theorem residual_higher (F : ((X → ℝ) × (Y → ℝ)) → X → ℝ)
    (u : (X → ℝ) × (Y → ℝ)) (hf : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F u)
    (k : ℕ) (hk : 1 < k) :
    iteratedFDeriv ℝ k (residual F u) u = iteratedFDeriv ℝ k F u := by
  rw [residual, iteratedFDeriv_sub_apply (hf.of_le (by simp))
    (ContinuousLinearMap.contDiff _).contDiffAt, linear_higher_deriv _ _ _ hk, sub_zero]

omit [DecidableEq X] [DecidableEq Y] [PseudoMetricSpace (X ⊕ Y)] in
private theorem residual_smooth (F : ((X → ℝ) × (Y → ℝ)) → X → ℝ)
    (u : (X → ℝ) × (Y → ℝ)) (hf : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F u) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (residual F u) u :=
  hf.sub (ContinuousLinearMap.contDiff _).contDiffAt

omit [PseudoMetricSpace (X ⊕ Y)] in
private theorem residual_equation (F : ((X → ℝ) × (Y → ℝ)) → X → ℝ)
    (z : (Y → ℝ) → X → ℝ) (p : Y → ℝ)
    (hz : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) z p)
    (he : ∀ᶠ q in 𝓝 p, F (z q, q) = 0)
    (m : ℕ) (v : Fin m → Y → ℝ) :
    iteratedFDeriv ℝ m (residual F (z p, p) ∘ fun q => (z q, q)) p v =
      -(implicitHessian F (z p, p) *ᵥ iteratedFDeriv ℝ m z p v) := by
  have hev : (residual F (z p, p) ∘ fun q => (z q, q)) =ᶠ[𝓝 p]
      (-(unknownLinear F (z p, p)) : (X → ℝ) →L[ℝ] X → ℝ) ∘ z := by
    filter_upwards [he] with q hq
    change F (z q, q) - unknownLinear F (z p, p) (z q) =
      -(unknownLinear F (z p, p) (z q))
    rw [hq, zero_sub]
  rw [(hev.iteratedFDeriv ℝ m).self_of_nhds,
    ContinuousLinearMap.iteratedFDeriv_comp_left _ hz (by simp)]
  simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe,
    Function.comp_apply, neg_apply, unknownLinear,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, hessian_mulVec]


omit [DecidableEq Y] in
private theorem deriv_id_cases (p : Y → ℝ) {k : ℕ} (hk : 0 < k)
    (v : Fin k → Y → ℝ) :
    iteratedFDeriv ℝ k id p v = if k = 1 then v ⟨0, hk⟩ else 0 := by
  split_ifs with h
  · subst k
    exact id_deriv_one p v
  · exact id_deriv_high p k (by omega) v

omit [DecidableEq X] [DecidableEq Y] [PseudoMetricSpace (X ⊕ Y)] in
private theorem residual_first_general (F : ((X → ℝ) × (Y → ℝ)) → X → ℝ)
    (u : (X → ℝ) × (Y → ℝ)) (hf : DifferentiableAt ℝ F u)
    {k : ℕ} (hk : 0 < k) (hk1 : k = 1) (v : Fin k → (X → ℝ) × (Y → ℝ)) :
    iteratedFDeriv ℝ k (residual F u) u v = fderiv ℝ F u (0, (v ⟨0, hk⟩).2) := by
  subst k
  exact residual_first F u hf v

private theorem partSize_of_length_one {m : ℕ} (c : OrderedFinpartition m)
    (h : c.length = 1) (b : Fin c.length) : c.partSize b = m := by
  classical
  have he : ∑ j, c.partSize j = m := by
    simpa [Fintype.card_sigma] using Fintype.card_congr c.equivSigma
  have he' : (∑ j, c.partSize j) = c.partSize b := by
    apply Finset.sum_eq_single b
    · intro j _ hj
      exfalso
      apply hj
      apply Fin.ext
      omega
    · simp
  omega

private theorem exp_weaken {a b d : ℝ} (hab : a ≤ b) (hd : 0 ≤ d) :
    Real.exp (-b * d) ≤ Real.exp (-a * d) :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hab) hd)

private theorem partition_bound
    (F : ((X → ℝ) × (Y → ℝ)) → X → ℝ) (z : (Y → ℝ) → X → ℝ) (p : Y → ℝ)
    (hf : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F (z p, p))
    (hz : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) z p)
    {m : ℕ} (hm : 0 < m) (hm3 : m ≤ 3) (c : OrderedFinpartition m)
    (j : Fin m → Y) (i : Fin m) (x : X)
    {a B C N : ℝ} (ha : 0 < a) (hB : 1 ≤ B) (hC : 0 ≤ C) (hN : 1 ≤ N)
    (hrow : ∀ x : X ⊕ Y, ∑ u : X ⊕ Y, Real.exp (-(a / 6) * dist x u) ≤ N)
    (hF : ∀ k, 0 < k → k ≤ 3 → ∀ x (s : Fin k → X ⊕ Y) l,
      |implicitPartial F (z p, p) x k s| ≤
        C * Real.exp (-a * dist (Sum.inl x : X ⊕ Y) (s l)))
    (hprev : ∀ k, 0 < k → k < m → ∀ x (j : Fin k → Y) i,
      |iteratedFDeriv ℝ k z p (fun l => Pi.single (j l) 1) x| ≤
        B * Real.exp (-a * dist (Sum.inl x : X ⊕ Y) (Sum.inr (j i)))) :
    |iteratedFDeriv ℝ c.length (residual F (z p, p)) (z p, p)
      (fun b => iteratedFDeriv ℝ (c.partSize b) (fun q => (z q, q)) p
        ((fun l => Pi.single (j l) 1) ∘ c.emb b)) x| ≤
      C * B ^ 3 * N ^ 3 * Real.exp (-(a / 6) * dist (Sum.inl x : X ⊕ Y) (Sum.inr (j i))) := by
  classical
  let w (b : Fin c.length) := iteratedFDeriv ℝ (c.partSize b) (fun q => (z q, q)) p
    ((fun l => Pi.single (j l) 1) ∘ c.emb b)
  have hc := c.length_pos hm
  change |iteratedFDeriv ℝ c.length (residual F (z p, p)) (z p, p) w x| ≤ _
  by_cases hlen : 1 < c.length
  · rw [residual_higher F _ hf _ hlen, expand_multilinear]
    have hw (b : Fin c.length) (s : X ⊕ Y) (l : Fin (c.partSize b)) :
        |coord (w b) s| ≤ B * Real.exp (-a * dist s (Sum.inr (j (c.emb b l)))) :=
      graph_bound z p hz (c.partSize_pos b) (j ∘ c.emb b) hB
        (fun x l => hprev _ (c.partSize_pos b) (partition_size_lt c hlen b) x (j ∘ c.emb b) l) s l
    apply tensor_contract hc (c.length_le.trans hm3) (Sum.inl x) (Sum.inr (j i))
      (c.index i) (fun s => implicitPartial F (z p, p) x c.length s)
      (fun b s => coord (w b) s) ha hB hC hN hrow
      (hF _ hc (c.length_le.trans hm3) x)
    · intro b s
      exact (hw b s ⟨0, c.partSize_pos b⟩).trans (mul_le_of_le_one_right (by linarith)
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) dist_nonneg)))
    · intro s
      simpa only [c.emb_invEmbedding] using hw (c.index i) s (c.invEmbedding i)
  · have hlen1 : c.length = 1 := by omega
    let b : Fin c.length := ⟨0, hc⟩
    have hsize := partSize_of_length_one c hlen1 b
    rw [residual_first_general F _ (hf.differentiableAt (by simp)) hc hlen1 w]
    have hsecond : (w b).2 = if c.partSize b = 1 then
        Pi.single (j (c.emb b ⟨0, c.partSize_pos b⟩)) 1 else 0 := by
      dsimp only [w]
      rw [graph_deriv z p hz, deriv_id_cases p (c.partSize_pos b)]
      rfl
    change |fderiv ℝ F (z p, p) (0, (w b).2) x| ≤ _
    rw [hsecond]
    split_ifs with hs
    · have hm1 : m = 1 := hsize ▸ hs
      have hi : c.emb b ⟨0, c.partSize_pos b⟩ = i := by
        apply Fin.ext
        omega
      rw [hi]
      have h := hF 1 (by omega) (by omega) x (fun _ => Sum.inr (j i)) 0
      have hbound : |fderiv ℝ F (z p, p) (0, Pi.single (j i) 1) x| ≤
          C * Real.exp (-a * dist (Sum.inl x : X ⊕ Y) (Sum.inr (j i))) := by
        simpa [implicitPartial, iteratedFDeriv_one_apply, implicitDirection] using h
      have hBN : 1 ≤ B ^ 3 * N ^ 3 :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ hB) (one_le_pow₀ hN)
      exact hbound.trans (mul_le_mul (show C ≤ C * B ^ 3 * N ^ 3 by
        calc C = C * 1 := by ring
             _ ≤ C * (B ^ 3 * N ^ 3) := mul_le_mul_of_nonneg_left hBN hC
             _ = _ := by ring)
        (exp_weaken (by linarith) dist_nonneg) (Real.exp_nonneg _) (by positivity))
    · simp only [Prod.mk_zero_zero, map_zero, Pi.zero_apply, abs_zero]
      positivity


omit [DecidableEq Y] in
private theorem inverse_bound (A : Matrix X X ℝ) (hA : IsUnit A) (v : X → ℝ)
    (y : X ⊕ Y) {a M H N : ℝ} (ha : 0 < a) (hM : 0 ≤ M) (hH : 0 ≤ H)
    (hrow : ∀ x : X ⊕ Y, ∑ u : X ⊕ Y, Real.exp (-(a / 12) * dist x u) ≤ N)
    (hInv : ∀ x u, |A⁻¹ x u| ≤ M * Real.exp (-a * dist (Sum.inl x : X ⊕ Y) (Sum.inl u)))
    (hV : ∀ u, |(A *ᵥ v) u| ≤ H * Real.exp (-(a / 6) * dist (Sum.inl u : X ⊕ Y) y)) :
    ∀ x, |v x| ≤ M * H * N * Real.exp (-(a / 12) * dist (Sum.inl x : X ⊕ Y) y) := by
  intro x
  have hv : A⁻¹ *ᵥ (A *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A
      ((Matrix.isUnit_iff_isUnit_det A).mp hA), Matrix.one_mulVec]
  have he : v x = ∑ u, A⁻¹ x u * (A *ᵥ v) u := by
    exact congrFun hv.symm x
  rw [he]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have ht (u : X) : |A⁻¹ x u * (A *ᵥ v) u| ≤
      M * H * Real.exp (-(a / 12) * dist (Sum.inl x : X ⊕ Y) y) *
        Real.exp (-(a / 12) * dist (Sum.inl x : X ⊕ Y) (Sum.inl u)) := by
    rw [abs_mul]
    apply (mul_le_mul (hInv x u) (hV u) (abs_nonneg _) (by positivity)).trans
    calc
      _ = M * H * Real.exp (-a * dist (Sum.inl x : X ⊕ Y) (Sum.inl u) +
          -(a / 6) * dist (Sum.inl u : X ⊕ Y) y) := by rw [Real.exp_add]; ring
      _ ≤ M * H * Real.exp (-(a / 12) * dist (Sum.inl x : X ⊕ Y) y +
          -(a / 12) * dist (Sum.inl x : X ⊕ Y) (Sum.inl u)) := by
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
        have hh := mul_le_mul_of_nonneg_left (dist_triangle
          (Sum.inl x : X ⊕ Y) (Sum.inl u) y) ha.le
        linarith [mul_nonneg ha.le (dist_nonneg (x := (Sum.inl x : X ⊕ Y)) (y := Sum.inl u)),
          mul_nonneg ha.le (dist_nonneg (x := (Sum.inl u : X ⊕ Y)) (y := y))]
      _ = _ := by rw [Real.exp_add]; ring
  apply (Finset.sum_le_sum fun u _ => ht u).trans
  rw [← Finset.mul_sum]
  have hsum : ∑ u : X, Real.exp (-(a / 12) * dist (Sum.inl x : X ⊕ Y) (Sum.inl u)) ≤ N := by
    apply le_trans _ (hrow (Sum.inl x))
    rw [Fintype.sum_sum_type]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => Real.exp_nonneg _)
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring)

/-- One implicit differentiation step with previously controlled lower derivatives. -/
theorem implicit_step
    (F : ((X → ℝ) × (Y → ℝ)) → X → ℝ) (z : (Y → ℝ) → X → ℝ) (p : Y → ℝ)
    (hf : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F (z p, p))
    (hz : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) z p)
    (he : ∀ᶠ q in 𝓝 p, F (z q, q) = 0)
    {m : ℕ} (hm : 0 < m) (hm3 : m ≤ 3)
    {a B C M N : ℝ} (ha : 0 < a) (hB : 1 ≤ B) (hC : 0 ≤ C) (hM : 0 ≤ M) (hN : 1 ≤ N)
    (hrow : ∀ x : X ⊕ Y, ∑ u : X ⊕ Y, Real.exp (-(a / 12) * dist x u) ≤ N)
    (hF : ∀ k, 0 < k → k ≤ 3 → ∀ x (s : Fin k → X ⊕ Y) l,
      |implicitPartial F (z p, p) x k s| ≤
        C * Real.exp (-a * dist (Sum.inl x : X ⊕ Y) (s l)))
    (hA : IsUnit (implicitHessian F (z p, p)))
    (hInv : ∀ x u, |(implicitHessian F (z p, p))⁻¹ x u| ≤
      M * Real.exp (-a * dist (Sum.inl x : X ⊕ Y) (Sum.inl u)))
    (hprev : ∀ k, 0 < k → k < m → ∀ x (j : Fin k → Y) i,
      |iteratedFDeriv ℝ k z p (fun l => Pi.single (j l) 1) x| ≤
        B * Real.exp (-a * dist (Sum.inl x : X ⊕ Y) (Sum.inr (j i)))) :
    ∀ x (j : Fin m → Y) i,
      |iteratedFDeriv ℝ m z p (fun l => Pi.single (j l) 1) x| ≤
        M * ((Fintype.card (OrderedFinpartition m) : ℝ) * (C * B ^ 3 * N ^ 3)) * N *
          Real.exp (-(a / 12) * dist (Sum.inl x : X ⊕ Y) (Sum.inr (j i))) := by
  classical
  intro x j i
  let v : Fin m → Y → ℝ := fun l => Pi.single (j l) 1
  have hrow' (s : X ⊕ Y) : ∑ u : X ⊕ Y, Real.exp (-(a / 6) * dist s u) ≤ N :=
    (Finset.sum_le_sum fun u _ => exp_weaken (by linarith : a / 12 ≤ a / 6) dist_nonneg).trans
      (hrow s)
  apply inverse_bound _ hA (iteratedFDeriv ℝ m z p v) (Sum.inr (j i))
    ha hM (by positivity) hrow hInv _ x
  intro u
  have h := residual_equation F z p hz he m v
  have ht : |(implicitHessian F (z p, p) *ᵥ iteratedFDeriv ℝ m z p v) u| =
      |iteratedFDeriv ℝ m (residual F (z p, p) ∘ fun q => (z q, q)) p v u| := by
    rw [h, Pi.neg_apply, abs_neg]
  rw [ht]
  have hg : ContDiffAt ℝ (m : WithTop ℕ∞) (fun q => (z q, q)) p :=
    (hz.prodMk contDiffAt_id).of_le (by simp)
  rw [iteratedFDeriv_comp (f := fun q => (z q, q)) (g := residual F (z p, p))
    ((residual_smooth F _ hf).of_le (by simp)) hg (le_refl (m : WithTop ℕ∞))]
  simp only [FormalMultilinearSeries.taylorComp, sum_apply,
    FormalMultilinearSeries.compAlongOrderedFinpartition_apply,
    OrderedFinpartition.applyOrderedFinpartition_apply, ftaylorSeries, Finset.sum_apply]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : OrderedFinpartition m, C * B ^ 3 * N ^ 3 *
        Real.exp (-(a / 6) * dist (Sum.inl u : X ⊕ Y) (Sum.inr (j i))) :=
      Finset.sum_le_sum fun c _ =>
        partition_bound F z p hf hz hm hm3 c j i u ha hB hC hN hrow' hF hprev
    _ = _ := by simp; ring

end

end SigmaModel.ImplicitDerivatives
