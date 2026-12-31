module

public import YMFlow.M3.Proofs.Retained.KerV

/-!
# x.retained, stage E10: the on-shell vectors along a sequence of tori

`y_eq`: the vector `y_b` of a torus is `δ_b - C(V₂δ_b)`, with the propagator `C` and the second derivatives `V₂`; `z_eq`: `z_{bb'} = -C(V₃(y_b)y_{b'})`.
`y_vec`, `z_vec`: they are of the class `VecL`, with the limits `yZ`, `zZ` given by the same formulas on `ℤ⁴`.
-/

@[expose] public section

noncomputable section

open Set Metric Filter Topology Matrix
open YMFlow.Lib.Laplace
open YMFlow.Lib.Taylor hiding D3
open YMFlow.Lib.Ward hiding Lg_near
open YMFlow.Lib.Critical hiding hJ rJ
open scoped Classical

namespace YMFlow.M3.Proofs.Retained

open Cr VX

/-! ## A finite linear system -/

section Fin

variable {ι J : Type} [Fintype ι] [Fintype J] {j : ι → J} {C V : J → J → T3}

theorem mv_fin (A : J → J → T3) (y : J → T3) (a : J) : mv A y a = ∑ b, A a b * y b := tsum_fintype _

/-- **The solution of `V x = -w` on the labels `j`.** -/
theorem solve [DecidableEq ι] (hj : Function.Injective j) (hl : ∀ a, a ∉ Set.range j → ∀ b, C a b = 0) (hr : ∀ b, b ∉ Set.range j → ∀ a, C a b = 0)
    (hCV : ∀ i k, mm C V (j i) (j k) = if i = k then 1 else 0) {x w : J → T3} (hx : ∀ a, a ∉ Set.range j → x a = 0)
    (h : ∀ i, w (j i) + mv V x (j i) = 0) : x = fun a => -mv C w a := by
  funext a
  by_cases ha : a ∈ Set.range j
  swap
  · rw [hx a ha, mv_fin, Finset.sum_eq_zero fun b _ => by rw [hl a ha, zero_mul], neg_zero]
  obtain ⟨i, rfl⟩ := ha
  have e1 : ∀ b, C (j i) b * w b = -(C (j i) b * mv V x b) := fun b => by
    by_cases hb : b ∈ Set.range j
    · obtain ⟨k, rfl⟩ := hb
      rw [eq_neg_of_add_eq_zero_left (h k), mul_neg]
    · rw [hr b hb, zero_mul, zero_mul, neg_zero]
  have e2 : ∑ b, C (j i) b * mv V x b = ∑ c, mm C V (j i) c * x c := by
    have e3 : ∀ c, mm C V (j i) c = ∑ b, C (j i) b * V b c := fun c => tsum_fintype _
    simp only [mv_fin, e3, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => by ring
  have e4 : ∑ c, mm C V (j i) c * x c = ∑ k, (if i = k then 1 else 0) * x (j k) :=
    (Fintype.sum_of_injective j hj _ _ (fun c hc => by rw [hx c hc, mul_zero]) fun k => by rw [hCV]).symm
  rw [mv_fin, Finset.sum_congr rfl fun b _ => e1 b, Finset.sum_neg_distrib, e2, e4, neg_neg, Finset.sum_eq_single i]
  · rw [if_pos rfl, one_mul]
  · intro k _ hk; rw [if_neg (Ne.symm hk), zero_mul]
  · intro hi; exact absurd (Finset.mem_univ i) hi

end Fin

/-! ## The vectors on one torus -/

section One

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ} {Lc : ℕ+} {H : HaarChart N} {K : Construction N ε} {W : Fin 3 → LocalAction N c Cj}
  {θ : ContDiffBump (0 : Lie N)} {cc : Field (Torus Lc) (Lie N) → EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N)}
  {R Kc : Set (EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N))} {r₀ r₁ ρ₀ lam ρ : ℝ}

/-- The coarse part of a vector. -/
def ycT (K : Construction N ε) (Lc : ℕ+) (b : Field (Torus Lc) (Lie N)) : JT K Lc → T3
  | (.inl _, _) => 0
  | (.inr f, α) => (inner ℝ (lieBasis N α) (b f) : ℝ) • (1 : T3)

theorem yJ_coarse (A b : Field (Torus Lc) (Lie N)) (f : Link (Torus Lc)) (α : LieIdx N) : yJ K cc A b (.inr f, α) = ycT K Lc b (.inr f, α) := by
  refine Eq.trans (tT_congr (g := fun _ => inner ℝ (lieBasis N α) (b f)) (Eventually.of_forall fun s => ?_)) (tT_const _)
  show inner ℝ (lieBasis N α) (((0 : Field (Torus Lc) (Lie N)) + b) f) = _
  rw [zero_add]

theorem zJ_coarse (A b b' : Field (Torus Lc) (Lie N)) (f : Link (Torus Lc)) (α : LieIdx N) : zJ K cc A b b' (.inr f, α) = 0 := by
  refine Eq.trans (tT_congr (g := fun _ => 0) (Eventually.of_forall fun s => ?_)) tT_zero
  show inner ℝ (lieBasis N α) ((0 : Field (Torus Lc) (Lie N)) f) = _
  rw [Pi.zero_apply, inner_zero_right]

/-- The coordinates vanish on the tree. -/
theorem jv_tree {z : ℝ → XT K Lc} {e : Link (Torus (K.fineSide Lc))} (he : inTreeT K.b e) (α : LieIdx N) :
    jv (fun s => cJ K Lc (z s)) (.inl e, α) = 0 :=
  (tT_congr (g := fun _ => 0) (Eventually.of_forall fun _ => dif_pos he)).trans tT_zero

theorem not_jF {a : JT K Lc} (ha : a ∉ Set.range (jF K Lc)) : (∃ f α, a = (.inr f, α)) ∨ ∃ e α, a = (.inl e, α) ∧ inTreeT K.b e := by
  obtain ⟨e | f, α⟩ := a
  · by_cases he : inTreeT K.b e
    · exact Or.inr ⟨e, α, rfl, he⟩
    · exact absurd ⟨(⟨e, he⟩, α), rfl⟩ ha
  · exact Or.inl ⟨f, α, rfl⟩

variable (T : TorL H K W θ cc R Kc r₀ r₁ ρ₀ lam ρ) (A : Field (Torus Lc) (Lie N))

include T

/-- **The on-shell vector.** -/
theorem TorL.y_eq (b : Field (Torus Lc) (Lie N)) :
    yJ K cc A b = fun a => ycT K Lc b a + -mv (CJt K (W 0) cc A) (mv (V2t K (W 0) cc A) (ycT K Lc b)) a := by
  have h := solve (C := CJt K (W 0) cc A) (V := V2t K (W 0) cc A) (x := fun a => yJ K cc A b a - ycT K Lc b a)
    (w := mv (V2t K (W 0) cc A) (ycT K Lc b)) (jF_inj (K := K) (Lc := Lc)) (fun a ha b => emb_l _ ha b) (fun b hb a => emb_r _ a hb) (T.line_inv A)
    (fun a ha => by
      rcases not_jF ha with ⟨f, α, rfl⟩ | ⟨e, α, rfl, he⟩
      · rw [yJ_coarse, sub_self]
      · rw [show yJ K cc A b (.inl e, α) = 0 from jv_tree he α]; exact sub_zero 0)
    fun i => by
      rw [← T.line_s1 A b i.1.1 i.2]
      simp only [mv_fin, mul_sub, Finset.sum_sub_distrib]
      exact add_sub_cancel _ _
  funext a
  rw [← congrFun h a]
  exact (add_sub_cancel _ _).symm

/-- **The second-order vector.** -/
theorem TorL.z_eq (b b' : Field (Torus Lc) (Lie N)) :
    zJ K cc A b b' = fun a => -mv (CJt K (W 0) cc A) (mv (cx (yJ K cc A b) (V3t K (W 0) cc A)) (yJ K cc A b')) a :=
  solve (C := CJt K (W 0) cc A) (V := V2t K (W 0) cc A) (jF_inj (K := K) (Lc := Lc)) (fun a ha b => emb_l _ ha b) (fun b hb a => emb_r _ a hb) (T.line_inv A)
    (fun a ha => by
      rcases not_jF ha with ⟨f, α, rfl⟩ | ⟨e, α, rfl, he⟩
      · exact zJ_coarse A b b' f α
      · exact jv_tree he α)
    fun i => T.line_s2 A b b' i.1.1 i.2

end One

/-! ## The limits -/

section Lim

variable {L : ℕ → ℕ+} {I : Type} {J : ℕ → Type} {S : Sys L I J}

theorem VecL.add {x y : ∀ m, J m → T3} {x' y' : I → T3} (hx : VecL S x x') (hy : VecL S y y') : VecL S (fun m j => x m j + y m j) fun i => x' i + y' i where
  bd := by
    obtain ⟨δ, hδ, C, hC, h1⟩ := hx.bd
    obtain ⟨δ', hδ', D, hD, h2⟩ := hy.bd
    refine ⟨min δ δ', lt_min hδ hδ', C + D, add_nonneg hC hD, ?_⟩
    filter_upwards [h1, h2] with m h1 h2 j
    have p := S.nT_nonneg m j
    rw [add_mul]
    refine (n3_add_le _ _).trans (add_le_add ((h1 j).trans ?_) ((h2 j).trans ?_))
    · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) p))) hC
    · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) p))) hD
  lim i := (hx.lim i).add (hy.lim i)

/-- Two labels have different projections on the large tori. -/
theorem pr_ne_ev {i i₀ : I} (h : i ≠ i₀) : ∀ᶠ m in atTop, S.pr m i ≠ S.pr m i₀ := by
  filter_upwards [S.lf_ev i, S.lf_ev i₀] with m h1 h2 h3
  exact h (by rw [← h1, ← h2, h3])

/-- **A unit vector.** -/
theorem VecL.delta [DecidableEq I] [∀ m, DecidableEq (J m)] (i₀ : I) : VecL S (fun m j => if j = S.pr m i₀ then 1 else 0) fun i => if i = i₀ then 1 else 0 where
  bd := by
    refine ⟨1, one_pos, n3 1 * Real.exp (pdist (S.pos i₀) 0), mul_nonneg (n3_nonneg _) (Real.exp_pos _).le, Eventually.of_forall fun m j => ?_⟩
    have p := n3_nonneg (1 : T3)
    split_ifs with h
    · have h1 := S.nT_pr_le m i₀
      rw [h, mul_assoc, ← Real.exp_add]
      exact le_mul_of_one_le_right p (Real.one_le_exp (by linarith))
    · rw [n3_zero]; positivity
  lim i := by
    by_cases h : i = i₀
    · subst h; simp only [if_true]; exact tendsto_const_nhds
    · rw [if_neg h]
      exact tendsto_const_nhds.congr' ((pr_ne_ev (S := S) h).mono fun m hm => (if_neg hm).symm)

end Lim

/-- A unit vector on the joint labels of `ℤ⁴`. -/
def dlZ {N : ℕ} (a : FLab N) : JLab N → T3 := fun i => if i = (.inr a.1, a.2) then 1 else 0

/-- The on-shell vector on `ℤ⁴`. -/
def yZ {N : ℕ} (C V : JLab N → JLab N → T3) (a : FLab N) : JLab N → T3 := fun i => dlZ a i + -mv C (mv V (dlZ a)) i

/-- The second-order vector on `ℤ⁴`. -/
def zZ {N : ℕ} (C : JLab N → JLab N → T3) (V : JLab N → JLab N → JLab N → T3) (y y' : JLab N → T3) : JLab N → T3 := fun i => -mv C (mv (cx y V) y') i

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ} {K : Construction N ε} {W : Fin 3 → LocalAction N c Cj} {Lc : ℕ → ℕ+} {H : HaarChart N}
  {cc : ∀ m, Field (Torus (Lc m)) (Lie N) → EuclideanSpace ℝ (FreeT K.b (K.fineSide (Lc m)) × LieIdx N)}
  {θ : ℕ → ContDiffBump (0 : Lie N)} {R Kc : ∀ m, Set (EuclideanSpace ℝ (FreeT K.b (K.fineSide (Lc m)) × LieIdx N))} {r₀ r₁ ρ₀ lam ρ : ℕ → ℝ}
  (T : ∀ m, TorL H K W (θ m) (cc m) (R m) (Kc m) (r₀ m) (r₁ m) (ρ₀ m) (lam m) (ρ m)) (A : ∀ m, Field (Torus (Lc m)) (Lie N))
  {hL : Tendsto (fun m => (Lc m : ℕ)) atTop atTop}

/-- The coarse unit field of a label. -/
def bT (Lc : ℕ → ℕ+) (a : FLab N) (m : ℕ) : Field (Torus (Lc m)) (Lie N) := atLink (projLink (Lc m) a.1) (lieBasis N a.2)

theorem ycT_bT (a : FLab N) (m : ℕ) : ycT K (Lc m) (bT Lc a m) = fun j => if j = (jSys K hL).pr m (.inr a.1, a.2) then 1 else 0 := by
  funext j
  obtain ⟨e | f, α⟩ := j
  · exact (if_neg fun h => Sum.inl_ne_inr (Prod.mk.inj h).1).symm
  · show (inner ℝ (lieBasis N α) (atLink (projLink (Lc m) a.1) (lieBasis N a.2) f) : ℝ) • (1 : T3) = if (Sum.inr f, α) = (Sum.inr (projLink (Lc m) a.1), a.2) then 1 else 0
    unfold atLink
    by_cases hf : f = projLink (Lc m) a.1
    · rw [hf, Pi.single_eq_same, orthonormal_iff_ite.1 (lieBasis N).orthonormal]
      by_cases hα : α = a.2
      · rw [if_pos hα, if_pos (by rw [hα]), one_smul]
      · rw [if_neg hα, if_neg (fun h => hα (Prod.mk.inj h).2), zero_smul]
    · rw [Pi.single_eq_of_ne hf, inner_zero_right, zero_smul, if_neg fun h => hf (Sum.inr_injective (Prod.mk.inj h).1)]

include T

/-- **The on-shell vectors converge.** -/
theorem y_vec {C' V' : JLab N → JLab N → T3} (hC : KerL (jSys K hL) (fun m => CJt K (W 0) (cc m) (A m)) C')
    (hV : KerL (jSys K hL) (fun m => V2t K (W 0) (cc m) (A m)) V') (a : FLab N) :
    VecL (jSys K hL) (fun m => yJ K (cc m) (A m) (bT Lc a m)) (yZ C' V' a) := by
  have hd : VecL (jSys K hL) (fun m => ycT K (Lc m) (bT Lc a m)) (dlZ a) := by
    simp only [ycT_bT (K := K) (hL := hL)]
    exact VecL.delta (S := jSys K hL) (.inr a.1, a.2)
  have e : (fun m => yJ K (cc m) (A m) (bT Lc a m)) = fun m i => ycT K (Lc m) (bT Lc a m) i +
      -mv (CJt K (W 0) (cc m) (A m)) (mv (V2t K (W 0) (cc m) (A m)) (ycT K (Lc m) (bT Lc a m))) i := funext fun m => (T m).y_eq (A m) _
  rw [e]
  exact hd.add (hC.mv (hV.mv hd)).neg

/-- **The second-order vectors converge.** -/
theorem z_vec {C' : JLab N → JLab N → T3} {V' : JLab N → JLab N → JLab N → T3} (hC : KerL (jSys K hL) (fun m => CJt K (W 0) (cc m) (A m)) C')
    (hV : V3L (jSys K hL) (fun m => V3t K (W 0) (cc m) (A m)) V') {a a' : FLab N} {y y' : JLab N → T3}
    (hy : VecL (jSys K hL) (fun m => yJ K (cc m) (A m) (bT Lc a m)) y) (hy' : VecL (jSys K hL) (fun m => yJ K (cc m) (A m) (bT Lc a' m)) y') :
    VecL (jSys K hL) (fun m => zJ K (cc m) (A m) (bT Lc a m) (bT Lc a' m)) (zZ C' V' y y') := by
  have e : (fun m => zJ K (cc m) (A m) (bT Lc a m) (bT Lc a' m)) = fun m i => -mv (CJt K (W 0) (cc m) (A m))
      (mv (cx (yJ K (cc m) (A m) (bT Lc a m)) (V3t K (W 0) (cc m) (A m))) (yJ K (cc m) (A m) (bT Lc a' m))) i := funext fun m => (T m).z_eq (A m) _ _
  rw [e]
  exact (hC.mv ((V3L.cx hy hV).mv hy')).neg

end YMFlow.M3.Proofs.Retained
