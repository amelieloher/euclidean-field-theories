module

public import YMFlow.M1.Proofs.Fluctuation.TorI
import YMFlow.Lib.Graphs.Graphs03
import YMFlow.Lib.Misc.Misc02

/-!
# The torus step: `Γ^Λ`, `J^Λ`, `(K')^Λ` and the positivity of `M^Λ` (helper of Fluctuation)
-/

@[expose] public section

noncomputable section

open scoped Matrix

namespace YMFlow.M1.Fluctuation

open YMFlow

variable {p : BlockParams} {Lc Lf : ℕ+} (h : (Lf : ℕ) = p.b * Lc) {K : Kern} (D : Setup p K)
  (hK : K.TransInv)

include h D hK in
theorem inv_eq : (stepMatT p Lc Lf K)⁻¹ = Pmat D Lf :=
  Matrix.inv_eq_right_inv (stepMat_mul_P h D hK)

include h D hK in
theorem gammaT_eq : gammaT p Lc Lf K = perKern Lf Lf (K.gamma p) := by
  funext e e'
  rw [D.gamma_eq]
  unfold gammaT
  split_ifs with hf
  · rw [inv_eq h D hK]; rfl
  · symm
    refine tree_zero_of (dvd_Lf h) D.Γtree e e' ?_
    by_contra hc
    exact hf ⟨fun h1 => hc (Or.inl h1), fun h2 => hc (Or.inr h2)⟩

include h D hK in
theorem jmapT_eq : jmapT p Lc Lf K = perKern Lf Lc (K.jmap p) := by
  funext e f
  unfold jmapT
  simp only [gammaT_eq h D hK, TbT_eq, D.gamma_eq, D.jmap_eq]
  rw [← perKern_mul D.Γrow (TbKern_col p D.hb) (perInv_ktr (per_T h))]
  refine Finset.sum_congr rfl fun e' _ => ?_
  rw [perKern_ktr (per_T h)]

include h D hK in
theorem primeT_eq : primeT p Lc Lf K = perKern Lc Lc (K.prime p) := by
  funext f f'
  unfold primeT
  simp only [jmapT_eq h D hK, TbT_eq]
  rw [perKern_mul (TbKern_row p) D.Jrow (per_jmap h hK), D.prime_eq',
    perKern_sub rowB_idK ((YMFlow.M1.Fluctuation.RowB.mul (TbKern_row p)) D.Jrow D.SJ_nonneg), perKern_idK]

include h D hK in
theorem gammaT_proj (e e' : Link ℤ) :
    gammaT p Lc Lf K (projLink Lf e) (projLink Lf e') =
      ∑' v : Pt ℤ, K.gamma p e (e'.1 + (Lf : ℤ) • v, e'.2) := by
  rw [gammaT_eq h D hK]
  exact perKern_proj (per_gamma h hK) e e'

include h D hK in
theorem jmapT_proj (e f : Link ℤ) :
    jmapT p Lc Lf K (projLink Lf e) (projLink Lc f) =
      ∑' v : Pt ℤ, K.jmap p e (f.1 + (Lc : ℤ) • v, f.2) := by
  rw [jmapT_eq h D hK]
  exact perKern_proj (per_jmap h hK) e f

/-- The extension by zero of a field on the free links. -/
def ext0 (b : ℕ) {L : ℕ+} (x : FreeT b L → ℝ) (t : Link (Torus L)) : ℝ :=
  if ht : inTreeT b t then 0 else x ⟨t, ht⟩

theorem sum_ext0 {b : ℕ} {L : ℕ+} (x : FreeT b L → ℝ) (F : Link (Torus L) → ℝ) :
    ∑ t, ext0 b x t * F t = ∑ e : FreeT b L, x e * F e.1 := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun t : Link (Torus L) => ¬ inTreeT b t)]
  have h0 : ∑ t : {t : Link (Torus L) // ¬¬ inTreeT b t}, ext0 b x t.1 * F t.1 = 0 :=
    Finset.sum_eq_zero fun t _ => by
      rw [ext0, dif_pos (not_not.1 t.2), zero_mul]
  rw [h0, add_zero]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [ext0, dif_neg t.2]

theorem dot_ext0 {b : ℕ} {L : ℕ+} (x : FreeT b L → ℝ) : x ⬝ᵥ x = ∑ t, ext0 b x t ^ 2 := by
  simp only [pow_two]
  rw [sum_ext0]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [ext0, dif_neg t.2]

theorem dot_P_ext0 (x : FreeT p.b Lf → ℝ) :
    x ⬝ᵥ (Pmat D Lf *ᵥ x) =
      ∑ t, ext0 p.b x t * ∑ t', perKern Lf Lf D.Γ t t' * ext0 p.b x t' := by
  rw [sum_ext0]
  refine Finset.sum_congr rfl fun e _ => ?_
  congr 1
  have := sum_ext0 x (fun t' => perKern Lf Lf D.Γ e.1 t')
  simp only [Matrix.mulVec, dotProduct, Pmat]
  rw [Finset.sum_congr rfl fun t' _ => mul_comm (perKern Lf Lf D.Γ e.1 t') (ext0 p.b x t'), this]
  exact Finset.sum_congr rfl fun e' _ => mul_comm _ _

include h in
theorem freeL2_boxTr (x : FreeT p.b Lf → ℝ) (N : ℕ) : FreeL2 p.b (boxTr Lf (ext0 p.b x) N) := by
  refine ⟨summable_of_ne_finset_zero (s := boxL (N * Lf)) fun e he => ?_, fun e he => ?_⟩
  · rw [boxTr_out _ _ he]; ring
  · unfold boxTr
    split_ifs
    · simp only [periodic]
      rw [ext0, dif_pos ((inTreeT_proj (dvd_Lf h) e).2 he)]
    · rfl

include h D hK in
theorem P_bounds {c C : ℝ} (hI : ∀ g, FreeL2 p.b g →
      c * l2sq g ≤ (K.gamma p).pair g g ∧ (K.gamma p).pair g g ≤ C * l2sq g)
    (x : FreeT p.b Lf → ℝ) :
    c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (Pmat D Lf *ᵥ x) ∧ x ⬝ᵥ (Pmat D Lf *ᵥ x) ≤ C * (x ⬝ᵥ x) := by
  rw [dot_P_ext0, dot_ext0]
  rw [D.gamma_eq] at hI
  have hC0 : 0 ≤ 2 * D.c⁻¹ := by have := D.hc; positivity
  exact avg_bounds hC0 D.ha D.Γdecay' (per_Γ h D hK) (ext0 p.b x)
    (fun N _ => (hI _ (freeL2_boxTr h x N)).1) (fun N _ => (hI _ (freeL2_boxTr h x N)).2)

include h D hK in
theorem P_posDef {c C : ℝ} (hc : 0 < c) (hI : ∀ g, FreeL2 p.b g →
      c * l2sq g ≤ (K.gamma p).pair g g ∧ (K.gamma p).pair g g ≤ C * l2sq g) :
    (Pmat D Lf).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.IsHermitian.ext fun e e' => ?_, fun x hx => ?_⟩
  · simp only [star_trivial, Pmat]
    rw [← perKern_ktr (per_Γ h D hK)]
    have hs : Lib.Misc.ktr D.Γ = D.Γ := funext fun a => funext fun b => D.Γsymm b a
    rw [hs]
  · simp only [star_trivial]
    have h1 := (P_bounds h D hK hI x).1
    have h2 : 0 < x ⬝ᵥ x := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))
      (Ne.symm (mt dotProduct_self_eq_zero.1 hx))
    exact lt_of_lt_of_le (mul_pos hc h2) h1

include h D hK in
theorem stepMat_posDef {c C : ℝ} (hc : 0 < c) (hI : ∀ g, FreeL2 p.b g →
      c * l2sq g ≤ (K.gamma p).pair g g ∧ (K.gamma p).pair g g ≤ C * l2sq g) :
    (stepMatT p Lc Lf K).PosDef := by
  have hPM : Pmat D Lf * stepMatT p Lc Lf K = 1 := mul_eq_one_comm.1 (stepMat_mul_P h D hK)
  have := (P_posDef h D hK hc hI).inv
  rwa [Matrix.inv_eq_right_inv hPM] at this

theorem prime_act (B : Link (Torus Lc) → ℝ) :
    Matrix.of (primeT p Lc Lf K) *ᵥ B = B - TbMat p Lc Lf *ᵥ jFieldT p Lc Lf K B := by
  funext f
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, primeT, sub_mul, Finset.sum_sub_distrib,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, Pi.sub_apply, TbMat,
    jFieldT]
  congr 1
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun e : Link (Torus Lf) => ¬ inTreeT p.b e)]
  have h0 : ∑ e : {e : Link (Torus Lf) // ¬¬ inTreeT p.b e}, ∑ f',
      TbT p Lc Lf f e.1 * jmapT p Lc Lf K e.1 f' * B f' = 0 :=
    Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun f' _ => by
      rw [Lib.Graphs.jmapT_tree (not_not.1 e.2), mul_zero, zero_mul]
  rw [h0, add_zero]
  exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f' _ => by ring

end YMFlow.M1.Fluctuation
