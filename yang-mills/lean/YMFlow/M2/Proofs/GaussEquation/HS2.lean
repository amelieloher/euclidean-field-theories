module

public import YMFlow.M2.Proofs.GaussEquation.Score
public import Mathlib.Analysis.InnerProductSpace.Calculus
import YMFlow.Lib.Graphs.Graphs03
import YMFlow.Lib.Graphs.Graphs06
public import YMFlow.Lib.Taylor.Taylor10
public import YMFlow.Lib.Taylor.Taylor12

/-!
# x.gaussequation, helper: the pointwise identities of the integration by parts (09:137-139)

Polynomial bounds read through `zeroTree` hold everywhere (`PG_zt`, `PG_fderiv_zt`); derivatives along a line
`Y ↦ A + 1_e Y` at a field `A` which vanishes on `𝒯` (`hasFDerivAt_line`); the algebraic identity
`Σ_α (Σ_{e'} m_{e'}⟨u_{e'}, t_α⟩) g⟨v, t_α⟩ = g Σ_{e'} m_{e'}⟨u_{e'}, v⟩` (`sum_score_mul`) and the product rule
`⟨∂_e(G⟨𝖷_e, t_α⟩), t_α⟩ = G⟨t_α, ∂_{e,t_α}𝖷_e⟩ + ⟨𝖷_e, t_α⟩⟨∂_eG, t_α⟩` (`inner_coordGrad_mul`).
-/

public section

noncomputable section

open YMFlow MeasureTheory ProbabilityTheory Set

namespace YMFlow.M2.Proofs.GaussEquation

variable {N : ℕ} {L : ℕ+} {b : ℕ}

section Generic

variable {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem PG_fderiv_mul {c d : E → ℝ} (hc : Differentiable ℝ c) (hd : Differentiable ℝ d) (h0c : PG c)
    (h0d : PG d) (h1c : PG (fderiv ℝ c)) (h1d : PG (fderiv ℝ d)) :
    PG (fderiv ℝ (fun x => c x * d x)) := by
  have h : ∀ x, fderiv ℝ (fun x => c x * d x) x = c x • fderiv ℝ d x + d x • fderiv ℝ c x :=
    fun x => ((hc x).hasFDerivAt.mul (hd x).hasFDerivAt).fderiv
  have := (h0c.smul h1d).add (h0d.smul h1c)
  exact this.of_le 1 zero_le_one fun x => by rw [h x, one_mul]

theorem PG_fderiv_clm_comp {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (Lm : W →L[ℝ] V)
    {g : E → W} (hg : Differentiable ℝ g) (h1 : PG (fderiv ℝ g)) :
    PG (fderiv ℝ (fun x => Lm (g x))) := by
  have h : ∀ x, fderiv ℝ (fun x => Lm (g x)) x = Lm.comp (fderiv ℝ g x) :=
    fun x => (Lm.hasFDerivAt.comp x (hg x).hasFDerivAt).fderiv
  exact h1.of_le ‖Lm‖ (norm_nonneg _) fun x => by
    rw [h x]; exact ContinuousLinearMap.opNorm_comp_le _ _

end Generic

section Tree

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [NormedSpace ℝ V] in
theorem PG_zt {g : Field (Torus L) (Lie N) → V} {C : ℝ} {k : ℕ} (hC : 0 ≤ C)
    (hb : ∀ A : Field (Torus L) (Lie N), (∀ e, inTreeT b e → A e = 0) → ‖g A‖ ≤ C * (1 + ‖A‖) ^ k) :
    PG (fun A => g (zeroTree b A)) :=
  ⟨C, k, fun A => (hb _ ((@Lib.Graphs.zeroTree_apply_of_tree _ _ _ A))).trans
    (mul_le_mul_of_nonneg_left (by gcongr; exact Lib.Taylor.norm_zeroTree_le A) hC)⟩

theorem fderiv_zt {g : Field (Torus L) (Lie N) → V} (hd : Differentiable ℝ (fun A => g (zeroTree b A)))
    (A : Field (Torus L) (Lie N)) :
    fderiv ℝ (fun A => g (zeroTree b A)) A =
      (fderiv ℝ (fun A => g (zeroTree b A)) (zeroTree b A)).comp (Lib.Taylor.ztCLM N b L) := by
  have h1 := (hd (Lib.Taylor.ztCLM N b L A)).hasFDerivAt.comp A (Lib.Taylor.ztCLM N b L).hasFDerivAt
  rw [Lib.Taylor.ztCLM_apply] at h1
  have h3 : (fun A => g (zeroTree b A)) ∘ (Lib.Taylor.ztCLM N b L) = fun A => g (zeroTree b A) :=
    funext fun A => by
      show g (zeroTree b (Lib.Taylor.ztCLM N b L A)) = _
      rw [Lib.Taylor.ztCLM_apply, Lib.Graphs.zeroTree_eq_self ((@Lib.Graphs.zeroTree_apply_of_tree _ _ _ A))]
  rw [h3] at h1
  exact h1.fderiv

theorem norm_ztCLM_le : ‖Lib.Taylor.ztCLM N b L‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A => by
    rw [one_mul, Lib.Taylor.ztCLM_apply]; exact Lib.Taylor.norm_zeroTree_le A

theorem PG_fderiv_zt {g : Field (Torus L) (Lie N) → V}
    (hd : Differentiable ℝ (fun A => g (zeroTree b A))) {C : ℝ} {k : ℕ} (hC : 0 ≤ C)
    (hb : ∀ A : Field (Torus L) (Lie N), (∀ e, inTreeT b e → A e = 0) →
      ‖fderiv ℝ (fun A => g (zeroTree b A)) A‖ ≤ C * (1 + ‖A‖) ^ k) :
    PG (fderiv ℝ (fun A => g (zeroTree b A))) := by
  refine ⟨C, k, fun A => ?_⟩
  rw [fderiv_zt hd A]
  calc ‖(fderiv ℝ (fun A => g (zeroTree b A)) (zeroTree b A)).comp (Lib.Taylor.ztCLM N b L)‖
      ≤ ‖fderiv ℝ (fun A => g (zeroTree b A)) (zeroTree b A)‖ * ‖Lib.Taylor.ztCLM N b L‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖fderiv ℝ (fun A => g (zeroTree b A)) (zeroTree b A)‖ * 1 :=
        mul_le_mul_of_nonneg_left norm_ztCLM_le (ContinuousLinearMap.opNorm_nonneg _)
    _ ≤ C * (1 + ‖zeroTree b A‖) ^ k := by rw [mul_one]; exact hb _ ((@Lib.Graphs.zeroTree_apply_of_tree _ _ _ A))
    _ ≤ C * (1 + ‖A‖) ^ k := mul_le_mul_of_nonneg_left (by gcongr; exact Lib.Taylor.norm_zeroTree_le A) hC

/-- The derivative along `Y ↦ A + 1_e Y` at a field which vanishes on `𝒯`. -/
theorem hasFDerivAt_line {g : Field (Torus L) (Lie N) → V}
    (hd : Differentiable ℝ (fun A => g (zeroTree b A))) {A : Field (Torus L) (Lie N)}
    (hA : ∀ e, inTreeT b e → A e = 0) {e : Link (Torus L)} (he : ¬ inTreeT b e) :
    HasFDerivAt (fun Y : Lie N => g (A + atLink e Y))
      ((fderiv ℝ (fun A => g (zeroTree b A)) A).comp (Lib.Taylor.alink N L e)) 0 := by
  have h1 : HasFDerivAt (fun Y => A + Lib.Taylor.alink N L e Y) (Lib.Taylor.alink N L e) 0 :=
    (Lib.Taylor.alink N L e).hasFDerivAt.const_add A
  have h2 : HasFDerivAt (fun A => g (zeroTree b A)) (fderiv ℝ (fun A => g (zeroTree b A)) A)
      (A + Lib.Taylor.alink N L e 0) := by
    rw [map_zero, add_zero]; exact (hd A).hasFDerivAt
  refine (h2.comp (0 : Lie N) h1).congr_of_eventuallyEq (Filter.Eventually.of_forall fun Y => ?_)
  show g (A + atLink e Y) = g (zeroTree b (A + Lib.Taylor.alink N L e Y))
  rw [Lib.Taylor.alink_apply, Lib.Graphs.zeroTree_eq_self (Lib.Taylor.tree_add_atLink hA he Y)]

end Tree

/-- `Σ_α (Σ_{e'} m_{e'}⟨u_{e'}, t_α⟩) g⟨v, t_α⟩ = g Σ_{e'} m_{e'}⟨u_{e'}, v⟩`. -/
theorem sum_score_mul {ι : Type} [Fintype ι] (g : ℝ) (m : ι → ℝ) (u : ι → Lie N) (v : Lie N) :
    ∑ α, (∑ e', m e' * inner ℝ (u e') (lieBasis N α)) * (g * inner ℝ v (lieBasis N α)) =
      g * ∑ e', m e' * inner ℝ (u e') v := by
  calc ∑ α, (∑ e', m e' * inner ℝ (u e') (lieBasis N α)) * (g * inner ℝ v (lieBasis N α))
      = ∑ α, ∑ e', g * (m e' * (inner ℝ (u e') (lieBasis N α) * inner ℝ (lieBasis N α) v)) := by
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun e' _ => ?_
        rw [real_inner_comm v]; ring
    _ = ∑ e', g * (m e' * ∑ α, inner ℝ (u e') (lieBasis N α) * inner ℝ (lieBasis N α) v) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e' _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
    _ = g * ∑ e', m e' * inner ℝ (u e') v := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e' _ => ?_
        rw [OrthonormalBasis.sum_inner_mul_inner]

variable {X : Field (Torus L) (Lie N) → Field (Torus L) (Lie N)} {G : Field (Torus L) (Lie N) → ℝ}

/-- The product rule for `Φ = G⟨𝖷_e, t⟩` in the direction `1_{e'} t'` at a field which vanishes on `𝒯`. -/
theorem inner_coordGrad_mul' (hX : Differentiable ℝ (fun A => X (zeroTree b A)))
    (hG : Differentiable ℝ (fun A => G (zeroTree b A))) {A : Field (Torus L) (Lie N)}
    (hA : ∀ e, inTreeT b e → A e = 0) (e : Link (Torus L)) {e' : Link (Torus L)} (he' : ¬ inTreeT b e')
    (t t' : Lie N) :
    inner ℝ (coordGrad (fun A => G A * inner ℝ (X A e) t) A e') t' =
      G A * inner ℝ t (fderiv ℝ (fun Y : Lie N => X (A + atLink e' Y) e) 0 t') +
        inner ℝ (X A e) t * inner ℝ (coordGrad G A e') t' := by
  have hc : DifferentiableAt ℝ (fun Y : Lie N => G (A + atLink e' Y)) 0 :=
    (hasFDerivAt_line hG hA he').differentiableAt
  have hdX : DifferentiableAt ℝ (fun Y : Lie N => X (A + atLink e' Y) e) 0 := by
    have := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Link (Torus L) => Lie N) e).hasFDerivAt.comp
      (0 : Lie N) (hasFDerivAt_line hX hA he')).differentiableAt
    exact this
  have hin : HasFDerivAt (fun Y : Lie N => inner ℝ (X (A + atLink e' Y) e) t)
      ((innerSL ℝ t).comp (fderiv ℝ (fun Y : Lie N => X (A + atLink e' Y) e) 0)) 0 := by
    have h := (innerSL ℝ t).hasFDerivAt.comp (0 : Lie N) hdX.hasFDerivAt
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun Y => ?_)
    show inner ℝ (X (A + atLink e' Y) e) t = innerSL ℝ t (X (A + atLink e' Y) e)
    rw [innerSL_apply_apply, real_inner_comm]
  have hΦ := hc.hasFDerivAt.mul hin
  have h0 : A + atLink e' (0 : Lie N) = A := by simp [atLink]
  rw [inner_coordGrad, inner_coordGrad]
  have hfun : (fun Y : Lie N => (fun A => G A * inner ℝ (X A e) t) (A + atLink e' Y)) =
      (fun Y : Lie N => G (A + atLink e' Y)) * fun Y : Lie N => inner ℝ (X (A + atLink e' Y) e) t := rfl
  rw [hfun, hΦ.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, smul_eq_mul, h0]

/-- The product rule for `Φ = G⟨𝖷_e, t⟩` at a field which vanishes on `𝒯`. -/
theorem inner_coordGrad_mul (hX : Differentiable ℝ (fun A => X (zeroTree b A)))
    (hG : Differentiable ℝ (fun A => G (zeroTree b A))) {A : Field (Torus L) (Lie N)}
    (hA : ∀ e, inTreeT b e → A e = 0) {e : Link (Torus L)} (he : ¬ inTreeT b e) (t : Lie N) :
    inner ℝ (coordGrad (fun A => G A * inner ℝ (X A e) t) A e) t =
      G A * inner ℝ t (fderiv ℝ (fun Y : Lie N => X (A + atLink e Y) e) 0 t) +
        inner ℝ (X A e) t * inner ℝ (coordGrad G A e) t :=
  inner_coordGrad_mul' hX hG hA e he t t

end YMFlow.M2.Proofs.GaussEquation
