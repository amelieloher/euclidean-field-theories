module

public import YMFlow.M2.Proofs.Polynomials.Gauss
public import YMFlow.M2.Proofs.Polynomials.Avg

/-!
# Polynomials, helper: the argument of the norm in (e.polynomials) is Borel

`B ↦ E[g(JB+Z,B)]` is Borel for `g` continuous in the pair of fields (a parametric integral of a jointly
continuous function). The formal averages `⟨f⟩_j` with the vertices `Y_j` of the data are those with the
polynomial vertices of x.vertices `PartTorus` (they agree almost surely, the Gaussian field and `J^ΛB` vanishing on
`𝒯`), which are continuous; so `B ↦ ⟨f⟩_j(B)` is Borel. With `V ↦ B(V)` and `V ↦ ⟨f⟩(V)` Borel (`Avg`), the
argument of the norm is Borel.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.Polynomials

open MeasureTheory ProbabilityTheory YMFlow
open scoped ENNReal

variable {N : ℕ}

section Generic

variable {Lc Lf : ℕ+}

theorem continuous_applyJT (J : Link (Torus Lf) → Link (Torus Lc) → ℝ) :
    Continuous (fun B : Field (Torus Lc) (Lie N) => applyJT J B) := by
  unfold applyJT
  exact continuous_pi fun e => continuous_finsetSum _ fun f _ => (continuous_apply f).const_smul (J e f)

/-- `B ↦ E[g(JB+Z,B)]` is Borel for `g` jointly continuous. -/
theorem measurable_gaussExp_param (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ)
    (J : Link (Torus Lf) → Link (Torus Lc) → ℝ)
    (g : Field (Torus Lf) (Lie N) → Field (Torus Lc) (Lie N) → ℝ)
    (hg : Continuous (fun p : Field (Torus Lf) (Lie N) × Field (Torus Lc) (Lie N) => g p.1 p.2)) :
    Measurable (fun B => gaussExpT (N := N) Γ (fun Z => g (applyJT J B + Z) B)) := by
  unfold gaussExpT
  have hc : Continuous (Function.uncurry fun (B : Field (Torus Lc) (Lie N))
      (x : EuclideanSpace ℝ (Link (Torus Lf) × LieIdx N)) => g (applyJT J B + fieldOfCoord x) B) :=
    hg.comp (f := fun p : Field (Torus Lc) (Lie N) × EuclideanSpace ℝ (Link (Torus Lf) × LieIdx N) =>
      (applyJT J p.1 + fieldOfCoord p.2, p.1))
      ((((continuous_applyJT J).comp continuous_fst).add (YMFlow.Lib.Gaussian.continuous_fieldOfCoord.comp continuous_snd)).prodMk
        continuous_fst)
  exact (hc.stronglyMeasurable.integral_prod_right
    (ν := multivariateGaussian 0 (covMatT (N := N) Γ))).measurable

theorem continuous_polyEvalT {X α : Type} [Fintype X] [TopologicalSpace α]
    (P : (d : ℕ) → (Fin d → X × LieIdx N) → ℝ) (D : ℕ) {V : α → X → Lie N}
    (hV : ∀ x, Continuous fun a => V a x) : Continuous fun a => polyEvalT P D (V a) := by
  unfold polyEvalT kernEvalT
  exact continuous_finsetSum _ fun d _ => continuous_finsetSum _ fun s _ =>
    continuous_const.mul (continuous_finsetProd _ fun i _ => continuous_const.inner (hV _))

variable (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ) (J : Link (Torus Lf) → Link (Torus Lc) → ℝ)

theorem formalNum_congr {Y Y' : ℕ → Field (Torus Lf) (Lie N) → Field (Torus Lc) (Lie N) → ℝ}
    (g : Field (Torus Lf) (Lie N) → Field (Torus Lc) (Lie N) → ℝ) (k : ℕ) (B : Field (Torus Lc) (Lie N))
    (hae : ∀ᵐ x ∂multivariateGaussian 0 (covMatT (N := N) Γ),
      ∀ j, 1 ≤ j → Y j (applyJT J B + fieldOfCoord x) B = Y' j (applyJT J B + fieldOfCoord x) B) :
    formalNum Γ J Y g k B = formalNum Γ J Y' g k B := by
  unfold formalNum
  refine Finset.sum_congr rfl fun v _ => ?_
  congr 1
  unfold sumCompositions
  refine Finset.sum_congr rfl fun js _ => ?_
  split_ifs with h
  · unfold gaussExpT
    refine integral_congr_ae ?_
    filter_upwards [hae] with x hx
    congr 1
    exact Finset.prod_congr rfl fun i _ => hx _ (h.1 i)
  · rfl

theorem formalAvgT_congr {Y Y' : ℕ → Field (Torus Lf) (Lie N) → Field (Torus Lc) (Lie N) → ℝ}
    (f : Field (Torus Lf) (Lie N) → Field (Torus Lc) (Lie N) → ℝ) (B : Field (Torus Lc) (Lie N))
    (hae : ∀ᵐ x ∂multivariateGaussian 0 (covMatT (N := N) Γ),
      ∀ j, 1 ≤ j → Y j (applyJT J B + fieldOfCoord x) B = Y' j (applyJT J B + fieldOfCoord x) B)
    (j : ℕ) : formalAvgT Γ J Y f j B = formalAvgT Γ J Y' f j B := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rw [formalAvgT, formalAvgT]
    beta_reduce
    rw [formalNum_congr Γ J f j B hae]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [formalNum_congr Γ J _ _ B hae, ih i i.2]

theorem measurable_formalNum {Y : ℕ → Field (Torus Lf) (Lie N) → Field (Torus Lc) (Lie N) → ℝ}
    (hY : ∀ j, Continuous (fun p : Field (Torus Lf) (Lie N) × Field (Torus Lc) (Lie N) => Y j p.1 p.2))
    {g : Field (Torus Lf) (Lie N) → Field (Torus Lc) (Lie N) → ℝ}
    (hg : Continuous (fun p : Field (Torus Lf) (Lie N) × Field (Torus Lc) (Lie N) => g p.1 p.2)) (k : ℕ) :
    Measurable (fun B => formalNum Γ J Y g k B) := by
  unfold formalNum sumCompositions
  refine Finset.measurable_sum _ fun v _ => measurable_const.mul (Finset.measurable_sum _ fun js _ => ?_)
  by_cases h : (∀ i, 1 ≤ (js i : ℕ)) ∧ ∑ i, (js i : ℕ) = k
  · simp only [if_pos h]
    exact measurable_gaussExp_param Γ J (fun A B => g A B * ∏ i, Y (js i : ℕ) A B)
      (hg.mul (continuous_finsetProd _ fun i _ => hY _))
  · simp only [if_neg h]
    exact measurable_const

theorem measurable_formalAvgT {Y : ℕ → Field (Torus Lf) (Lie N) → Field (Torus Lc) (Lie N) → ℝ}
    (hY : ∀ j, Continuous (fun p : Field (Torus Lf) (Lie N) × Field (Torus Lc) (Lie N) => Y j p.1 p.2))
    {f : Field (Torus Lf) (Lie N) → Field (Torus Lc) (Lie N) → ℝ}
    (hf : Continuous (fun p : Field (Torus Lf) (Lie N) × Field (Torus Lc) (Lie N) => f p.1 p.2)) (j : ℕ) :
    Measurable (fun B => formalAvgT Γ J Y f j B) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    have he : (fun B => formalAvgT Γ J Y f j B) = fun B => formalNum Γ J Y f j B -
        ∑ i : Fin j, formalNum Γ J Y (fun _ _ => 1) (j - i) B * formalAvgT Γ J Y f i B := by
      funext B
      rw [formalAvgT]
    rw [he]
    exact (measurable_formalNum Γ J hY hf j).sub (Finset.measurable_sum _ fun i _ =>
      (measurable_formalNum Γ J hY continuous_const _).mul (ih i i.2))

end Generic

/-! ## The argument of the norm -/

variable {ε : ℝ} {K : Construction N ε} {c : ℝ} {Cj : ℕ → ℝ} {q : ℕ} {u CW : ℝ} {CR : ℝ → ℝ → ℝ}

/-- The vertices of x.vertices `PartTorus` as continuous functions. -/
theorem continuous_seedVertex (H : HaarChart N) {Lc Lf : ℕ+} (W : Fin (q + 1) → LocalAction N c Cj) (j : ℕ) :
    Continuous (fun p : Field (Torus Lf) (Lie N) × Field (Torus Lc) (Lie N) =>
      polyEvalT (seedT K H q (actionForms W) Lc Lf j) (j + 2) (Sum.elim (fun x : FreeT K.b Lf => p.1 x.1) p.2)) := by
  refine continuous_polyEvalT _ _ fun x => ?_
  rcases x with x | x
  · exact (continuous_apply x.1).comp continuous_fst
  · exact (continuous_apply x).comp continuous_snd

/-- **`B ↦ ⟨f⟩_j(B)` is Borel** for the vertices of the data. -/
theorem measurable_formalAvg_data (hGE : M2.GaussEquation.Stmt N ε K) (hV : M2.Vertices.Stmt N ε K)
    (H : HaarChart N) {W : (F : Flow K) → (m : ℕ) → F.Def m → Fin (q + 1) → LocalAction N c Cj}
    (hW : M2.OneStepDataWith K q W u CW CR) (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1))
    (f : MvPolynomial (LocalVar K.b (F.side (m + 1)) (F.side m) N) ℝ) (j : ℕ) :
    Measurable (fun B => formalAvgT (torusGamma K (W F m hm1.prev 0) (F.side (m + 1)) (F.side m))
      (jmapT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel)
      (fun j => torusYj K (W F m hm1.prev) H j) (localEval f) j B) := by
  have he : (fun B => formalAvgT (torusGamma K (W F m hm1.prev 0) (F.side (m + 1)) (F.side m))
      (jmapT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel)
      (fun j => torusYj K (W F m hm1.prev) H j) (localEval f) j B) = fun B =>
      formalAvgT (torusGamma K (W F m hm1.prev 0) (F.side (m + 1)) (F.side m))
        (jmapT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel)
        (fun j A B => polyEvalT (seedT K H q (actionForms (W F m hm1.prev)) (F.side (m + 1)) (F.side m) j) (j + 2)
          (Sum.elim (fun x : FreeT K.b (F.side m) => A x.1) B)) (localEval f) j B := by
    funext B
    refine formalAvgT_congr _ _ _ B ?_ j
    filter_upwards [ae_arg_tree F m (covPSDT_data hGE hW F m hm1) B] with x hx i hi
    exact hV.2.2.2.1 c Cj q (W F m hm1.prev) H (F.side (m + 1)) (F.side m) (F.side_succ hm1) i hi _ B hx
  rw [he]
  exact measurable_formalAvgT _ _ (fun i => continuous_seedVertex H _ i) (YMFlow.Lib.SUChart.continuous_localEval f) j

/-- **The argument of the norm in (e.polynomials) is Borel.** -/
theorem measurable_Phi (hGE : M2.GaussEquation.Stmt N ε K) (hV : M2.Vertices.Stmt N ε K)
    (hR : M2.Remainder.Stmt N ε K) (H : HaarChart N) {c₁ : ℝ} (hL : LogRadius N c₁) {χ₀ : ℝ → ℝ}
    (hχ : CutoffSpec χ₀) {D : ℝ} {W : (F : Flow K) → (m : ℕ) → F.Def m → Fin (q + 1) → LocalAction N c Cj}
    (hW : M2.OneStepDataWith K q W u CW CR) (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1))
    (S : EventSetting F m hm1 c₁ χ₀ D) (f : MvPolynomial (LocalVar K.b (F.side (m + 1)) (F.side m) N) ℝ)
    (n : ℕ) :
    Measurable (fun V => S.avg (localEval f) V -
      ∑ j ∈ Finset.range (n + 1), S.s ^ j * formalAvgT (torusGamma K (W F m hm1.prev 0) (F.side (m + 1)) (F.side m))
        (jmapT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel)
        (fun j => torusYj K (W F m hm1.prev) H j) (localEval f) j (S.Bfld V) +
      M2.gaussCovT (torusGamma K (W F m hm1.prev 0) (F.side (m + 1)) (F.side m))
        (fun Z => localEval f (applyJT (jmapT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel)
          (S.Bfld V) + Z) (S.Bfld V))
        (fun Z => remainderR F m hm1.prev (W F m hm1.prev)
          (applyJT (jmapT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel) (S.Bfld V) + Z))) := by
  have hB := YMFlow.Lib.Misc.measurable_Bfld hL S
  have hRc := continuous_remainderR hR F m hm1.prev (W F m hm1.prev)
  have hf := YMFlow.Lib.SUChart.continuous_localEval f
  have h1 : Measurable fun V => ∑ j ∈ Finset.range (n + 1), S.s ^ j *
      formalAvgT (torusGamma K (W F m hm1.prev 0) (F.side (m + 1)) (F.side m))
        (jmapT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel)
        (fun j => torusYj K (W F m hm1.prev) H j) (localEval f) j (S.Bfld V) :=
    Finset.measurable_sum _ fun j _ =>
      measurable_const.mul ((measurable_formalAvg_data hGE hV H hW F m hm1 f j).comp hB)
  have hRp : Continuous (fun p : Field (Torus (F.side m)) (Lie N) × Field (Torus (F.side (m + 1))) (Lie N) =>
      remainderR F m hm1.prev (W F m hm1.prev) p.1) := hRc.comp continuous_fst
  have h2 : Measurable fun V => M2.gaussCovT (torusGamma K (W F m hm1.prev 0) (F.side (m + 1)) (F.side m))
      (fun Z => localEval f (applyJT (jmapT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel)
        (S.Bfld V) + Z) (S.Bfld V))
      (fun Z => remainderR F m hm1.prev (W F m hm1.prev)
        (applyJT (jmapT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel) (S.Bfld V) + Z)) := by
    unfold M2.gaussCovT
    refine Measurable.sub ?_ (Measurable.mul ?_ ?_)
    · exact (measurable_gaussExp_param _ _
        (fun A B => localEval f A B * remainderR F m hm1.prev (W F m hm1.prev) A) (hf.mul hRp)).comp hB
    · exact (measurable_gaussExp_param _ _ (localEval f) hf).comp hB
    · exact (measurable_gaussExp_param _ _
        (fun A _ => remainderR F m hm1.prev (W F m hm1.prev) A) hRp).comp hB
  exact ((measurable_avg_localEval hL hχ S f).sub h1).add h2

end YMFlow.M2.Proofs.Polynomials
