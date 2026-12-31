module

public import SigmaModel.Statements.Mob.Residual
public import SigmaModel.Proofs.FormCalc.Cost.Box
public import SigmaModel.Proofs.Bg.Forms.Penalty.ConstantSpeed
public import SigmaModel.Proofs.Bg.Oper.Residual.Variational

/-!
# Residual square identity at finite and infinite radii
L5353–L5367, for the conditional rotation cost.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.MobResidualProof

open FormCalc Bg

/-- The squared distance to a closed graph projection for a horizontal test. -/
theorem graph_gap {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (G : Submodule ℝ (WithLp 2 (E × F))) [G.HasOrthogonalProjection]
    (U V : E) (hV : WithLp.toLp 2 (V, (0 : F)) ∈ G) :
    ‖(minPair G U).fst - V‖ ^ 2 + ‖(minPair G U).snd‖ ^ 2 =
      ‖minPair G U‖ ^ 2 - 2 * ⟪U, V⟫_ℝ + ‖V‖ ^ 2 := by
  have ho := G.starProjection_inner_eq_zero (WithLp.toLp 2 (U, 0)) _ hV
  rw [WithLp.prod_inner_apply] at ho
  change ⟪U - (minPair G U).fst, V⟫_ℝ + ⟪0 - (minPair G U).snd, 0⟫_ℝ = 0 at ho
  rw [inner_zero_right, add_zero, inner_sub_left, sub_eq_zero] at ho
  rw [norm_sub_sq_real, ← ho, WithLp.prod_norm_sq_eq_of_L2]
  ring

/-- The horizontal test is orthogonal to the adjoint range. -/
theorem horizontal_mem {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (G : Submodule ℝ (WithLp 2 (E × F))) [G.HasOrthogonalProjection] (V : E) :
    V ∈ (Gᗮ.map (WithLp.fstL 2 ℝ E F).toLinearMap)ᗮ ↔
      WithLp.toLp 2 (V, (0 : F)) ∈ G := by
  conv_rhs => rw [← G.orthogonal_orthogonal]
  simp only [Submodule.mem_orthogonal', Submodule.mem_map]
  constructor
  · intro h W hW
    rw [WithLp.prod_inner_apply]
    change ⟪V, W.fst⟫_ℝ + ⟪(0 : F), W.snd⟫_ℝ = 0
    rw [inner_zero_left, add_zero]
    exact h W.fst ⟨W, hW, rfl⟩
  · intro h Z hZ
    obtain ⟨W, hW, rfl⟩ := hZ
    have he := h W hW
    rw [WithLp.prod_inner_apply] at he
    simpa using he

/-- The zero-penalty graph cost is the squared norm of the horizontal projection. -/
theorem zero_gap {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace E] [CompleteSpace F]
    (G : Submodule ℝ (WithLp 2 (E × F))) (hG : IsClosed (G : Set (WithLp 2 (E × F))))
    (U V : E) (hV : WithLp.toLp 2 (V, (0 : F)) ∈ G) :
    let K := (Gᗮ.map (WithLp.fstL 2 ℝ E F).toLinearMap)ᗮ
    letI : CompleteSpace K := (Submodule.isClosed_orthogonal _).completeSpace_coe
    ‖K.starProjection U - V‖ ^ 2 =
      HilbertResidual.cost G 0 U - 2 * ⟪U, V⟫_ℝ + ‖V‖ ^ 2 := by
  let : CompleteSpace G := hG.completeSpace_coe
  intro K
  have hmem (W : E) := horizontal_mem G W
  obtain ⟨Y, ⟨hY, horth, hcost⟩, _⟩ :=
    ResidualZeroProjection.proof ℝ E F G hG U
  have he : K.starProjection U = Y :=
    Submodule.eq_starProjection_of_mem_of_inner_eq_zero (K := K)
      ((hmem Y).mpr hY) (fun W hW => horth W ((hmem W).mp hW))
  rw [he, norm_sub_sq_real, hcost]
  have hh := horth V hV
  rw [inner_sub_left, sub_eq_zero] at hh
  rw [hh]

theorem rotation_box_class {R n : ℕ} (β : ℝ) (Q : Finset (Site R R))
    (η : Config (Site R R) n) (A : Matrix (Fin n) (Fin n) ℝ) :
    boxCls β Q (rotArr (𝕜 := ℝ) (fun _ => 1) (fun _ => A)) η =
      oneCls ℝ (condLaw β Q η) (rotField A) := by
  unfold boxCls oneCls
  congr 1
  funext q I
  simp only [boxArr, rotArr, oneArr, rotField, one_mul]
  rw [glue_of_mem q η (I 0).1.property]

theorem residual_gap {R n : ℕ} (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (Q : Finset (Site R R)) (hQ : Q.Nonempty)
    (η : Config (Site R R) n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.transpose = -A) (h : Option ℝ) (hh : ∀ r, h = some r → 0 < r)
    (V : FormSp ℝ (condLaw β Q η) 1)
    (hV : WithLp.toLp 2 (V, 0) ∈ extGraph ℝ (condLaw β Q η) (fun _ => 1) 1) :
    let U := boxCls β Q (rotArr (𝕜 := ℝ) (fun _ => 1) (fun _ => A)) η
    let Y := mobResidualPair β Q η A h
    let w := h.elim 0 (fun r => β / r ^ 2)
    ‖Y.fst - V‖ ^ 2 + ‖Y.snd‖ ^ 2 =
      (Q.card : ℝ) * rotCost (condLaw β Q η) w A - 2 * ⟪U, V⟫_ℝ + ‖V‖ ^ 2 := by
  let ν := condLaw β Q η
  let : IsProbabilityMeasure ν := isProbabilityMeasure_condLaw hn β Q η
  intro U Y w
  cases h with
  | some r =>
    have hr := hh r rfl
    have hs : r / √β ≠ 0 := div_ne_zero hr.ne' (Real.sqrt_pos.2 hβ).ne'
    have hmem := (Penalty.constSpeed_mem_iff (r / √β) hs V 0).mp hV
    simp only [smul_zero] at hmem
    have he := graph_gap (extGraph ℝ ν (fun _ => r / √β) 1) U V hmem
    have hc := (BoxCost.proof n R R hn β r hβ hr Q hQ η A hA).2.1
    change (Q.card : ℝ) * rotCost ν (β / r ^ 2) A =
      ‖minPair (extGraph ℝ ν (fun _ => r / √β) 1) U‖ ^ 2 at hc
    change _ = (Q.card : ℝ) * rotCost ν (β / r ^ 2) A - 2 * ⟪U, V⟫_ℝ + ‖V‖ ^ 2
    rw [hc]
    exact he
  | none =>
    let G := extGraph ℝ ν (fun _ => 1) 1
    have hc := ((LinkCosts.proof Q n ν (by simpa using hQ.card_pos)).1 A hA).2 0 le_rfl
    rw [← rotation_box_class β Q η A, Fintype.card_coe] at hc
    change (Q.card : ℝ) * rotCost ν 0 A = HilbertResidual.cost G 0 U at hc
    change _ = (Q.card : ℝ) * rotCost ν 0 A - 2 * ⟪U, V⟫_ℝ + ‖V‖ ^ 2
    rw [hc]
    have he := zero_gap G (Submodule.isClosed_topologicalClosure _) U V hV
    let K := (Gᗮ.map (WithLp.fstL 2 ℝ _ _).toLinearMap)ᗮ
    let : CompleteSpace K := (Submodule.isClosed_orthogonal _).completeSpace_coe
    let : K.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace K
    change ‖K.starProjection U - V‖ ^ 2 + ‖(0 : FormSp ℝ ν 2)‖ ^ 2 = _
    rwa [norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero]

end SigmaModel.MobResidualProof
