module

public import SigmaModel.Statements.Model.CostDual
import SigmaModel.Proofs.Bg.Forms.Penalty.LinkCosts
import SigmaModel.Proofs.Bg.Forms.Links.SmoothTests
import SigmaModel.Proofs.Bg.Forms.Links.SmoothGraph
import SigmaModel.Proofs.Bg.Forms.Links.LinkFields
import SigmaModel.Proofs.Bg.Forms.Links.LinkRelations
import SigmaModel.Proofs.Bg.Oper.Residual.Operator
import SigmaModel.Proofs.Bg.Oper.Residual.Variational

/-! Rotation cost attainment and smooth duality, L369–L379, L4730–L4747. -/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel
open Bg FormCalc Bg.FormLinks

namespace ModelForms

variable {ι : Type} [Fintype ι] {n : ℕ} {ν : Measure (Config ι n)} [IsFiniteMeasure ν]

private theorem smooth_dual_eq (U : Config ι n → ι → Amb n) (hU : IsOneForm ν U)
    (w : ℝ) (a : SmoothForm ι n) :
    HilbertResidual.dual (𝕜 := ℝ) w (oneCls ℝ ν U) (smoothGraphPair ν (smoothOne a)) =
      2 * (∫ q, ∑ x, ⟪U q x, a.val q x⟫_ℝ ∂ν) -
        oneFormSq ν a.val - w⁻¹ * twoFormSq ν a.ext := by
  obtain ⟨hv, he⟩ := smoothGraphPair_class (ν := ν) (smoothOne a)
  rw [smoothOne_val] at hv
  rw [smoothOne_ext] at he
  have h1 := one_pairing (one_isClass hU) hv
  have h2 := one_pairing hv hv
  have h3 := two_pairing he he
  rw [real_inner_self_eq_norm_sq] at h2 h3
  simp only [real_inner_self_eq_norm_sq] at h2
  simp only [← pow_two] at h3
  unfold HilbertResidual.dual
  change 2 * ⟪oneCls ℝ ν U, (smoothGraphPair ν (smoothOne a)).fst⟫_ℝ -
    ‖(smoothGraphPair ν (smoothOne a)).fst‖ ^ 2 -
    w⁻¹ * ‖(smoothGraphPair ν (smoothOne a)).snd‖ ^ 2 = _
  rw [h1, h2, h3]
  rfl

private theorem cost_dual (hcard : 0 < Fintype.card ι)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A) (w : ℝ) (hw : 0 < w) :
    (∃ V W, IsCodiff ν V W ∧
      (Fintype.card ι : ℝ) * rotCost ν w A =
        oneFormSq ν (fun q x => rotField A q x - W q x) + w * twoFormSq ν V) ∧
    IsLUB {c : ℝ | ∃ a : SmoothForm ι n,
      c = 2 * (∫ q, ∑ x, ⟪rotField A q x, a.val q x⟫_ℝ ∂ν) -
        oneFormSq ν a.val - w⁻¹ * twoFormSq ν a.ext}
      ((Fintype.card ι : ℝ) * rotCost ν w A) := by
  obtain ⟨hU, hcost⟩ := (LinkCosts.proof ι n ν hcard).1 A hA
  rw [hcost w hw.le]
  let G := extGraph ℝ ν (fun _ => 1) 1
  let U := oneCls ℝ ν (rotField A)
  obtain ⟨P, hP, _⟩ := ResidualUnique.proof ℝ _ _ G
    (Submodule.isClosed_topologicalClosure _) w U hw
  have hs := (ResidualSquares.proof ℝ _ _ G w U P.1 P.2 hw hP).1
  refine ⟨?_, ?_⟩
  · obtain ⟨W, hW, heW⟩ := (LinkFields.proof ι n ν).2.2.2.1 (U - P.1)
    obtain ⟨V, hV, heV⟩ := (LinkFields.proof ι n ν).2.2.2.2.1 P.2
    have hcd := ((LinkRelations.proof ι n ν).1 V W hV hW).2
      (by rw [← heW, ← heV]; exact hP.adj)
    have hsub : IsClass (U - oneCls ℝ ν W)
        (fun q => oneArr fun x i => (rotField A q x - W q x) i) :=
      class_sub (one_isClass hU) (one_isClass hW)
    have hnorm := one_pairing hsub hsub
    simp only [real_inner_self_eq_norm_sq] at hnorm
    change ‖U - oneCls ℝ ν W‖ ^ 2 = oneFormSq ν _ at hnorm
    refine ⟨V, W, hcd, ?_⟩
    rw [← hnorm, ← heW, sub_sub_cancel, ((LinkFields.proof ι n ν).2.1 V hV).2, ← heV]
    exact (ResidualValue.proof ℝ _ _ G w U P.1 P.2 hw hP).2.1
  · constructor
    · rintro c ⟨a, rfl⟩
      rw [← smooth_dual_eq _ hU w a]
      change HilbertResidual.dual (𝕜 := ℝ) w U _ ≤ HilbertResidual.cost G w U
      have ha : smoothGraphPair ν (smoothOne a) ∈ G := by
        change smoothGraphPair ν (smoothOne a) ∈
          (↑(extGraph ℝ ν (fun _ => 1) 1) : Set _)
        rw [extGraph_eq_closure ν 1]
        exact subset_closure (Set.mem_range_self _)
      have hh := hs _ ha
      have hn : 0 ≤ w⁻¹ * ‖(w : ℝ) • P.2 -
          (smoothGraphPair ν (smoothOne a)).snd‖ ^ 2 := by positivity
      apply sub_nonneg.mp
      rw [hh]
      positivity
    · intro c hc
      let S := {p : WithLp 2 (FormSp ℝ ν 1 × FormSp ℝ ν 2) |
        HilbertResidual.dual (𝕜 := ℝ) w U p ≤ c}
      have hclosed : IsClosed S := by
        apply isClosed_le _ continuous_const
        change Continuous (fun p : WithLp 2 (FormSp ℝ ν 1 × FormSp ℝ ν 2) =>
          2 * ⟪U, p.fst⟫_ℝ - ‖p.fst‖ ^ 2 - w⁻¹ * ‖p.snd‖ ^ 2)
        fun_prop
      have hsub : Set.range (smoothGraphPair ν (p := 1)) ⊆ S := by
        rintro p ⟨b, rfl⟩
        obtain ⟨a, rfl⟩ := smoothOne_surjective b
        exact hc ⟨a, smooth_dual_eq _ hU w a⟩
      have hp : WithLp.toLp 2 (P.1, w • P.2) ∈
          closure (Set.range (smoothGraphPair ν (p := 1))) := by
        rw [← extGraph_eq_closure ν 1]
        exact hP.mem
      have hmem := closure_minimal hsub hclosed hp
      have he := hs _ hP.mem
      simp at he
      change HilbertResidual.dual (𝕜 := ℝ) w U (WithLp.toLp 2 (P.1, w • P.2)) ≤ c at hmem
      change HilbertResidual.cost G w U ≤ c
      linarith

end ModelForms

theorem RotCostDual.proof : RotCostDual.Stmt := by
  intro n hn β hβ
  constructor
  · intro t w _ _ ht hw
    exact ModelForms.cost_dual
  · intro t w Q η
    let := isProbabilityMeasure_condLaw (by omega : 0 < n) β Q η
    exact ModelForms.cost_dual

end SigmaModel




