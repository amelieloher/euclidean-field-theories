module

public import SigmaModel.Proofs.Bg.Forms.CostSmooth.Smooth
public import SigmaModel.Proofs.Bg.Forms.Links.SmoothGraph
public import SigmaModel.Proofs.Bg.Forms.Links.SmoothTests
public import SigmaModel.Proofs.Bg.Forms.Links.LinkFields
public import SigmaModel.Proofs.Bg.Oper.Residual.Operator
public import SigmaModel.Proofs.Bg.Oper.Residual.Variational

/-! The smooth dual formula for the rotation cost (L4730–L4735, L5869). -/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.Bg.CostSmooth

open FormCalc FormLinks

variable {ι : Type} [Fintype ι] {n : ℕ} (ν : Measure (Config ι n))

/-- The dual functional on a smooth one-form at positive penalty. -/
@[expose] noncomputable def costTrial (pen : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (a : SmoothForm ι n) : ℝ :=
  2 * (∫ q, ∑ x, inner ℝ (rotField A q x) (a.val q x) ∂ν) -
    oneFormSq ν a.val - pen⁻¹ * twoFormSq ν a.ext

private theorem trial_eq_dual [IsFiniteMeasure ν] (pen : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsOneForm ν (rotField A)) (a : SmoothForm ι n) :
    costTrial ν pen A a = HilbertResidual.dual (𝕜 := ℝ) pen (oneCls ℝ ν (rotField A))
      (smoothGraphPair ν (smoothOne a)) := by
  obtain ⟨hv, hd⟩ := smoothGraphPair_class (ν := ν) (smoothOne a)
  rw [smoothOne_val] at hv
  rw [smoothOne_ext] at hd
  unfold costTrial HilbertResidual.dual
  rw [one_pairing (one_isClass hA) hv, ← real_inner_self_eq_norm_sq
    (x := (smoothGraphPair ν (smoothOne a)).fst),
    ← real_inner_self_eq_norm_sq (x := (smoothGraphPair ν (smoothOne a)).snd)]
  rw [one_pairing hv hv, two_pairing hd hd]
  simp [oneFormSq, twoFormSq, pow_two]

/-- The supremum in the dual cost formula may be taken over smooth forms. -/
theorem costTrial_isLUB [IsFiniteMeasure ν] (hcard : 0 < Fintype.card ι) (pen : ℝ)
    (hp : 0 < pen) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A) :
    IsLUB (Set.range (costTrial ν pen A)) ((Fintype.card ι : ℝ) * rotCost ν pen A) := by
  obtain ⟨hU, he⟩ := (LinkCosts.proof ι n ν hcard).1 A hA
  rw [he pen hp.le]
  let G := extGraph ℝ ν (fun _ => 1) 1
  let U := oneCls ℝ ν (rotField A)
  obtain ⟨p, hres, _⟩ := ResidualUnique.proof ℝ _ _ G
    (Submodule.isClosed_topologicalClosure _) pen U hp
  have hs := (ResidualSquares.proof ℝ _ _ G pen U p.1 p.2 hp hres).1
  let f : WithLp 2 (FormSp ℝ ν 1 × FormSp ℝ ν 2) → ℝ :=
    HilbertResidual.dual (𝕜 := ℝ) pen U
  have hcont : Continuous f := by
    change Continuous (fun w : WithLp 2 (FormSp ℝ ν 1 × FormSp ℝ ν 2) =>
      2 * ⟪U, w.fst⟫_ℝ - ‖w.fst‖ ^ 2 - pen⁻¹ * ‖w.snd‖ ^ 2)
    fun_prop
  refine ⟨?_, ?_⟩
  · rintro _ ⟨a, rfl⟩
    rw [trial_eq_dual ν pen A hU]
    have hm : smoothGraphPair ν (smoothOne a) ∈ G := by
      change smoothGraphPair ν (smoothOne a) ∈ (G : Set _)
      change smoothGraphPair ν (smoothOne a) ∈ (extGraph ℝ ν (fun _ => 1) 1 : Set _)
      rw [extGraph_eq_closure]
      exact subset_closure (Set.mem_range_self _)
    have h := hs (smoothGraphPair ν (smoothOne a)) hm
    change HilbertResidual.dual (𝕜 := ℝ) pen U (smoothGraphPair ν (smoothOne a)) ≤
      HilbertResidual.cost G pen U
    apply sub_nonneg.mp
    rw [h]
    positivity
  · intro b hb
    let S := {P | f P ≤ b}
    have hclosed : IsClosed S := isClosed_le hcont continuous_const
    have hsub : (G : Set _) ⊆ S := by
      rw [extGraph_eq_closure]
      apply closure_minimal _ hclosed
      rintro _ ⟨a, rfl⟩
      obtain ⟨a', rfl⟩ := smoothOne_surjective a
      have h := hb (Set.mem_range_self a')
      rw [trial_eq_dual ν pen A hU] at h
      exact h
    have hm := hsub hres.mem
    change f (WithLp.toLp 2 (p.1, pen • p.2)) ≤ b at hm
    have h := hs _ hres.mem
    simp at h
    change HilbertResidual.cost G pen U - f (WithLp.toLp 2 (p.1, pen • p.2)) = 0 at h
    change HilbertResidual.cost G pen U ≤ b
    linarith

end SigmaModel.Bg.CostSmooth
