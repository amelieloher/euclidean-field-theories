module

public import SigmaModel.Proofs.Exp.IntegralBase.FactorJets

/-! Finite output readout of SelectionIntegralBase, L1487–L1491. -/

public section

namespace SigmaModel.IntegralBase

open Classical in
@[expose] noncomputable def freezeConfig {G : Type} {n : ℕ} (B : Finset G)
    (base V : Config G n) : Config G n :=
  fun y => if y ∈ B then V y else base y

theorem freeze_agrees {G : Type} {n : ℕ} (B : Finset G) (base V : Config G n) :
    ∀ y ∈ B, freezeConfig B base V y = V y := by
  classical
  intro y hy
  simp [freezeConfig,hy]

theorem measurable_freeze {G : Type} {n : ℕ} (B : Finset G) (base : Config G n) :
    Measurable (freezeConfig B base) := by
  classical
  apply Measurable.of_eval
  intro y
  by_cases hy : y ∈ B
  · simpa [freezeConfig,hy] using (measurable_pi_apply y : Measurable
      (fun V : Config G n => V y))
  · simp [freezeConfig,hy]

open Classical in
@[expose] noncomputable def freezeDirections {G : Type} {n j : ℕ} (B : Finset G)
    (A : Fin j → G → Skew n) : Fin j → G → Skew n :=
  fun i y => if y ∈ B then A i y else 0

theorem freeze_rotate {G : Type} {n j : ℕ} (B : Finset G) (base V : Config G n)
    (A : Fin j → G → Skew n) (z : Fin j → ℝ) :
    freezeConfig B base (rotateSpins A z V) =
      rotateSpins (freezeDirections B A) z (freezeConfig B base V) := by
  classical
  funext y
  by_cases hy : y ∈ B
  · simp [freezeConfig,freezeDirections,hy,rotateSpins]
  · simp [freezeConfig,freezeDirections,hy,rotateSpins,skewRot]

theorem freeze_unit {G : Type} {n j : ℕ} (B : Finset G) (A : Fin j → G → Skew n)
    {u : ℝ} (hu : 0 ≤ u)
    (hA : ∀ i y v, ‖Matrix.toEuclideanLin (A i y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
        u * ‖v‖) :
    ∀ i y v, ‖Matrix.toEuclideanLin (freezeDirections B A i y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
      u * ‖v‖ := by
  classical
  intro i y v
  by_cases hy : y ∈ B
  · simpa [freezeDirections,hy] using hA i y v
  · simp [freezeDirections,hy,mul_nonneg hu]

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')

theorem diff_output_congr (B : Finset G') (V W : Config G' n)
    (h : ∀ y ∈ B, W y = V y) (f : EdgeOf G') (hf : f ∈ X.T'.bondsIn B) :
    X.T'.diff W f = X.T'.diff V f := by
  classical
  simp only [Periods.bondsIn,Finset.mem_filter,Finset.mem_product,Finset.mem_univ,
    and_true] at hf
  simp [Periods.diff,h _ hf.1,h _ hf.2]

theorem graph_on_support (C : Finset (StepLabel G G')) (f : EdgeOf G')
    (hf : f ∈ X.selections.graph X.T' C) :
    f ∈ X.T'.bondsIn (X.selections.support C) := by
  classical
  obtain ⟨l,hl,hf⟩ := Finset.mem_biUnion.mp hf
  simp only [Periods.bondsIn,Finset.mem_filter,Finset.mem_product,Finset.mem_univ,
    and_true] at hf ⊢
  exact ⟨Finset.mem_biUnion.mpr ⟨l,hl,hf.1⟩,Finset.mem_biUnion.mpr ⟨l,hl,hf.2⟩⟩

theorem freeze_graph_diff (C : Finset (StepLabel G G')) (base V : Config G' n)
    (f : EdgeOf G') (hf : f ∈ X.selections.graph X.T' C) :
    X.T'.diff (freezeConfig (X.selections.support C) base V) f = X.T'.diff V f :=
  diff_output_congr X _ _ _ (freeze_agrees _ _ _) f (graph_on_support X C f hf)

theorem freeze_good (C : Finset (StepLabel G G')) (base V : Config G' n)
    (h : X.GoodOutput C V) :
    X.GoodOutput C (freezeConfig (X.selections.support C) base V) := by
  classical
  intro l hl f hf hm
  rw [freeze_graph_diff X C base V f (Finset.mem_biUnion.mpr ⟨l,hl,hf⟩)]
  exact h l hl f hf hm

end SigmaModel.IntegralBase

