module

public import SigmaModel.Proofs.Bg.Forms.FibreFields.KernelPairing

/-! Measurable near-maximizers of the graph dual identity, L4733–L4735 and L4753. -/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped InnerProductSpace

namespace SigmaModel.Bg.FibreFields

open FormCalc

variable {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {n p : ℕ}
variable {X : Type} [MeasurableSpace X] (κ : Kernel X (Config ι n)) [IsSFiniteKernel κ]

private theorem dual_identity {E F : Type} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    (G : Submodule 𝕜 (WithLp 2 (E × F))) [G.HasOrthogonalProjection] (U : E)
    (Q : WithLp 2 (E × F)) (hQ : Q ∈ G) :
    2 * RCLike.re ⟪U, Q.fst⟫_𝕜 - ‖Q‖ ^ 2 = ‖minPair G U‖ ^ 2 - ‖minPair G U - Q‖ ^ 2 := by
  have h := G.starProjection_inner_eq_zero (WithLp.toLp 2 (U, 0)) Q hQ
  rw [inner_sub_left, sub_eq_zero] at h
  change ⟪WithLp.toLp 2 (U, (0 : F)), Q⟫_𝕜 = ⟪minPair G U, Q⟫_𝕜 at h
  rw [WithLp.prod_inner_apply] at h
  simp only [inner_zero_left, add_zero] at h
  change ⟪U, Q.fst⟫_𝕜 = ⟪minPair G U, Q⟫_𝕜 at h
  rw [norm_sub_sq (𝕜 := 𝕜), ← h]
  ring

private theorem measurable_test_dual (hκ : ∀ η, IsFiniteMeasure (κ η))
    (w : ι → ℝ) (W : X × Config ι n → Idx ι n p → 𝕜) (hW : Measurable W)
    (a : Smooth 𝕜 ι n p) :
    Measurable fun η => 2 * RCLike.re ⟪cls (κ η) (fun q => W (η, q)),
      (testPair (κ η) w a).fst⟫_𝕜 - ‖testPair (κ η) w a‖ ^ 2 := by
  have hc : ∀ η, IsClass (testPair (κ η) w a).fst a.val ∧
      IsClass (testPair (κ η) w a).snd (a.ext w) := fun η => by
    let _ := hκ η
    exact ⟨(testPair_class (κ η) w a).1, (testPair_class (κ η) w a).2.1⟩
  have ha : Measurable (fun z : X × Config ι n => a.val z.2) :=
    (SmoothFormClass.proof 𝕜 ι n p a w).2.1.measurable.comp measurable_snd
  have hd : Measurable (fun z : X × Config ι n => a.ext w z.2) := by
    rw [← Smooth.val_d]
    exact (SmoothFormClass.proof 𝕜 ι n (p + 1) (a.d w) w).2.1.measurable.comp measurable_snd
  have h₁ := measurable_norm_of_class κ _ _ ha (fun η => (hc η).1)
  have h₂ := measurable_norm_of_class κ _ _ hd (fun η => (hc η).2)
  have hi := measurable_inner_cls_of_class κ W _ hW ha _ (fun η => (hc η).1)
  simp_rw [WithLp.prod_norm_sq_eq_of_L2]
  exact (measurable_const.mul (RCLike.continuous_re.measurable.comp hi)).sub
    ((h₁.pow_const 2).add (h₂.pow_const 2))

private theorem sup_dual_eq {E F : Type} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    (G : Submodule 𝕜 (WithLp 2 (E × F))) [G.HasOrthogonalProjection] (U : E)
    (Q : ℕ → WithLp 2 (E × F)) (hQ : ∀ k, Q k ∈ G)
    (hd : (G : Set _) ⊆ closure (range Q)) :
    (⨆ k, (2 * RCLike.re ⟪U, (Q k).fst⟫_𝕜 - ‖Q k‖ ^ 2)) = ‖minPair G U‖ ^ 2 := by
  let f := fun k => 2 * RCLike.re ⟪U, (Q k).fst⟫_𝕜 - ‖Q k‖ ^ 2
  have hu : ∀ k, f k ≤ ‖minPair G U‖ ^ 2 := fun k => by
    dsimp [f]
    rw [dual_identity G U (Q k) (hQ k)]
    linarith [sq_nonneg ‖minPair G U - Q k‖]
  have hb : BddAbove (range f) := ⟨_, by rintro _ ⟨k, rfl⟩; exact hu k⟩
  refine le_antisymm (ciSup_le hu) ?_
  have hclosed : IsClosed {q : WithLp 2 (E × F) |
      ‖minPair G U‖ ^ 2 - ‖minPair G U - q‖ ^ 2 ≤ ⨆ k, f k} :=
    isClosed_le (by fun_prop) continuous_const
  have hmem : closure (range Q) ⊆ {q |
      ‖minPair G U‖ ^ 2 - ‖minPair G U - q‖ ^ 2 ≤ ⨆ k, f k} := by
    apply closure_minimal _ hclosed
    rintro _ ⟨k, rfl⟩
    exact (dual_identity G U (Q k) (hQ k)).symm.le.trans (le_ciSup hb k)
  have hP : minPair G U ∈ G := G.starProjection_apply_mem _
  have h := hmem (hd hP)
  change ‖minPair G U‖ ^ 2 - ‖minPair G U - minPair G U‖ ^ 2 ≤ ⨆ k, f k at h
  simpa [f] using h

/-- Selected smooth graph pairs have a uniform summable bound on their fibre errors. -/
theorem exists_approximants (hκ : ∀ η, IsFiniteMeasure (κ η))
    (w : ι → ℝ) (W : X × Config ι n → Idx ι n p → 𝕜) (hW : Measurable W) :
    ∃ (a : ℕ → Smooth 𝕜 ι n p) (s : ℕ → X → ℕ),
      (∀ j, Measurable (s j)) ∧ ∀ j η,
        ‖minPair (extGraph 𝕜 (κ η) w p) (cls (κ η) fun q => W (η, q)) -
          testPair (κ η) w (a (s j η))‖ ≤ (1 / 2 : ℝ) ^ j := by
  classical
  obtain ⟨a, ha⟩ := exists_common_core (𝕜 := 𝕜) (n := n) (p := p) w
  let U := fun η => cls (κ η) fun q => W (η, q)
  let P := fun η => minPair (extGraph 𝕜 (κ η) w p) (U η)
  let f := fun k η => 2 * RCLike.re ⟪U η, (testPair (κ η) w (a k)).fst⟫_𝕜 -
    ‖testPair (κ η) w (a k)‖ ^ 2
  have hf : ∀ k, Measurable (f k) := fun k => measurable_test_dual κ hκ w W hW (a k)
  have hQ : ∀ η k, testPair (κ η) w (a k) ∈ extGraph 𝕜 (κ η) w p := fun η k => by
    let _ := hκ η
    exact (testPair_class (κ η) w (a k)).2.2
  have hs η : (⨆ k, f k η) = ‖P η‖ ^ 2 := by
    let _ := hκ η
    exact sup_dual_eq _ _ _ (hQ η) (ha (κ η))
  have hb η : BddAbove (range fun k => f k η) := by
    refine ⟨‖P η‖ ^ 2, ?_⟩
    rintro _ ⟨k, rfl⟩
    have he : f k η = ‖P η‖ ^ 2 - ‖P η - testPair (κ η) w (a k)‖ ^ 2 :=
      dual_identity _ _ _ (hQ η k)
    change f k η ≤ ‖P η‖ ^ 2
    rw [he]
    linarith [sq_nonneg ‖P η - testPair (κ η) w (a k)‖]
  have hex (j : ℕ) (η : X) : ∃ k, (⨆ k, f k η) - ((1 / 2 : ℝ) ^ j) ^ 2 < f k η :=
    (lt_ciSup_iff (hb η)).1 (sub_lt_self _ (by positivity))
  refine ⟨a, fun j η => Nat.find (hex j η), ?_, ?_⟩
  · intro j
    exact measurable_find (hex j) (fun k => measurableSet_lt
      ((Measurable.iSup hf).sub measurable_const) (hf k))
  · intro j η
    let k := Nat.find (hex j η)
    have h : (⨆ l, f l η) - ((1 / 2 : ℝ) ^ j) ^ 2 < f k η := Nat.find_spec (hex j η)
    have he : f k η = ‖P η‖ ^ 2 - ‖P η - testPair (κ η) w (a k)‖ ^ 2 :=
      dual_identity _ _ _ (hQ η k)
    rw [hs η, he] at h
    change ‖P η - testPair (κ η) w (a k)‖ ≤ _
    nlinarith [norm_nonneg (P η - testPair (κ η) w (a k)),
      show 0 ≤ (1 / 2 : ℝ) ^ j by positivity]

end SigmaModel.Bg.FibreFields
