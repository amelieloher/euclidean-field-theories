module

public import SigmaModel.Proofs.Hist.JetLocalisation.SplitTupleBound
public import SigmaModel.Proofs.Hist.JetLocalisation.LabelIntegrable
public import SigmaModel.Proofs.Hist.JetLocalisation.SubsetSplit
import all SigmaModel.Proofs.Hist.JetLocalisation.CompareTests

/-! Integrating the pointwise factorisation error, P2:L2280–2282. -/

public section

namespace SigmaModel.HistoryJetLocalisation

open Hist Compact MeasureTheory HistoryJetInsertion HistoryInsertionSmallness

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n m : ℕ} [NeZero R] {d : StepData X Y (Site R R) J n}
  {C c₀ cPath α M M₀ β₀ : ℝ} {P sStar s : ℕ} {S : Setup d}
  {I : Fin m → X ⊕ Y} {v : Fin m → Amb n} {γ : d.Collection} {E : Set d.Word}
  {A D T U : Finset (Fin m)}

@[expose] noncomputable def factorTermBound (C α b : ℝ) (P : ℕ) (M : ℝ) (s a : ℕ) : ℝ :=
  partitionCount * shortJetBound C b P M s ^ 10 * (9 + 2 * (C * b ^ (P + 1) * a)) *
    Real.exp (-α * s)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J]
  [LinearOrder J] [NeZero R] in
theorem factorTermBound_nonneg (hC : 1 ≤ C) (hb : 1 ≤ d.b) (hM : 0 < M) (a : ℕ) :
    0 ≤ factorTermBound C α d.b P M s a := by
  have hD := zero_le_one.trans (one_le_shortJetBound (d := d) (P := P) (s := s) hC hb hM)
  have hC₀ := zero_le_one.trans hC
  have hb₀ := zero_le_one.trans hb
  unfold factorTermBound
  exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hD _))
    (by positivity)) (Real.exp_nonneg _)

theorem ShortSeparation.term_factorisation
    (H : ShortSeparation d C P c₀ cPath α sStar M M₀ β₀ s S.r₀ I v A D γ)
    (hs : sStar ≤ s) (hE : MeasurableSet E) (hT : T ⊆ A) (hU : U ⊆ D)
    (P₁ : Finpartition (A \ T)) (P₂ : Finpartition (D \ U)) :
    let h := H.disjoint.mono Finset.sdiff_subset Finset.sdiff_subset
    let η := shortCollection d E S.r₀ M s I γ
    let η₁ := sideCollection d E S.r₀ M s I A γ
    let η₂ := sideCollection d E S.r₀ M s I D γ
    let L := shortHistory d M s
    |labelledTerm E L S.r₀ I v η (T ∪ U) (mergePartitions h P₁ P₂) -
      labelledTerm E L S.r₀ I v η₁ T P₁ * labelledTerm E L S.r₀ I v η₂ U P₂| ≤
      factorTermBound C α d.b P M s
        (Compact.neighbourhood (jetSites d I Finset.univ) (s / 8)).card := by
  classical
  let h : Disjoint (A \ T) (D \ U) := H.disjoint.mono Finset.sdiff_subset Finset.sdiff_subset
  let η := shortCollection d E S.r₀ M s I γ
  let η₁ := sideCollection d E S.r₀ M s I A γ
  let η₂ := sideCollection d E S.r₀ M s I D γ
  let L := shortHistory d M s
  let Q := mergePartitions h P₁ P₂
  let μ := historyReference (rules := d.rules) (budget := d.budget) d.cap
  have : IsFiniteMeasure μ := H.point.finite
  let ν := Measure.pi (fun _ : Q.parts => μ)
  let Λ := factorTermBound C α d.b P M s
    (Compact.neighbourhood (jetSites d I Finset.univ) (s / 8)).card
  have hΛ : 0 ≤ Λ := factorTermBound_nonneg H.rules.positive.1
    H.rules.positive.2.1 H.scalePos _
  let a := labelledIntegrand E L S.r₀ I v η (T ∪ U) Q
  let a₁ := labelledIntegrand E L S.r₀ I v η₁ T P₁
  let a₂ := labelledIntegrand E L S.r₀ I v η₂ U P₂
  let e := mergeTuples (d := d) h P₁ P₂
  let f := fun z : Q.parts → d.Word => a₁ (e.symm z).1 * a₂ (e.symm z).2
  let x : Q.parts → Site R R :=
    fun j => d.blockOf (I (Q.nonempty_of_mem_parts j.2).choose)
  have hx (j : Q.parts) : x j ∈ jetSites d I j.val :=
    Finset.mem_image_of_mem _ (Q.nonempty_of_mem_parts j.2).choose_spec
  have hm : m ≤ 9 := by rcases H.admissible.2 with h | h <;> omega
  have hact₁ : d.active E S.r₀ η₁ := active_shortCollection E M s
    (I ∘ A.orderEmbOfFin rfl) H.point.base H.valid
  have hact₂ : d.active E S.r₀ η₂ := active_shortCollection E M s
    (I ∘ D.orderEmbOfFin rfl) H.point.base H.valid
  have hI₁ : Integrable a₁ (Measure.pi fun _ : P₁.parts => μ) :=
    labelledIntegrand_integrable S I v H.direction hm hE measurableSet_shortHistory hact₁ hT P₁
  have hI₂ : Integrable a₂ (Measure.pi fun _ : P₂.parts => μ) :=
    labelledIntegrand_integrable S I v H.direction hm hE measurableSet_shortHistory hact₂ hU P₂
  have hI : Integrable a ν := by
    have heq := union_sdiff_union_of_disjoint H.disjoint hT hU
    have hh : ∀ P : Finpartition ((A \ T) ∪ (D \ U)),
        Integrable (labelledIntegrand E L S.r₀ I v η (T ∪ U) P)
          (Measure.pi fun _ : P.parts => μ) := by
      rw [← heq]
      exact fun P => labelledIntegrand_integrable S I v H.direction hm hE
        measurableSet_shortHistory (active_shortCollection E M s I H.point.base H.valid)
        (Finset.union_subset_union hT hU) P
    exact hh Q
  have hmp := mergeTuples_preserving h P₁ P₂ μ
  have hF : Integrable f ν :=
    ((hmp.symm e).integrable_comp_emb e.symm.measurableEmbedding).mpr (hI₁.mul_prod hI₂)
  have hint : (∫ z, f z ∂ν) = (∫ z, a₁ z ∂Measure.pi (fun _ : P₁.parts => μ)) *
      ∫ z, a₂ z ∂Measure.pi (fun _ : P₂.parts => μ) := by
    exact ((hmp.symm e).integral_comp' (fun z => a₁ z.1 * a₂ z.2)).trans (integral_prod_mul _ _)
  have hmaj : Integrable (fun g : Q.parts → d.Word => Λ * ∏ j, siteWeight c₀ (x j) (g j)) ν :=
    (Integrable.fintype_prod_dep fun j => siteWeight_integrable
      (zero_le_one.trans H.rules.positive.2.1) c₀ (x j)).const_mul _
  have hcmp (z : Q.parts → d.Word) : ‖a z - f z‖ ≤ Λ * ∏ j, siteWeight c₀ (x j) (z j) := by
    obtain ⟨⟨g, k⟩, rfl⟩ := e.surjective z
    rw [Real.norm_eq_abs]
    simp only [f, MeasurableEquiv.symm_apply_apply]
    exact H.tuple_factorisation hs hT hU Finset.sdiff_subset Finset.sdiff_subset h P₁ P₂ g k x hx
  change |(∫ z, a z ∂ν) - (∫ z, a₁ z ∂Measure.pi (fun _ : P₁.parts => μ)) *
    (∫ z, a₂ z ∂Measure.pi (fun _ : P₂.parts => μ))| ≤ Λ
  rw [← hint, ← integral_sub hI hF, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hmaj (ae_of_all _ hcmp)).trans ?_
  rw [integral_const_mul, integral_fintype_prod_eq_prod]
  have hb : ∏ j : Q.parts, ∫ g, siteWeight c₀ (x j) g ∂μ ≤ 1 :=
    (Finset.prod_le_prod₀ (g := fun _ => (1 : ℝ))
      (fun _ _ => integral_nonneg fun _ => siteWeight_nonneg _ _ _)
      (fun j _ => (H.point.sum (x j)).trans H.point.small)).trans_eq Finset.prod_const_one
  exact (mul_le_mul_of_nonneg_left hb hΛ).trans_eq (mul_one _)

end SigmaModel.HistoryJetLocalisation
