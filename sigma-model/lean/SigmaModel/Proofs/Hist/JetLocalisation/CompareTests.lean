module

public import SigmaModel.Proofs.Hist.JetLocalisation.Integrands
public import SigmaModel.Proofs.Hist.Insertion.TestBound
import all SigmaModel.Proofs.Hist.Insertion.TestBound
import all SigmaModel.Proofs.Hist.JetInsertion.Main

/-! Integrating and summing pointwise comparisons of insertion tuples, P2:L2269–2275. -/

public section

namespace SigmaModel.HistoryJetLocalisation

open Hist Compact MeasureTheory HistoryInsertionSmallness HistoryJetInsertion

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n m : ℕ} [NeZero R] {d : StepData X Y (Site R R) J n}

@[expose] noncomputable def permittedIntegrand (S : Setup d) {m : ℕ}
    (I : Fin m → X ⊕ Y) (v : Fin m → Amb n) (E L : Set d.Word)
    {A : Finset (Fin m)} (Q : Finpartition (Finset.univ \ A)) (γ : d.Collection) :
    (Q.parts → d.Word) → ℝ :=
  {g | ∀ j, g j ∈ L}.indicator (S.integrand I v E Q γ)

theorem permittedIntegrand_eq (S : Setup d) {m : ℕ}
    (I : Fin m → X ⊕ Y) (v : Fin m → Amb n) (E L : Set d.Word)
    {A : Finset (Fin m)} (Q : Finpartition (Finset.univ \ A)) (γ : d.Collection) :
    permittedIntegrand S I v E L Q γ = fun g => by
      classical
      exact if insertionAllowed d g E L S.r₀ I γ then
        Real.exp (d.exponent S.r₀ (insertMany d g γ) - d.exponent S.r₀ γ) *
          (∑ Q' : Finpartition A, ∏ K ∈ Q'.parts,
            subsetJet (fun q => d.exponent q (insertMany d g γ)) S.r₀ I v K) *
          ∏ j : Q.parts, subsetJet (d.localWeight (g j)) S.r₀ I v j.val
      else 0 := by
  classical
  funext g
  unfold permittedIntegrand Setup.integrand
  by_cases hL : ∀ j, g j ∈ L
  · rw [Set.indicator_of_mem (show g ∈ {g | ∀ j, g j ∈ L} from hL)]
    have he : insertionAllowed d g E Set.univ S.r₀ I γ ↔
        insertionAllowed d g E L S.r₀ I γ := by simp [insertionAllowed, hL]
    simp only [he]
  · rw [Set.indicator_of_notMem (show g ∉ {g | ∀ j, g j ∈ L} from hL)]
    have hn : ¬ insertionAllowed d g E L S.r₀ I γ := fun h => hL fun j => (h.1 j).2.2.1
    rw [ite_eq_right hn]

theorem insertionTerm_eq_permittedIntegrand (S : Setup d) {m : ℕ}
    (I : Fin m → X ⊕ Y) (v : Fin m → Amb n) (E L : Set d.Word)
    {A : Finset (Fin m)} (Q : Finpartition (Finset.univ \ A)) (γ : d.Collection) :
    insertionTerm d E L S.r₀ I v γ Q =
      ∫ g, permittedIntegrand S I v E L Q γ g
        ∂Measure.pi (fun _ : Q.parts => historyReference (rules := d.rules)
          (budget := d.budget) d.cap) := by
  rw [permittedIntegrand_eq]
  rfl

private theorem integrable_permittedIntegrand (S : Setup d) {m : ℕ}
    (I : Fin m → X ⊕ Y) (v : Fin m → Amb n) (hv : ∀ i, ‖v i‖ ≤ 1) (hm : m ≤ 9)
    {E L : Set d.Word} (hE : MeasurableSet E) (hL : MeasurableSet L)
    {γ : d.Collection} (ha : d.active E S.r₀ γ)
    (A : Finset (Fin m)) (Q : Finpartition (Finset.univ \ A)) :
    Integrable (permittedIntegrand S I v E L Q γ)
      (Measure.pi (fun _ : Q.parts => historyReference (rules := d.rules)
        (budget := d.budget) d.cap)) := by
  have he : {g : Q.parts → d.Word | ∀ j, g j ∈ L} =
      ⋂ j : Q.parts, (fun g => g j) ⁻¹' L := by ext g; simp
  have hmSet : MeasurableSet {g : Q.parts → d.Word | ∀ j, g j ∈ L} := by
    rw [he]
    exact MeasurableSet.iInter fun j => measurable_pi_apply j hL
  exact (Setup_integrable_integrand S hE ha I v hv hm A Q).indicator hmSet

theorem compare_insertionTests (S S' : Setup d) {E E' L L' : Set d.Word}
    (hmE : MeasurableSet E) (hmE' : MeasurableSet E')
    (hmL : MeasurableSet L) (hmL' : MeasurableSet L') {γ η : d.Collection}
    (ha : d.active E S.r₀ γ) (ha' : d.active E' S'.r₀ η)
    (I : Fin m → X ⊕ Y) (v : Fin m → Amb n) (hv : ∀ i, ‖v i‖ ≤ 1) (hm : m ≤ 9)
    {c Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hsite : ∀ x : Site R R, ∫ g, siteWeight (d := d) c x g
      ∂historyReference (rules := d.rules) (budget := d.budget) d.cap ≤ 1)
    (hbound : ∀ (A : Finset (Fin m)) (Q : Finpartition (Finset.univ \ A))
      (g : Q.parts → d.Word) (x : Q.parts → Site R R), (∀ j, x j ∈ jetSites d I j.val) →
      ‖permittedIntegrand S I v E L Q γ g - permittedIntegrand S' I v E' L' Q η g‖ ≤
        Λ * ∏ j, siteWeight c (x j) (g j)) :
    |insertionTest d E L S.r₀ I v γ - insertionTest d E' L' S'.r₀ I v η| ≤
      (2 ^ 9 : ℝ) * partitionCount * Λ := by
  classical
  let μ := historyReference (rules := d.rules) (budget := d.budget) d.cap
  have : IsFiniteMeasure μ := isFiniteMeasure_historyReference S.props
  have hterm (A : Finset (Fin m)) (Q : Finpartition (Finset.univ \ A)) :
      |insertionTerm d E L S.r₀ I v γ Q -
        insertionTerm d E' L' S'.r₀ I v η Q| ≤ Λ := by
    let x : Q.parts → Site R R :=
      fun j => d.blockOf (I (Q.nonempty_of_mem_parts j.property).choose)
    have hx (j : Q.parts) : x j ∈ jetSites d I j.val :=
      Finset.mem_image_of_mem _ (Q.nonempty_of_mem_parts j.property).choose_spec
    have hint := integrable_permittedIntegrand S I v hv hm hmE hmL ha A Q
    have hint' := integrable_permittedIntegrand S' I v hv hm hmE' hmL' ha' A Q
    have hmajor : Integrable (fun g : Q.parts → d.Word =>
        Λ * ∏ j, siteWeight c (x j) (g j)) (Measure.pi fun _ => μ) :=
      (Integrable.fintype_prod_dep fun j =>
        siteWeight_integrable (zero_le_one.trans S.props.positive.2.1) c (x j)).const_mul _
    rw [insertionTerm_eq_permittedIntegrand S, insertionTerm_eq_permittedIntegrand S',
      ← integral_sub hint hint', ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le hmajor (ae_of_all _ fun g => hbound A Q g x hx)).trans ?_
    rw [integral_const_mul, integral_fintype_prod_eq_prod]
    have hprod : ∏ j : Q.parts, ∫ g, siteWeight c (x j) g ∂μ ≤ 1 :=
      (Finset.prod_le_prod₀
        (g := fun _ => (1 : ℝ)) (fun _ _ => integral_nonneg fun _ => siteWeight_nonneg _ _ _)
        (fun j _ => hsite (x j))).trans_eq Finset.prod_const_one
    exact (mul_le_mul_of_nonneg_left hprod hΛ).trans_eq (mul_one _)
  unfold insertionTest
  rw [ite_eq_left ha, ite_eq_left ha', ← Finset.sum_sub_distrib]
  have hsum (A : Finset (Fin m)) :
      |(∑ Q : Finpartition (Finset.univ \ A), insertionTerm d E L S.r₀ I v γ Q) -
        ∑ Q : Finpartition (Finset.univ \ A), insertionTerm d E' L' S'.r₀ I v η Q| ≤
        partitionCount * Λ := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun Q _ => hterm A Q).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_partition_le hm (Finset.univ \ A)) hΛ
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun A _ => hsum A).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powerset, Finset.card_univ, Fintype.card_fin]
  have hpow : ((2 ^ m : ℕ) : ℝ) ≤ 2 ^ 9 := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact pow_le_pow_right₀ one_le_two hm
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right hpow (mul_nonneg (Nat.cast_nonneg _) hΛ)

end SigmaModel.HistoryJetLocalisation
