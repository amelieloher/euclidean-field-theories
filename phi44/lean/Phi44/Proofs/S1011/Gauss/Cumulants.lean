module

public import Phi44.Statements.Foundations.Fnd.Cumulants
public import Phi44.Defs.S1011.Chains
import Phi44.Proofs.S1011.Gauss.Wick

/-! The second and fourth moment identities of the reference Gaussian law. -/

open Finset MeasureTheory ProbabilityTheory

namespace Phi44.Proofs

private abbrev FourPartition := Finpartition (univ : Finset (Fin 4))

private theorem gauss_pair_cover {p q : Finset (Fin 4)}
    (hu : p ∪ q = univ) (hd : Disjoint p q) :
    ∀ a ∈ (univ : Finset (Fin 4)), ∃! t, t ∈ ({p, q} : Finset _) ∧ a ∈ t := by
  intro a ha
  have hh : a ∈ p ∪ q := hu.symm ▸ ha
  rcases mem_union.mp hh with hap | haq
  · refine ⟨p, ⟨mem_insert_self _ _, hap⟩, ?_⟩
    intro t ht
    rcases mem_insert.mp ht.1 with h | h
    · exact h
    · obtain rfl := mem_singleton.mp h
      exact False.elim (disjoint_left.mp hd hap ht.2)
  · refine ⟨q, ⟨mem_insert_of_mem (mem_singleton_self _), haq⟩, ?_⟩
    intro t ht
    rcases mem_insert.mp ht.1 with h | h
    · subst t
      exact False.elim (disjoint_left.mp hd ht.2 haq)
    · exact mem_singleton.mp h

private def pair01 : FourPartition :=
  Finpartition.ofExistsUnique {{0, 1}, {2, 3}} (by decide) (gauss_pair_cover (by decide) (by decide)) (by decide)

private def pair02 : FourPartition :=
  Finpartition.ofExistsUnique {{0, 2}, {1, 3}} (by decide) (gauss_pair_cover (by decide) (by decide)) (by decide)

private def pair03 : FourPartition :=
  Finpartition.ofExistsUnique {{0, 3}, {1, 2}} (by decide) (gauss_pair_cover (by decide) (by decide)) (by decide)

private theorem pair_partition_four (p q : Finset (Fin 4)) (hp : #p = 2)
    (h0 : 0 ∈ p) (hu : p ∪ q = univ) (hd : Disjoint p q) :
    {p, q} = pair01.parts ∨ {p, q} = pair02.parts ∨ {p, q} = pair03.parts := by
  have hc : ∀ p : Finset (Fin 4), #p = 2 → 0 ∈ p → p = {0, 1} ∨ p = {0, 2} ∨ p = {0, 3} := by
    decide
  have hq : q = univ \ p := by
    ext x
    simp only [mem_sdiff, mem_univ, true_and]
    constructor
    · exact fun hx hxp => (disjoint_left.mp hd) hxp hx
    · intro hx
      have hh : x ∈ p ∪ q := by rw [hu]; exact mem_univ x
      exact (mem_union.mp hh).resolve_left hx
  rcases hc p hp h0 with rfl | rfl | rfl
  · exact Or.inl (hq.symm ▸ (by decide : ({ {0, 1}, univ \ {0, 1}} : Finset (Finset (Fin 4))) = pair01.parts))
  · exact Or.inr (Or.inl (hq.symm ▸ (by decide : ({ {0, 2}, univ \ {0, 2}} : Finset (Finset (Fin 4))) = pair02.parts)))
  · exact Or.inr (Or.inr (hq.symm ▸ (by decide : ({ {0, 3}, univ \ {0, 3}} : Finset (Finset (Fin 4))) = pair03.parts)))

private theorem partition_without_singletons (P : FourPartition) (hP : ∀ p ∈ P.parts, 2 ≤ #p) :
    P ∈ ({⊤, pair01, pair02, pair03} : Finset FourPartition) := by
  let p := P.part 0
  have hp : p ∈ P.parts := P.part_mem.mpr (mem_univ _)
  have h0 : 0 ∈ p := P.mem_part (mem_univ _)
  by_cases hfull : p = univ
  · have hh : P = ⊤ := by
      apply Finpartition.ext
      have ht : (⊤ : FourPartition).parts = {univ} := by decide
      rw [ht]
      have hpu : univ ∈ P.parts := Eq.mp (congrArg (fun t => t ∈ P.parts) hfull) hp
      refine Subset.antisymm ?_ (singleton_subset_iff.mpr hpu)
      intro q hq
      obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hq
      exact mem_singleton.mpr (P.eq_of_mem_parts hq hpu hx (mem_univ x))
    rw [hh]
    exact mem_insert_self _ _
  · obtain ⟨x, _, hxp⟩ := exists_of_ssubset (ssubset_univ_iff.mpr hfull)
    let q := P.part x
    have hq : q ∈ P.parts := P.part_mem.mpr (mem_univ _)
    have hxq : x ∈ q := P.mem_part (mem_univ _)
    have hpq : p ≠ q := fun he => hxp (he.symm ▸ hxq)
    have hs : (∑ l ∈ P.parts, #l) = 4 := by simpa using P.sum_card_parts
    have hcard : 2 * #P.parts ≤ 4 := by
      calc
        _ = ∑ _l ∈ P.parts, (2 : ℕ) := by simp [mul_comm]
        _ ≤ _ := (sum_le_sum hP).trans_eq hs
    have hpair : ({p, q} : Finset _) ⊆ P.parts := by
      simp only [insert_subset_iff, singleton_subset_iff]
      exact ⟨hp, hq⟩
    have he : P.parts = {p, q} := (eq_of_subset_of_card_le hpair (by rw [card_pair hpq]; omega)).symm
    rw [he, sum_pair hpq] at hs
    have hu : p ∪ q = univ := by
      have hh := P.sup_parts
      rw [he, sup_insert, sup_singleton] at hh
      exact hh
    have hd : Disjoint p q := P.disjoint hp hq hpq
    have hp₂ : #p = 2 := by have := hP p hp; have := hP q hq; omega
    rcases pair_partition_four p q hp₂ h0 hu hd with h | h | h
    · exact mem_insert_of_mem (by simp [show P = pair01 from Finpartition.ext (he.trans h)])
    · exact mem_insert_of_mem (by simp [show P = pair02 from Finpartition.ext (he.trans h)])
    · exact mem_insert_of_mem (by simp [show P = pair03 from Finpartition.ext (he.trans h)])

private theorem partitionCumulant_four_zero_singletons (m : Finset (Fin 4) → ℝ)
    (hm : ∀ i, m {i} = 0) :
    partitionCumulant m = m univ - m {0, 1} * m {2, 3} -
      m {0, 2} * m {1, 3} - m {0, 3} * m {1, 2} := by
  let P₀ : Finset FourPartition := {⊤, pair01, pair02, pair03}
  unfold partitionCumulant
  rw [← sum_subset (show P₀ ⊆ univ from subset_univ _) (fun P _ hP => ?_)]
  · have htop : (⊤ : FourPartition).parts = {univ} := by decide
    have h01 : pair01.parts = {{0, 1}, {2, 3}} := rfl
    have h02 : pair02.parts = {{0, 2}, {1, 3}} := rfl
    have h03 : pair03.parts = {{0, 3}, {1, 2}} := rfl
    have hn0 : (⊤ : FourPartition) ∉ ({pair01, pair02, pair03} : Finset _) := by decide
    have hn1 : pair01 ∉ ({pair02, pair03} : Finset _) := by decide
    have hn2 : pair02 ≠ pair03 := by decide
    have hp1 : ({0, 1} : Finset (Fin 4)) ≠ {2, 3} := by decide
    have hp2 : ({0, 2} : Finset (Fin 4)) ≠ {1, 3} := by decide
    have hp3 : ({0, 3} : Finset (Fin 4)) ≠ {1, 2} := by decide
    dsimp only [P₀]
    rw [sum_insert hn0, sum_insert hn1, sum_pair hn2, htop, h01, h02, h03,
      card_singleton, card_pair hp1, card_pair hp2, card_pair hp3, prod_singleton,
      prod_pair hp1, prod_pair hp2, prod_pair hp3]
    norm_num
    ring
  · have hsmall : ∃ p ∈ P.parts, #p < 2 := by
      by_contra! h
      exact hP (partition_without_singletons P h)
    obtain ⟨p, hp, hp₁⟩ := hsmall
    have hpos := card_pos.mpr (P.nonempty_of_mem_parts hp)
    obtain ⟨i, rfl⟩ := card_eq_one.mp (show #p = 1 by omega)
    rw [prod_eq_zero hp (hm i), mul_zero]

variable {X : Type} [Fintype X] [DecidableEq X]

/-- At the matching centered Gaussian covariance, the degree two and four Wick products have zero mean. -/
public theorem gauss_wick_mean (h : GaussianCumulants.Stmt) {S : Matrix X X ℝ}
    (hS : S.PosSemidef) (d : ℕ) (hd : d = 2 ∨ d = 4) (xs : Fin d → X) :
    ∫ φ, wickProduct S d xs φ ∂(multivariateGaussian 0 S).map WithLp.ofLp = 0 := by
  let μ := (multivariateGaussian 0 S).map WithLp.ofLp
  have : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  change ∫ φ, wickProduct S d xs φ ∂μ = 0
  obtain ⟨hI, h₁, h₂, hhigh⟩ := h X 0 S hS
  have hmean (x : X) : ∫ φ, φ x ∂μ = 0 := by
    simpa only [jointCumulant_fin_one, WithLp.toLp_zero, Pi.zero_apply, μ] using h₁ (fun _ => x)
  have hpair (x y : X) : ∫ φ, φ x * φ y ∂μ = S x y := by
    simpa [jointCumulant_fin_two, hmean, μ] using h₂ ![x, y]
  have hip (x y : X) : Integrable (fun φ => φ x * φ y) μ := by
    simpa only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.tail_cons, WithLp.toLp_zero, μ] using hI 2 ![x, y] univ
  rcases hd with rfl | rfl
  · rw [funext (wickProduct_two S xs)]
    rw [integral_sub (hip _ _) (integrable_const _), hpair]
    simp
  · have hf := hhigh 4 xs (by decide)
    change jointCumulant μ (fun i (φ : X → ℝ) => φ (xs i)) = 0 at hf
    rw [jointCumulant_eq_partitionCumulant μ _ inferInstance (by
      simpa only [WithLp.toLp_zero, μ] using hI 4 xs),
      partitionCumulant_four_zero_singletons _ (by simpa only [prod_singleton] using fun i => hmean (xs i))] at hf
    have hab (i j : Fin 4) (hij : i ≠ j) :
        (∫ φ, ∏ k ∈ ({i, j} : Finset _), φ (xs k) ∂μ) = S (xs i) (xs j) := by
      simp_rw [prod_pair hij]
      exact hpair _ _
    rw [hab 0 1 (by decide), hab 2 3 (by decide), hab 0 2 (by decide), hab 1 3 (by decide),
      hab 0 3 (by decide), hab 1 2 (by decide)] at hf
    have hprod (φ : X → ℝ) : ∏ i : Fin 4, φ (xs i) =
        φ (xs 0) * φ (xs 1) * φ (xs 2) * φ (xs 3) := by
      simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
      change φ (xs 0) * (φ (xs 1) * (φ (xs 2) * φ (xs 3))) = _
      ring
    simp_rw [hprod] at hf
    have hi₄ := hI 4 xs univ
    change Integrable (fun φ => ∏ i : Fin 4, φ (xs i)) μ at hi₄
    simp_rw [hprod] at hi₄
    rw [funext (gauss_wick_four S xs)]
    have hp (i j k l : Fin 4) :
        Integrable (fun φ => S (xs i) (xs j) * (φ (xs k) * φ (xs l))) μ :=
      (hip (xs k) (xs l)).const_mul _
    have hi₁ := hi₄.sub (hp 0 1 2 3)
    have hi₂ := hi₁.sub (hp 0 2 1 3)
    have hi₃ := hi₂.sub (hp 0 3 1 2)
    have hi₅ := hi₃.sub (hp 1 2 0 3)
    have hi₆ := hi₅.sub (hp 1 3 0 2)
    have hi₇ := hi₆.sub (hp 2 3 0 1)
    have hi₈ := hi₇.add (integrable_const (S (xs 0) (xs 1) * S (xs 2) (xs 3)))
    have hi₉ := hi₈.add (integrable_const (S (xs 0) (xs 2) * S (xs 1) (xs 3)))
    have e₉ := integral_add hi₉ (integrable_const (S (xs 0) (xs 3) * S (xs 1) (xs 2)))
    have e₈ := integral_add hi₈ (integrable_const (S (xs 0) (xs 2) * S (xs 1) (xs 3)))
    have e₇ := integral_add hi₇ (integrable_const (S (xs 0) (xs 1) * S (xs 2) (xs 3)))
    have e₆ := integral_sub hi₆ (hp 2 3 0 1)
    have e₅ := integral_sub hi₅ (hp 1 3 0 2)
    have e₃ := integral_sub hi₃ (hp 1 2 0 3)
    have e₂ := integral_sub hi₂ (hp 0 3 1 2)
    have e₁ := integral_sub hi₁ (hp 0 2 1 3)
    have e₄ := integral_sub hi₄ (hp 0 1 2 3)
    simp only [Pi.add_apply, Pi.sub_apply] at e₉ e₈ e₇ e₆ e₅ e₃ e₂ e₁
    rw [e₉, e₈, e₇, e₆, e₅, e₃, e₂, e₁, e₄]
    simp only [integral_const_mul, hpair, integral_const, probReal_univ, one_smul]
    linarith only [hf]

end Phi44.Proofs
