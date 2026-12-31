module

public import SigmaModel.Statements.Step.Poly
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous


/-!
# External degree of the Wick operations
L1960, L1970. Gaussian contractions preserve the number of external legs,
and act as the identity on monomials containing only external legs.
-/

@[expose] public section

namespace SigmaModel.FormalContraction

open Classical

variable {X X' : Type}

def outerLeg : Leg X X' → ℕ
  | .out _ => 1
  | _ => 0

def outerLetter (s : Sym2 (Leg X X')) : ℕ :=
  s.lift ⟨fun a b => outerLeg a + outerLeg b, fun _ _ => add_comm _ _⟩

noncomputable abbrev outerDegree (m : Sym2 (Leg X X') →₀ ℕ) : ℕ :=
  Finsupp.weight outerLetter m

private abbrev P := MvPolynomial (Sym2 (Leg X X')) ℝ

private theorem outerLetter_mk (a b : Leg X X') :
    outerLetter s(a,b) = outerLeg a + outerLeg b := rfl

private theorem letter_outer_hom (a b : Leg X X') :
    (letterPoly a b).IsWeightedHomogeneous outerLetter (outerLeg a + outerLeg b) := by
  cases a <;> cases b <;> first
    | exact MvPolynomial.isWeightedHomogeneous_one ℝ _
    | exact MvPolynomial.isWeightedHomogeneous_zero ℝ _ _
    | exact MvPolynomial.isWeightedHomogeneous_X ℝ _ _

private theorem hom_smul {F : P (X := X) (X' := X')} {d : ℕ}
    (h : F.IsWeightedHomogeneous outerLetter d) (z : ℝ) :
    (z • F).IsWeightedHomogeneous outerLetter d :=
  (MvPolynomial.weightedHomogeneousSubmodule ℝ outerLetter d).smul_mem z h

private theorem joined_term_hom (C : X → X → ℝ) (a b c d : Leg X X') :
    (legCov C a c • letterPoly b d).IsWeightedHomogeneous outerLetter
      ((outerLeg a + outerLeg b) + (outerLeg c + outerLeg d)) := by
  by_cases hc : legCov C a c = 0
  · rw [hc, zero_smul]
    exact MvPolynomial.isWeightedHomogeneous_zero ℝ _ _
  · have ha : outerLeg a = 0 := by cases a <;> cases c <;> simp_all [legCov, outerLeg]
    have hh : outerLeg c = 0 := by cases a <;> cases c <;> simp_all [legCov, outerLeg]
    rw [ha, hh, zero_add, zero_add]
    exact hom_smul (letter_outer_hom b d) _

private theorem join_outer_hom (C : X → X → ℝ) (s t : Sym2 (Leg X X')) :
    (letterJoin C s t).IsWeightedHomogeneous outerLetter (outerLetter s + outerLetter t) := by
  induction s using Sym2.ind with
  | _ a b =>
    induction t using Sym2.ind with
    | _ c d =>
      change (_ + _ + _ + _ : P).IsWeightedHomogeneous outerLetter _
      have h1 := joined_term_hom C a b c d
      have h2 := joined_term_hom C a b d c
      have h3 := joined_term_hom C b a c d
      have h4 := joined_term_hom C b a d c
      simp only [outerLetter_mk]
      rw [add_comm (outerLeg d) (outerLeg c)] at h2 h4
      rw [add_comm (outerLeg b) (outerLeg a)] at h3 h4
      exact ((h1.add h2).add h3).add h4

private theorem trace_outer_zero (n : ℕ) (C : X → X → ℝ) (s : Sym2 (Leg X X'))
    (h : letterTrace n C s ≠ 0) : outerLetter s = 0 := by
  induction s using Sym2.ind with
  | _ a b =>
    cases a <;> cases b <;> simp_all [letterTrace, legCov, outerLetter, outerLeg]

private theorem derivative_outer {F : P (X := X) (X' := X')} {d : ℕ}
    (h : F.IsWeightedHomogeneous outerLetter d) (s : Sym2 (Leg X X'))
    (m : Sym2 (Leg X X') →₀ ℕ) (hm : (MvPolynomial.pderiv s F).coeff m ≠ 0) :
    outerDegree m + outerLetter s = d := by
  rw [MvPolynomial.coeff_pderiv] at hm
  have h' := h (left_ne_zero_of_mul hm)
  rw [map_add] at h'
  simpa [outerDegree, Finsupp.weight, Finsupp.linearCombination_single] using h'

private theorem trace_hom (n : ℕ) (C : X → X → ℝ) {F : P (X := X) (X' := X')} {d : ℕ}
    (hF : F.IsWeightedHomogeneous outerLetter d) (s : Sym2 (Leg X X')) :
    (letterTrace n C s • MvPolynomial.pderiv s F).IsWeightedHomogeneous outerLetter d := by
  intro m hm
  rw [MvPolynomial.coeff_smul] at hm
  simpa [trace_outer_zero n C s (left_ne_zero_of_mul hm)] using
    derivative_outer hF s m (right_ne_zero_of_mul hm)

private theorem join_deriv_hom (C : X → X → ℝ) {F : P (X := X) (X' := X')} {d : ℕ}
    (hF : F.IsWeightedHomogeneous outerLetter d) (s t : Sym2 (Leg X X')) :
    (letterJoin C s t * MvPolynomial.pderiv s
      (MvPolynomial.pderiv t F)).IsWeightedHomogeneous outerLetter d := by
  intro m hm
  rw [MvPolynomial.coeff_mul] at hm
  obtain ⟨⟨a,b⟩, hab, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  have ha := join_outer_hom C s t (left_ne_zero_of_mul hne)
  have hb := right_ne_zero_of_mul hne
  rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv] at hb
  have hd := hF (left_ne_zero_of_mul (left_ne_zero_of_mul hb))
  have he : a + b = m := Finset.mem_antidiagonal.mp hab
  change (Finsupp.weight outerLetter) m = d
  rw [← he, map_add, ha]
  rw [map_add, map_add] at hd
  have hs (s : Sym2 (Leg X X')) : (Finsupp.weight outerLetter) (Finsupp.single s 1) =
      outerLetter s := by
    simp [Finsupp.weight, Finsupp.linearCombination_single]
  rw [hs, hs] at hd
  change (Finsupp.weight outerLetter) b + outerLetter s + outerLetter t = d at hd
  omega

theorem heat_outer_hom (n : ℕ) (C : X → X → ℝ)
    {F : MvPolynomial (Sym2 (Leg X X')) ℝ} {d : ℕ}
    (hF : F.IsWeightedHomogeneous outerLetter d) :
    (gramHeat n C F).IsWeightedHomogeneous outerLetter d := by
  unfold gramHeat
  apply MvPolynomial.IsWeightedHomogeneous.add
  · exact MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun s _ => trace_hom n C hF s
  · apply hom_smul
    exact MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun s _ =>
      MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun t _ => join_deriv_hom C hF s t

private theorem aeval_outer_monomial (m : Sym2 (Leg X X') →₀ ℕ) (c : ℝ) :
    let f : Sym2 (Leg X X') → P := fun s => if IsOuter s then MvPolynomial.X s else 0
    MvPolynomial.aeval f (MvPolynomial.monomial m c) =
      if ∀ s ∈ m.support, IsOuter s then MvPolynomial.monomial m c else 0 := by
  dsimp only
  rw [MvPolynomial.aeval_monomial]
  by_cases h : ∀ s ∈ m.support, IsOuter s
  · rw [ite_eq_left h, MvPolynomial.monomial_eq]
    congr 1
    apply Finsupp.prod_congr
    intro s hs
    rw [ite_eq_left (h s hs)]
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨s, hs, hso⟩ := h
    have hm : m s ≠ 0 := Finsupp.mem_support_iff.mp hs
    have he : (m.prod fun i k =>
        (if IsOuter i then MvPolynomial.X i else (0 : P)) ^ k) = 0 := by
      apply Finset.prod_eq_zero hs
      simp [hso, hm]
    rw [he, mul_zero]

private theorem aeval_outer_hom {F : P (X := X) (X' := X')} {d : ℕ}
    (hF : F.IsWeightedHomogeneous outerLetter d) :
    (MvPolynomial.aeval (fun s => if IsOuter s then MvPolynomial.X s else 0) F
      : P).IsWeightedHomogeneous outerLetter d := by
  rw [F.as_sum, map_sum]
  apply MvPolynomial.IsWeightedHomogeneous.sum
  intro m hm
  rw [aeval_outer_monomial]
  split_ifs
  · exact MvPolynomial.isWeightedHomogeneous_monomial _ _ _
      (hF (MvPolynomial.mem_support_iff.mp hm))
  · exact MvPolynomial.isWeightedHomogeneous_zero ℝ _ _

theorem mean_outer_hom (n : ℕ) (C : X → X → ℝ)
    {F : MvPolynomial (Sym2 (Leg X X')) ℝ} {d : ℕ}
    (hF : F.IsWeightedHomogeneous outerLetter d) :
    (polyMean n C F).IsWeightedHomogeneous outerLetter d := by
  have hiter (k : ℕ) : ((gramHeat n C)^[k] F).IsWeightedHomogeneous outerLetter d := by
    induction k with
    | zero => exact hF
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact heat_outer_hom _ _ ih
  unfold polyMean
  apply aeval_outer_hom
  apply MvPolynomial.IsWeightedHomogeneous.sum
  intro k _
  exact hom_smul (hiter k) _

private theorem outer_trace_zero (n : ℕ) (C : X → X → ℝ) {s : Sym2 (Leg X X')}
    (hs : IsOuter s) : letterTrace n C s = 0 := by
  induction s using Sym2.ind with
  | _ a b =>
    have ha := hs a (Sym2.mem_mk_left a b)
    have hb := hs b (Sym2.mem_mk_right a b)
    cases a <;> cases b <;> simp_all [letterTrace, legCov]

private theorem outer_join_zero (C : X → X → ℝ) {s t : Sym2 (Leg X X')}
    (hs : IsOuter s) : letterJoin C s t = 0 := by
  induction s using Sym2.ind with
  | _ a b =>
    induction t using Sym2.ind with
    | _ c d =>
      have ha := hs a (Sym2.mem_mk_left a b)
      have hb := hs b (Sym2.mem_mk_right a b)
      cases a <;> cases b <;> cases c <;> cases d <;>
        simp_all [letterJoin, legCov]

private theorem heat_monomial_outer (n : ℕ) (C : X → X → ℝ)
    (m : Sym2 (Leg X X') →₀ ℕ) (hm : ∀ s ∈ m.support, IsOuter s) :
    gramHeat n C (MvPolynomial.monomial m (1 : ℝ)) = 0 := by
  unfold gramHeat
  rw [MvPolynomial.vars_monomial one_ne_zero]
  have h1 : (∑ s ∈ m.support, letterTrace n C s •
      MvPolynomial.pderiv s (MvPolynomial.monomial m (1 : ℝ))) = 0 := by
    apply Finset.sum_eq_zero
    intro s hs
    rw [outer_trace_zero n C (hm s hs), zero_smul]
  have h2 : (∑ s ∈ m.support, ∑ t ∈ m.support, letterJoin C s t *
      MvPolynomial.pderiv s (MvPolynomial.pderiv t (MvPolynomial.monomial m (1 : ℝ)))) = 0 := by
    apply Finset.sum_eq_zero
    intro s hs
    apply Finset.sum_eq_zero
    intro t _
    rw [outer_join_zero C (hm s hs), zero_mul]
  rw [h1, h2, smul_zero, add_zero]

theorem mean_monomial_outer (n : ℕ) (C : X → X → ℝ)
    (m : Sym2 (Leg X X') →₀ ℕ) (hm : ∀ s ∈ m.support, IsOuter s) :
    polyMean n C (MvPolynomial.monomial m 1) = MvPolynomial.monomial m 1 := by
  have hiter (k : ℕ) (hk : k ≠ 0) :
      (gramHeat n C)^[k] (MvPolynomial.monomial m 1) = 0 := by
    induction k with
    | zero => exact False.elim (hk rfl)
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      by_cases h : k = 0
      · subst k
        exact heat_monomial_outer n C m hm
      · rw [ih h]
        simp [gramHeat]
  unfold polyMean
  rw [Finset.sum_eq_single 0]
  · simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, Function.iterate_zero,
      id_eq]
    rw [aeval_outer_monomial, ite_eq_left hm]
  · intro k _ hk
    rw [hiter k hk, smul_zero]
  · simp

private def nonPoleLeg : Leg X X' → ℕ
  | .pole => 0
  | _ => 1

private def nonPoleLetter (s : Sym2 (Leg X X')) : ℕ :=
  s.lift ⟨fun a b => nonPoleLeg a + nonPoleLeg b, fun _ _ => add_comm _ _⟩

private theorem outerLetter_le (s : Sym2 (Leg X X')) :
    outerLetter s ≤ nonPoleLetter s := by
  induction s using Sym2.ind with
  | _ a b => cases a <;> cases b <;> simp [outerLetter, nonPoleLetter, outerLeg, nonPoleLeg]

private theorem outerLetter_lt {s : Sym2 (Leg X X')} (hs : ¬IsOuter s) :
    outerLetter s < nonPoleLetter s := by
  induction s using Sym2.ind with
  | _ a b =>
    cases a <;> cases b <;> simp_all [IsOuter, outerLetter, nonPoleLetter,
      outerLeg, nonPoleLeg]

private theorem legDegree_sum (m : Sym2 (Leg X X') →₀ ℕ) :
    legDegree m = ∑ s ∈ m.support, m s * nonPoleLetter s := rfl

private theorem outerDegree_sum (m : Sym2 (Leg X X') →₀ ℕ) :
    outerDegree m = ∑ s ∈ m.support, m s * outerLetter s := by
  rw [outerDegree, Finsupp.weight_apply, Finsupp.sum]
  simp

theorem outerDegree_le_legDegree (m : Sym2 (Leg X X') →₀ ℕ) :
    outerDegree m ≤ legDegree m := by
  rw [outerDegree_sum, legDegree_sum]
  exact Finset.sum_le_sum fun s _ => Nat.mul_le_mul_left _ (outerLetter_le s)

theorem outer_of_degree_eq {m : Sym2 (Leg X X') →₀ ℕ} (hm : outerDegree m = legDegree m) :
    ∀ s ∈ m.support, IsOuter s := by
  intro s hs
  by_contra h
  have hlt := Nat.mul_lt_mul_of_pos_left (outerLetter_lt h) (Finsupp.mem_support_iff.mp hs
    |> Nat.pos_of_ne_zero)
  have hsum := Finset.sum_lt_sum (s := m.support)
    (f := fun i => m i * outerLetter i) (g := fun i => m i * nonPoleLetter i)
    (fun i _ => Nat.mul_le_mul_left _ (outerLetter_le i)) ⟨s, hs, hlt⟩
  rw [outerDegree_sum, legDegree_sum] at hm
  omega

theorem pairMonomial_outer (h : ℕ) (r : Fin h → Site 0 0 × Site 0 0) :
    ∀ s ∈ (pairMonomial r).support, IsOuter s := by
  intro s hs
  unfold pairMonomial at hs
  have hne : (∑ i : Fin h, Finsupp.single
      s(Leg.out (X := Lattice) (toLattice (r i).1), Leg.out (toLattice (r i).2)) 1) s ≠ 0 :=
    Finsupp.mem_support_iff.mp hs
  rw [Finsupp.finsetSum_apply] at hne
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have he : s(Leg.out (X := Lattice) (toLattice (r i).1),
      Leg.out (toLattice (r i).2)) = s := by
    by_contra hn
    simp [Finsupp.single_eq_of_ne (Ne.symm hn)] at hi
  rw [← he]
  simp [IsOuter]

theorem outerDegree_pairMonomial (h : ℕ) (r : Fin h → Site 0 0 × Site 0 0) :
    outerDegree (pairMonomial r) = 2 * h := by
  unfold outerDegree pairMonomial
  rw [map_sum]
  simp [Finsupp.weight, Finsupp.linearCombination_single, outerLetter, outerLeg, mul_comm]

/-- At the highest external degree the Gaussian mean keeps precisely the outer coefficient. -/
theorem mean_top_coeff (n : ℕ) (C : X → X → ℝ) (F : Gram X X')
    (d : ℕ) (hF : ∀ m, MvPowerSeries.coeff m F ≠ 0 → legDegree m ≤ d)
    (m : Sym2 (Leg X X') →₀ ℕ) (hm : outerDegree m = d)
    (hout : ∀ s ∈ m.support, IsOuter s) :
    MvPowerSeries.coeff m (gramMean n C F) = MvPowerSeries.coeff m F := by
  change (∑' m', MvPowerSeries.coeff m
      (MvPowerSeries.coeff m' F • (polyMean n C (MvPolynomial.monomial m' 1) :
        Gram X X'))) = _
  rw [tsum_eq_single m]
  · rw [mean_monomial_outer n C m hout, MvPowerSeries.coeff_smul,
      MvPolynomial.coeff_coe, MvPolynomial.coeff_monomial, ite_eq_left rfl, mul_one]
  · intro m' hne
    rw [MvPowerSeries.coeff_smul, MvPolynomial.coeff_coe]
    by_cases hcoef : MvPowerSeries.coeff m' F = 0
    · rw [hcoef, zero_mul]
    · by_cases hdeg : outerDegree m' = d
      · have heq : outerDegree m' = legDegree m' := by
          have := hF m' hcoef
          have := outerDegree_le_legDegree m'
          omega
        rw [mean_monomial_outer n C m' (outer_of_degree_eq heq),
          MvPolynomial.coeff_monomial, ite_eq_right hne, mul_zero]
      · have hhom : (polyMean n C (MvPolynomial.monomial m' 1)).IsWeightedHomogeneous
            outerLetter (outerDegree m') :=
          mean_outer_hom n C (MvPolynomial.isWeightedHomogeneous_monomial _ _ _ rfl)
        rw [hhom.coeff_eq_zero m (by
          change outerDegree m ≠ outerDegree m'
          rw [hm]
          exact Ne.symm hdeg), mul_zero]

end SigmaModel.FormalContraction



/-!
# Coefficient degree and restriction to the external letters
L1958–L1960, L1970. The coefficient of the highest external degree is
calculated by restricting the leading relative-spin products to the external alphabet.
-/

@[expose] public section

namespace SigmaModel.FormalContraction

open Classical

variable {X X' : Type}

def legCount : Leg X X' → ℕ
  | .pole => 0
  | _ => 1

private def letterCount (s : Sym2 (Leg X X')) : ℕ :=
  s.lift ⟨fun a b => legCount a + legCount b, fun _ _ => add_comm _ _⟩

private theorem legDegree_eq_weight (m : Sym2 (Leg X X') →₀ ℕ) :
    legDegree m = Finsupp.weight letterCount m := by
  rw [Finsupp.weight_apply]
  rfl

theorem legDegree_add (m m' : Sym2 (Leg X X') →₀ ℕ) :
    legDegree (m + m') = legDegree m + legDegree m' := by
  simp only [legDegree_eq_weight, map_add]

/-- The number of non-pole legs in every supported monomial is bounded. -/
def DegreeLe (F : Gram X X') (d : ℕ) : Prop :=
  ∀ m, MvPowerSeries.coeff m F ≠ 0 → legDegree m ≤ d

theorem degree_zero (d : ℕ) : DegreeLe (0 : Gram X X') d := by
  intro m hm
  simp at hm

theorem degree_const (a : ℝ) : DegreeLe (MvPowerSeries.C a : Gram X X') 0 := by
  intro m hm
  have h : m = 0 := by
    by_contra hn
    simp [MvPowerSeries.coeff_C, hn] at hm
  subst m
  simp [legDegree]

theorem degree_letter (a b : Leg X X') :
    DegreeLe (letter a b) (legCount a + legCount b) := by
  have hX (s : Sym2 (Leg X X')) :
      DegreeLe (MvPowerSeries.X s : Gram X X') (letterCount s) := by
    intro m hm
    have h : m = Finsupp.single s 1 := by
      by_contra hn
      simp [MvPowerSeries.coeff_X, hn] at hm
    subst m
    simp [legDegree_eq_weight, Finsupp.weight, Finsupp.linearCombination_single]
  cases a <;> cases b <;>
    simp only [letter, letterPoly, MvPolynomial.coe_X, MvPolynomial.coe_zero,
      MvPolynomial.coe_one] <;> first
    | exact degree_zero _
    | exact degree_const _
    | apply hX

theorem degree_mono {F : Gram X X'} {d e : ℕ} (hF : DegreeLe F d) (h : d ≤ e) :
    DegreeLe F e := fun m hm => (hF m hm).trans h

theorem degree_add {F G : Gram X X'} {d : ℕ} (hF : DegreeLe F d) (hG : DegreeLe G d) :
    DegreeLe (F + G) d := by
  intro m hm
  by_contra! hn
  have hf : MvPowerSeries.coeff m F = 0 := by
    by_contra h; exact hn.not_ge (hF m h)
  have hg : MvPowerSeries.coeff m G = 0 := by
    by_contra h; exact hn.not_ge (hG m h)
  simp [hf, hg] at hm

theorem degree_sub {F G : Gram X X'} {d : ℕ} (hF : DegreeLe F d) (hG : DegreeLe G d) :
    DegreeLe (F - G) d := by
  intro m hm
  by_contra! hn
  have hf : MvPowerSeries.coeff m F = 0 := by
    by_contra h; exact hn.not_ge (hF m h)
  have hg : MvPowerSeries.coeff m G = 0 := by
    by_contra h; exact hn.not_ge (hG m h)
  simp [hf, hg] at hm

theorem degree_smul {F : Gram X X'} {d : ℕ} (hF : DegreeLe F d) (a : ℝ) :
    DegreeLe (a • F) d := by
  intro m hm
  rw [MvPowerSeries.coeff_smul] at hm
  exact hF _ (right_ne_zero_of_mul hm)

theorem degree_mul {F G : Gram X X'} {d e : ℕ} (hF : DegreeLe F d) (hG : DegreeLe G e) :
    DegreeLe (F * G) (d + e) := by
  intro m hm
  rw [MvPowerSeries.coeff_mul] at hm
  obtain ⟨⟨a,b⟩, hab, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  have he : a + b = m := Finset.mem_antidiagonal.mp hab
  rw [← he, legDegree_add]
  exact Nat.add_le_add (hF a (left_ne_zero_of_mul hne)) (hG b (right_ne_zero_of_mul hne))

theorem degree_gramSum {ι : Type*} {F : ι → Gram X X'} {d : ℕ}
    (hF : ∀ i, DegreeLe (F i) d) : DegreeLe (gramSum F) d := by
  intro m hm
  by_contra! h
  have hz : ∀ i, MvPowerSeries.coeff m (F i) = 0 := by
    intro i
    by_contra hn
    exact h.not_ge (hF i m hn)
  change (∑' i, MvPowerSeries.coeff m (F i)) ≠ 0 at hm
  simp [hz] at hm

theorem degree_sum {ι : Type*} {F : ι → Gram X X'} {d : ℕ}
    (S : Finset ι) (hF : ∀ i ∈ S, DegreeLe (F i) d) :
    DegreeLe (∑ i ∈ S, F i) d := by
  induction S using Finset.induction_on with
  | empty => simpa using degree_zero d
  | insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact degree_add (hF i (Finset.mem_insert_self _ _))
      (ih fun j hj => hF j (Finset.mem_insert_of_mem hj))

theorem degree_prod {ι : Type*} {F : ι → Gram X X'} {d : ι → ℕ}
    (S : Finset ι) (hF : ∀ i ∈ S, DegreeLe (F i) (d i)) :
    DegreeLe (∏ i ∈ S, F i) (∑ i ∈ S, d i) := by
  induction S using Finset.induction_on with
  | empty => simpa using degree_const (X := X) (X' := X') 1
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact degree_mul (hF i (Finset.mem_insert_self _ _))
      (ih fun j hj => hF j (Finset.mem_insert_of_mem hj))

/-- The restriction to the letters having no noise leg. -/
noncomputable def outerRestrict (F : Gram X X') : Gram X X' :=
  fun m => if ∀ s ∈ m.support, IsOuter s then MvPowerSeries.coeff m F else 0

theorem coeff_outerRestrict (F : Gram X X') (m : Sym2 (Leg X X') →₀ ℕ) :
    MvPowerSeries.coeff m (outerRestrict F) =
      if ∀ s ∈ m.support, IsOuter s then MvPowerSeries.coeff m F else 0 := rfl

noncomputable def outerPart : Gram X X' →+* Gram X X' where
  toFun := outerRestrict
  map_zero' := by ext m; simp [coeff_outerRestrict]
  map_one' := by
    ext m
    rw [coeff_outerRestrict]
    by_cases hm : m = 0 <;> simp [hm, MvPowerSeries.coeff_one]
  map_add' F G := by
    ext m
    rw [coeff_outerRestrict, map_add, map_add, coeff_outerRestrict, coeff_outerRestrict]
    split_ifs <;> simp
  map_mul' F G := by
    ext m
    rw [coeff_outerRestrict, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
    simp only [coeff_outerRestrict]
    have e (p : (Sym2 (Leg X X') →₀ ℕ) × (Sym2 (Leg X X') →₀ ℕ))
        (hp : p ∈ Finset.antidiagonal m) :
        (∀ s ∈ m.support, IsOuter s) ↔
          (∀ s ∈ p.1.support, IsOuter s) ∧ (∀ s ∈ p.2.support, IsOuter s) := by
      have h : p.1 + p.2 = m := Finset.mem_antidiagonal.mp hp
      rw [← h, Finsupp.support_add_eq_union]
      constructor
      · intro h
        exact ⟨fun s hs => h s (Finset.mem_union_left _ hs),
          fun s hs => h s (Finset.mem_union_right _ hs)⟩
      · rintro ⟨h₁,h₂⟩ s hs
        rcases Finset.mem_union.mp hs with h | h
        · exact h₁ s h
        · exact h₂ s h
    by_cases hm : ∀ s ∈ m.support, IsOuter s
    · rw [ite_eq_left hm]
      apply Finset.sum_congr rfl
      intro p hp
      rcases (e p hp).mp hm with ⟨h₁,h₂⟩
      rw [ite_eq_left h₁, ite_eq_left h₂]
    · rw [ite_eq_right hm]
      symm
      apply Finset.sum_eq_zero
      intro p hp
      have hn : ¬((∀ s ∈ p.1.support, IsOuter s) ∧ (∀ s ∈ p.2.support, IsOuter s)) :=
        fun h => hm ((e p hp).mpr h)
      by_cases h₁ : ∀ s ∈ p.1.support, IsOuter s
      · rw [ite_eq_left h₁, ite_eq_right (fun h₂ => hn ⟨h₁,h₂⟩), mul_zero]
      · rw [ite_eq_right h₁, zero_mul]

theorem coeff_outerPart (F : Gram X X') (m : Sym2 (Leg X X') →₀ ℕ)
    (hm : ∀ s ∈ m.support, IsOuter s) :
    MvPowerSeries.coeff m (outerPart F) = MvPowerSeries.coeff m F := by
  change (if ∀ s ∈ m.support, IsOuter s then _ else 0) = _
  rw [ite_eq_left hm]

theorem outerPart_gramSum {ι : Type*} (F : ι → Gram X X') :
    outerPart (gramSum F) = gramSum (fun i => outerPart (F i)) := by
  ext m
  change (if ∀ s ∈ m.support, IsOuter s then (∑' i, MvPowerSeries.coeff m (F i)) else 0) =
    ∑' i, if ∀ s ∈ m.support, IsOuter s then MvPowerSeries.coeff m (F i) else 0
  split_ifs <;> simp

theorem outerPart_const (a : ℝ) : outerPart (MvPowerSeries.C a : Gram X X') =
    MvPowerSeries.C a := by
  ext m
  change (if ∀ s ∈ m.support, IsOuter s then MvPowerSeries.coeff m (MvPowerSeries.C a)
      else 0) = _
  by_cases hm : m = 0 <;> simp [hm, MvPowerSeries.coeff_C]

theorem outerPart_smul (a : ℝ) (F : Gram X X') :
    outerPart (a • F) = a • outerPart F := by
  rw [Algebra.smul_def, Algebra.smul_def]
  change outerPart (MvPowerSeries.C a * F) = MvPowerSeries.C a * outerPart F
  rw [map_mul, outerPart_const]

theorem outerPart_letter (a b : Leg X X') :
    outerPart (letter a b) = if IsOuter s(a,b) then letter a b else 0 := by
  have hX (s : Sym2 (Leg X X')) :
      outerPart (MvPowerSeries.X s : Gram X X') =
        if IsOuter s then MvPowerSeries.X s else 0 := by
    ext m
    change (if ∀ t ∈ m.support, IsOuter t then
        MvPowerSeries.coeff m (MvPowerSeries.X s) else 0) = _
    by_cases hm : m = Finsupp.single s 1
    · subst m
      by_cases h : IsOuter s <;> simp [h, MvPowerSeries.coeff_X]
    · by_cases h : IsOuter s <;> simp [h, hm, MvPowerSeries.coeff_X]
  cases a <;> cases b <;> simp [letter, letterPoly, hX, IsOuter]

end SigmaModel.FormalContraction

