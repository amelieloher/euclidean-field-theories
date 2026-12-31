module

public import SigmaModel.Proofs.Cost.LabelTwo.PlanePair
public import SigmaModel.Proofs.Cost.LabelTwo.Geometry

/-! Applying CostTwoExterior to both orders of the copied rotation pair, L4894–L4899. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.CostLabelTwo

open FormCalc

variable {n R : ℕ} [NeZero R] {β : ℝ} {Q : Finset (Site R R)} {m r : ℝ}
local notation "G" => Site R R
local notation "Ω" => Config G n
local notation "ν" => torusLaw β R R n
local notation "Field" => Ω → Idx G n 2 → ℝ

/-- Moment needed for the exterior estimate dominates the moment for the remainder. -/
theorem exteriorMoment_ge (p m : ℝ) (hp : 2 ≤ p) (hm : 1 < m) (hmp : m < p) :
    2 * m ≤ 2 / (m⁻¹ - 2 / (⌈4 * p⌉₊ : ℝ)) := by
  have hs : 4 * p ≤ (⌈4 * p⌉₊ : ℝ) := Nat.le_ceil _
  have hpos : 0 < (⌈4 * p⌉₊ : ℝ) := by linarith
  have hden : 0 < m⁻¹ - 2 / (⌈4 * p⌉₊ : ℝ) := by
    rw [inv_eq_one_div, sub_pos]
    apply (div_lt_div_iff₀ hpos (by linarith)).2
    linarith
  apply (le_div_iff₀ hden).2
  rw [mul_sub, mul_assoc, mul_inv_cancel₀ (by linarith : m ≠ 0), mul_one]
  exact sub_le_self _ (by positivity)

/-- The exterior input works with a finite family of aligned cells and arbitrary pair orders. -/
structure ExteriorCells (R N u : ℕ) (n : ℕ) [NeZero R] (β q : ℝ)
    (Q : Finset (Site R R)) where
  owner : Site R R → Fin N
  origin : Fin N → Site R R
  memCell : ∀ a x, x ∈ square (origin a) u ↔ owner x = a
  coeff : Fin N → Fin N → Config (Site R R) n → ℝ
  measurable : ∀ a b, Measurable (coeff a b)
  moment : ∀ a b, MemLp (coeff a b) (ENNReal.ofReal q) (torusLaw β R R n)
  valid : ∀ a b, (∃ η, coeff a b η ≠ 0) →
    a ≠ b ∧
    square (origin a - ((u : ZMod R), (u : ZMod R))) (3 * u) ⊆ Q ∧
    square (origin b - ((u : ZMod R), (u : ZMod R))) (3 * u) ⊆ Q ∧
    (∀ x ∈ square (origin a) u, ∀ y ∈ square (origin b) u, 10 * u ≤ siteMaxDist x y) ∧
    DependsOn (coeff a b) ((↑(square (origin a - ((u : ZMod R), (u : ZMod R))) (3 * u) ∪
      square (origin b - ((u : ZMod R), (u : ZMod R))) (3 * u)) : Set (Site R R))ᶜ)

private theorem pairing_add (T : PairTest n R β r m Q) (hn : 0 < n)
    (U W : Field) (hU : Measurable U) (hW : Measurable W)
    (hU' : MemLp (localArray Q U) 2 ν) (hW' : MemLp (localArray Q W) 2 ν) :
    costBoxPairing β Q T.weight (fun η I => U η I + W η I) T.test =
      costBoxPairing β Q T.weight U T.test + costBoxPairing β Q T.weight W T.test := by
  have h := T.pairing_sum hn (Finset.univ : Finset (Fin 2)) ![U, W]
    (by intro i _; fin_cases i <;> assumption)
    (by intro i _; fin_cases i <;> assumption)
  simpa [Fin.sum_univ_two] using h

/-- On a cell partition, the sum of wedges is the microscopic ordered-pair field. -/
private theorem pairField_eq_sum {N u : ℕ} {q : ℝ} (D : ExteriorCells R N u n β q Q)
    (A B : Matrix (Fin n) (Fin n) ℝ)
    (P : Finset (Fin N × Fin N)) (a : Fin N × Fin N → Ω → ℝ) (η : Ω) (I : Idx G n 2) :
    orderedPairField A B
      (fun x y η => if (D.owner x, D.owner y) ∈ P then a (D.owner x, D.owner y) η else 0)
        η I =
      ∑ z ∈ P, a z η * wedgeArr
        (fun xi => if xi.1 ∈ square (D.origin z.1) u then rotField A η xi.1 xi.2 else 0)
        (fun xi => if xi.1 ∈ square (D.origin z.2) u then rotField B η xi.1 xi.2 else 0) I := by
  classical
  have hsum (x y : G) (i j : Fin n) :
      (∑ z ∈ P, a z η * ((if D.owner x = z.1 then rotField A η x i else 0) *
        (if D.owner y = z.2 then rotField B η y j else 0))) =
        (if (D.owner x, D.owner y) ∈ P then a (D.owner x, D.owner y) η else 0) *
          rotField A η x i * rotField B η y j := by
    by_cases h : (D.owner x, D.owner y) ∈ P
    · rw [ite_eq_left h, Finset.sum_eq_single (D.owner x, D.owner y)]
      · simp [mul_assoc]
      · intro z _ hz
        have hne : D.owner x ≠ z.1 ∨ D.owner y ≠ z.2 := by
          by_contra! h'
          exact hz (Prod.ext h'.1.symm h'.2.symm)
        rcases hne with hne | hne <;> simp [hne]
      · simp [h]
    · rw [ite_eq_right h]
      simp only [zero_mul]
      apply Finset.sum_eq_zero
      intro z hz
      have hne : D.owner x ≠ z.1 ∨ D.owner y ≠ z.2 := by
        by_contra! h'
        have he : (D.owner x, D.owner y) = z := Prod.ext h'.1 h'.2
        exact h (he.symm ▸ hz)
      rcases hne with hne | hne <;> simp [hne]
  unfold orderedPairField
  simp only [wedgeArr, Bg.wedgeCoeffs, D.memCell, mul_sub, Finset.sum_sub_distrib]
  rw [hsum, hsum]

private theorem masked_measurable {N u : ℕ} {q : ℝ} (D : ExteriorCells R N u n β q Q)
    (P : Finset (Fin N × Fin N)) (a : Fin N × Fin N → Ω → ℝ)
    (ha : ∀ z, Measurable (a z)) (x y : G) :
    Measurable (fun η => if (D.owner x, D.owner y) ∈ P then a (D.owner x, D.owner y) η else 0) := by
  classical
  split_ifs
  · exact ha _
  · exact measurable_const

private theorem masked_memLp {N u : ℕ} {q : ℝ} (D : ExteriorCells R N u n β q Q)
    (P : Finset (Fin N × Fin N)) (a : Fin N × Fin N → Ω → ℝ)
    (ha : ∀ z, MemLp (a z) 2 ν) (x y : G) :
    MemLp (fun η => if (D.owner x, D.owner y) ∈ P then a (D.owner x, D.owner y) η else 0)
      2 ν := by
  classical
  split_ifs
  · exact ha _
  · simp

/-- Two ordered sectors contribute at most twice the bound of CostTwoExterior. -/
theorem exterior_ordered (hExt : CostTwoExterior.Stmt)
    (n L : ℕ) (hn : 3 ≤ n) (hL : 2 ≤ L) (p p₀ Cstar m : ℝ)
    (hp : 2 ≤ p) (hp₀ : 1 ≤ p₀) (hc : 0 ≤ Cstar) (hm : 1 < m) (hmp : m < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R l N : ℕ) [NeZero R], 3 ≤ R → L ^ l ∣ R →
      ∀ (β : ℝ) (B : ℕ → ℝ), 0 < β → 1 ≤ B l →
      (∀ i ≤ l, IsRemaining n β ((L : ℝ) ^ i) (B i)) →
      (∀ i ≤ l, ∀ a : Site R R,
        eLpNorm (traceRatio (n := n) β ((L : ℝ) ^ i * B i ^ (-p₀)) a (L ^ i))
          (⌈4 * p⌉₊ : ℝ≥0∞) (torusLaw β R R n) ≤ ENNReal.ofReal (B i ^ Cstar * (B i / β))) →
      ∀ (Q : Finset (Site R R)) (r : ℝ), (L : ℝ) ^ l ≤ r →
      let q := 2 / (m⁻¹ - 2 / (⌈4 * p⌉₊ : ℝ))
      ∀ (T : PairTest n R β r m Q) (D : ExteriorCells R N (L ^ l) n β q Q),
        ∀ τ σ : Bg.RotPlane n,
        |costBoxPairing β Q T.weight
          (orderedPairField (planeGen τ.1.1 τ.1.2) (planeGen σ.1.1 σ.1.2)
            (fun x y => D.coeff (D.owner x) (D.owner y))) T.test| ≤
          C * ((L : ℝ) ^ l) ^ 2 * (B l / β) * B l ^ Cstar *
            Real.sqrt (∑ z : Fin N × Fin N,
              (lpNorm (D.coeff z.1 z.2) (ENNReal.ofReal q) (torusLaw β R R n)) ^ 2) := by
  classical
  obtain ⟨C, hC, hE⟩ := hExt n L hn hL p p₀ Cstar m hp hp₀ hc hm hmp
  refine ⟨2 * C, by positivity, ?_⟩
  intro R l N _ hR hd β B hβ hBl hB htrace Q r hr q T D τ σ
  let A := planeGen τ.1.1 τ.1.2
  let B' := planeGen σ.1.1 σ.1.2
  let P := Finset.univ.filter fun z : Fin N × Fin N => z.1 < z.2 ∧ ∃ η, D.coeff z.1 z.2 η ≠ 0
  let P' := Finset.univ.filter fun z : Fin N × Fin N => z.1 < z.2 ∧ ∃ η, D.coeff z.2 z.1 η ≠ 0
  let a (z : Fin N × Fin N) := D.coeff z.1 z.2
  let a' (z : Fin N × Fin N) := - D.coeff z.2 z.1
  let U := orderedPairField A B'
    (fun x y η => if (D.owner x, D.owner y) ∈ P then a (D.owner x, D.owner y) η else 0)
  let W := orderedPairField B' A
    (fun x y η => if (D.owner x, D.owner y) ∈ P' then a' (D.owner x, D.owner y) η else 0)
  have hdisj (i j : Fin N) (hne : i ≠ j) :
      Disjoint (square (D.origin i) (L ^ l)) (square (D.origin j) (L ^ l)) :=
    Finset.disjoint_left.mpr fun x hx hy => hne
      (((D.memCell i x).1 hx).symm.trans ((D.memCell j x).1 hy))
  have hq : 2 ≤ q := by linarith only [exteriorMoment_ge p m hp hm hmp, hm]
  have h2 (z : Fin N × Fin N) : MemLp (a z) 2 (torusLaw β R R n) :=
    (D.moment _ _).mono_exponent (by simpa using ENNReal.ofReal_le_ofReal hq)
  have h2' (z : Fin N × Fin N) : MemLp (a' z) 2 (torusLaw β R R n) :=
    (h2 (z.2, z.1)).neg
  have hu := hE R l N hR hd β B hβ hBl hB htrace Q D.origin hdisj P
    (fun z hz => by
      obtain ⟨hz, hactive⟩ := (Finset.mem_filter.mp hz).2
      obtain ⟨_, h1, h2, h3, _⟩ := D.valid z.1 z.2 hactive
      exact ⟨hz, h1, h2, h3⟩)
    A B' (plane_skew τ) (plane_skew σ) (plane_unit τ).le (plane_unit σ).le a
    (fun z hz => ⟨D.measurable _ _, D.moment _ _,
      (D.valid _ _ (Finset.mem_filter.mp hz).2.2).2.2.2.2⟩)
    r (by exact_mod_cast hr) T.weight T.exterior T.test T.measurable T.isClass T.energy
  have hw := hE R l N hR hd β B hβ hBl hB htrace Q D.origin hdisj P'
    (fun z hz => by
      obtain ⟨hz, hactive⟩ := (Finset.mem_filter.mp hz).2
      obtain ⟨_, h1, h2, h3, _⟩ := D.valid z.2 z.1 hactive
      refine ⟨hz, h2, h1, fun x hx y hy => ?_⟩
      rw [ScreenChains.maxDist_comm x y]
      exact h3 y hy x hx)
    B' A (plane_skew σ) (plane_skew τ) (plane_unit σ).le (plane_unit τ).le a'
    (fun z hz => by
      have hd := (D.valid _ _ (Finset.mem_filter.mp hz).2.2).2.2.2.2
      refine ⟨(D.measurable _ _).neg, (D.moment _ _).neg, ?_⟩
      intro η ζ he
      exact congrArg Neg.neg (hd (by simpa [Finset.union_comm] using he)))
    r (by exact_mod_cast hr) T.weight T.exterior T.test T.measurable T.isClass T.energy
  simp only [Nat.cast_pow] at hu hw
  have hU : U = fun η I => ∑ z ∈ P, a z η * wedgeArr
      (fun xi => if xi.1 ∈ square (D.origin z.1) (L ^ l) then rotField A η xi.1 xi.2 else 0)
      (fun xi => if xi.1 ∈ square (D.origin z.2) (L ^ l) then rotField B' η xi.1 xi.2 else 0) I :=
    funext fun η => funext fun I => pairField_eq_sum D A B' P a η I
  have hW : W = fun η I => ∑ z ∈ P', a' z η * wedgeArr
      (fun xi => if xi.1 ∈ square (D.origin z.1) (L ^ l) then rotField B' η xi.1 xi.2 else 0)
      (fun xi => if xi.1 ∈ square (D.origin z.2) (L ^ l) then rotField A η xi.1 xi.2 else 0) I :=
    funext fun η => funext fun I => pairField_eq_sum D B' A P' a' η I
  have hdecomp : orderedPairField A B' (fun x y => D.coeff (D.owner x) (D.owner y)) =
      fun η I => U η I + W η I := by
    have hsplit (x y : Site R R) (η : Config (Site R R) n) :
        D.coeff (D.owner x) (D.owner y) η =
          (if (D.owner x, D.owner y) ∈ P then a (D.owner x, D.owner y) η else 0) -
          (if (D.owner y, D.owner x) ∈ P' then a' (D.owner y, D.owner x) η else 0) := by
      by_cases hz : D.coeff (D.owner x) (D.owner y) η = 0
      · simp [a, a', hz]
      · have hactive := D.valid _ _ ⟨η, hz⟩
        have hn := hactive.1
        rcases lt_or_gt_of_ne hn with hlt | hgt
        · simp [P, P', a, a', hlt, not_lt_of_ge hlt.le, show ∃ q,
            D.coeff (D.owner x) (D.owner y) q ≠ 0 from ⟨η, hz⟩]
        · simp [P, P', a, a', hgt, not_lt_of_ge hgt.le, show ∃ q,
            D.coeff (D.owner x) (D.owner y) q ≠ 0 from ⟨η, hz⟩]
    funext η I
    dsimp only [U, W, orderedPairField]
    rw [hsplit (I 0).1 (I 1).1 η, hsplit (I 1).1 (I 0).1 η]
    ring
  rw [hdecomp, pairing_add T (by omega) U W
    (orderedPairField_measurable _ _ _ (masked_measurable D P a fun _ => D.measurable _ _))
    (orderedPairField_measurable _ _ _ (masked_measurable D P' a' fun _ =>
      (D.measurable _ _).neg))
    (orderedPairField_memLp τ σ _ (masked_measurable D P a fun _ => D.measurable _ _)
      (masked_memLp D P a h2))
    (orderedPairField_memLp σ τ _ (masked_measurable D P' a' fun _ => (D.measurable _ _).neg)
      (masked_memLp D P' a' h2'))]
  have hpos : 0 ≤ C * ((L : ℝ) ^ l) ^ 2 * (B l / β) * B l ^ Cstar := by positivity
  let M := ∑ z : Fin N × Fin N, (lpNorm (a z) (ENNReal.ofReal q) (torusLaw β R R n)) ^ 2
  have ha : (∑ z ∈ P, (lpNorm (a z) (ENNReal.ofReal q) (torusLaw β R R n)) ^ 2) ≤ M :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  have ha' : (∑ z ∈ P', (lpNorm (a' z) (ENNReal.ofReal q) (torusLaw β R R n)) ^ 2) ≤ M := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => sq_nonneg _)).trans ?_
    simp only [a', lpNorm_neg]
    exact le_of_eq ((Equiv.prodComm (Fin N) (Fin N)).sum_comp
      (fun z => (lpNorm (a z) (ENNReal.ofReal q) (torusLaw β R R n)) ^ 2))
  have hu' : |costBoxPairing β Q T.weight U T.test| ≤
      C * ((L : ℝ) ^ l) ^ 2 * (B l / β) * B l ^ Cstar * Real.sqrt M := by
    rw [hU]
    exact hu.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ha) hpos)
  have hw' : |costBoxPairing β Q T.weight W T.test| ≤
      C * ((L : ℝ) ^ l) ^ 2 * (B l / β) * B l ^ Cstar * Real.sqrt M := by
    rw [hW]
    exact hw.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ha') hpos)
  exact (abs_add_le _ _).trans ((add_le_add hu' hw').trans_eq (by dsimp [M, a]; ring))

end SigmaModel.CostLabelTwo
