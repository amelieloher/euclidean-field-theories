module

public import SigmaModel.Proofs.Step.FormalContraction.RelativePoly
public import SigmaModel.Statements.Step.FormalSums

/-!
# The diagonal of the old-polynomial expansion
L1970–L1972. At its own order a family enters a single expectation
with only the first-order relative-spin arguments.
-/

@[expose] public section

namespace SigmaModel.FormalContraction

open Classical

variable {X X' : Type} [AddCommGroup X] [AddCommGroup X']

omit [AddCommGroup X] [AddCommGroup X'] in
theorem gramSum_sub {ι : Type*} (F G : ι → Gram X X')
    (hF : Gram.SummableFamily F) (hG : Gram.SummableFamily G) :
    gramSum F - gramSum G = gramSum (fun i => F i - G i) := by
  ext m
  simp only [map_sub, coeff_gramSum]
  exact ((hF m).of_abs.tsum_sub (hG m).of_abs).symm

omit [AddCommGroup X] [AddCommGroup X'] in
theorem gramMean_sub (n : ℕ) (C : X → X → ℝ) (F G : Gram X X')
    (hF : F.HasMean n C) (hG : G.HasMean n C) :
    gramMean n C F - gramMean n C G = gramMean n C (F - G) := by
  unfold gramMean
  rw [gramSum_sub _ _ hF hG]
  congr 1
  funext m
  rw [map_sub, sub_smul]

noncomputable def oldSlot (I : FormalInput X X') (Y : X') (p : ℕ × ℕ) : Formal X X' :=
  formalG ^ (2 + 2*p.1 - 2*p.2) * formalSum (fun o => I.siteWeight Y o •
    formalSum fun r : Fin p.2 → Site 0 0 × Site 0 0 => I.poly p.1 p.2 r • I.polyAt o r)

noncomputable def leadingSlot (I : FormalInput X X') (Y : X') (p : ℕ × ℕ)
    (a : (Fin p.2 → Site 0 0 × Site 0 0) → ℝ) : Gram X X' :=
  gramSum fun o => I.siteWeight Y o • gramSum fun r => a r • leadingPoly I o r

noncomputable def predictionSlot (I : FormalInput X X') (Y : X') (p : ℕ × ℕ)
    (a : (Fin p.2 → Site 0 0 × Site 0 0) → ℝ) : Gram X X' :=
  gramSum fun o => I.siteWeight Y o • gramSum fun r => a r • predictionPoly I o r

theorem leadingSlot_outer (I : FormalInput X X') (Y : X') (p : ℕ × ℕ)
    (a : (Fin p.2 → Site 0 0 × Site 0 0) → ℝ) :
    outerPart (leadingSlot I Y p a) = predictionSlot I Y p a := by
  simp [leadingSlot, predictionSlot, outerPart_gramSum, outerPart_smul, leadingPoly_outer]

theorem leadingSlot_degree (I : FormalInput X X') (Y : X') (p : ℕ × ℕ)
    (a : (Fin p.2 → Site 0 0 × Site 0 0) → ℝ) :
    DegreeLe (leadingSlot I Y p a) (2*p.2) := by
  apply degree_gramSum
  intro o
  apply degree_smul
  apply degree_gramSum
  intro r
  exact degree_smul (leadingPoly_degree I o r) _

private theorem exponent_diff (I : FormalInput X X') (a : PolyCoef) (Y : X') :
    I.exponentAt Y - ({I with poly := a} : FormalInput X X').exponentAt Y =
      -(∑ p ∈ polyOrders, (oldSlot I Y p - oldSlot {I with poly := a} Y p)) := by
  let J : FormalInput X X' := {I with poly := a}
  change I.exponentAt Y - J.exponentAt Y =
    -(∑ p ∈ polyOrders, (oldSlot I Y p - oldSlot J Y p))
  have hSite : J.siteWeight = I.siteWeight := rfl
  have hBond : J.bondWeight = I.bondWeight := rfl
  have hNormal : J.normalWeight = I.normalWeight := rfl
  have hRow : J.rowWeight = I.rowWeight := rfl
  have hChart : J.chart = I.chart := rfl
  have hMean : J.mean = I.mean := rfl
  have hCross : J.crossTerm = I.crossTerm := rfl
  have hDefect : J.defectTerm = I.defectTerm := rfl
  have hNormalTerm : J.normalTerm = I.normalTerm := rfl
  have hPhysical : J.physical = I.physical := rfl
  have hFull : J.full = I.full := rfl
  have hOffset : J.offset = I.offset := rfl
  have hResidual : J.residual = I.residual := rfl
  have hRadial : J.covRadial = I.covRadial := rfl
  have hTangent : J.tangentForm = I.tangentForm := rfl
  unfold FormalInput.exponentAt oldSlot
  rw [Finset.sum_sub_distrib]
  simp only [hSite, hBond, hNormal, hRow, hChart, hMean, hCross, hDefect, hNormalTerm,
    hPhysical, hFull, hOffset, hResidual, hRadial, hTangent]
  abel

private theorem oldSlot_eq (I : FormalInput X X') (a : PolyCoef) (p : ℕ × ℕ)
    (h : I.poly p.1 p.2 = a p.1 p.2) (Y : X') :
    oldSlot I Y p = oldSlot {I with poly := a} Y p := by
  unfold oldSlot
  simp only [h]
  rfl

private theorem oldSlot_start (I : FormalInput X X') (p : ℕ × ℕ) (hp : p ∈ polyOrders)
    (hSpin0 : ∀ x a, PowerSeries.coeff 0 (I.fineSpin x a) = if a = .pole then 1 else 0)
    (hSpin1 : ∀ x a, PowerSeries.coeff 1 (I.fineSpin x a) = spinFirst I x a)
    (Y : X') (j : ℕ) (hj : j < 2 + 2*p.1) :
    PowerSeries.coeff j (oldSlot I Y p) = 0 := by
  have h (o : X) (r : Fin p.2 → Site 0 0 × Site 0 0) :=
    polyAt_jet I hSpin0 hSpin1 o r
  have he : (2 + 2*p.1 - 2*p.2) + 2*p.2 = 2 + 2*p.1 := by
    simp only [polyOrders, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl <;> decide
  unfold oldSlot formalG
  rw [PowerSeries.coeff_X_pow_mul']
  split_ifs with hle
  · have hlt : j - (2 + 2*p.1 - 2*p.2) < 2*p.2 := by omega
    simp only [coeff_formalSum, PowerSeries.coeff_smul, (h _ _).1 _ hlt,
      smul_zero, gramSum_zero]
  · rfl

private theorem oldSlot_leading (I : FormalInput X X') (p : ℕ × ℕ) (hp : p ∈ polyOrders)
    (hSpin0 : ∀ x a, PowerSeries.coeff 0 (I.fineSpin x a) = if a = .pole then 1 else 0)
    (hSpin1 : ∀ x a, PowerSeries.coeff 1 (I.fineSpin x a) = spinFirst I x a)
    (Y : X') :
    PowerSeries.coeff (2 + 2*p.1) (oldSlot I Y p) =
      leadingSlot I Y p (I.poly p.1 p.2) := by
  have he : (2 + 2*p.1 - 2*p.2) + 2*p.2 = 2 + 2*p.1 := by
    simp only [polyOrders, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl <;> decide
  have h (o : X) (r : Fin p.2 → Site 0 0 × Site 0 0) :=
    (polyAt_jet I hSpin0 hSpin1 o r).2
  unfold oldSlot formalG leadingSlot
  rw [PowerSeries.coeff_X_pow_mul', ite_eq_left (by omega), show
    2 + 2*p.1 - (2 + 2*p.1 - 2*p.2) = 2*p.2 by omega]
  simp only [coeff_formalSum, PowerSeries.coeff_smul, h]

theorem term_diff (I : FormalInput X X') (a : PolyCoef) (Y : X') (k : ℕ)
    (hSpin0 : ∀ x a, PowerSeries.coeff 0 (I.fineSpin x a) = if a = .pole then 1 else 0)
    (hSpin1 : ∀ x a, PowerSeries.coeff 1 (I.fineSpin x a) = spinFirst I x a)
    (hearlier : ∀ p ∈ polyOrders, p.1 < k → I.poly p.1 p.2 = a p.1 p.2) :
    I.term (2*k) Y - ({I with poly := a} : FormalInput X X').term (2*k) Y =
      -(∑ p ∈ polyOrders.filter (fun p => p.1 = k),
        (leadingSlot I Y p (I.poly p.1 p.2) - leadingSlot I Y p (a p.1 p.2))) := by
  let J : FormalInput X X' := {I with poly := a}
  have hJ0 : ∀ x a, PowerSeries.coeff 0 (J.fineSpin x a) = if a = .pole then 1 else 0 :=
    hSpin0
  have hJ1 : ∀ x a, PowerSeries.coeff 1 (J.fineSpin x a) = spinFirst J x a := hSpin1
  change PowerSeries.coeff (2*k+2) (I.exponentAt Y) -
    PowerSeries.coeff (2*k+2) (J.exponentAt Y) = _
  rw [← map_sub, exponent_diff, map_neg, map_sum, Finset.sum_filter]
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  rcases lt_trichotomy p.1 k with h|h|h
  · rw [oldSlot_eq I a p (hearlier p hp h), sub_self, map_zero, ite_eq_right h.ne]
  · rw [ite_eq_left h, map_sub, add_comm, ← h, oldSlot_leading I p hp hSpin0 hSpin1 Y,
      oldSlot_leading J p hp hJ0 hJ1 Y]
    rfl
  · rw [ite_eq_right h.ne', map_sub,
      oldSlot_start I p hp hSpin0 hSpin1 Y _ (by omega),
      oldSlot_start J p hp hJ0 hJ1 Y _ (by omega), sub_self]

theorem leadingSlot_zero (I : FormalInput X X') (Y : X') (p : ℕ × ℕ) :
    leadingSlot I Y p 0 = 0 := by
  simp [leadingSlot, gramSum_zero]

theorem leadingSlot_sub (I : FormalInput X X') (Y : X') (p : ℕ × ℕ)
    (a b : (Fin p.2 → Site 0 0 × Site 0 0) → ℝ)
    (S : Finset X) (hS : ∀ o ∉ S, I.siteWeight Y o = 0)
    (ha : ∀ o, Gram.SummableFamily fun r => a r • leadingPoly I o r)
    (hb : ∀ o, Gram.SummableFamily fun r => b r • leadingPoly I o r) :
    leadingSlot I Y p a - leadingSlot I Y p b = leadingSlot I Y p (a - b) := by
  unfold leadingSlot
  have hsum (a : (Fin p.2 → Site 0 0 × Site 0 0) → ℝ) :
      (gramSum fun o => I.siteWeight Y o • gramSum fun r => a r • leadingPoly I o r) =
        ∑ o ∈ S, I.siteWeight Y o • gramSum fun r => a r • leadingPoly I o r :=
    gramSum_finset _ S (fun o ho => by rw [hS o ho, zero_smul])
  rw [hsum, hsum, hsum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro o _
  rw [← smul_sub, gramSum_sub _ _ (ha o) (hb o)]
  congr 1
  congr 1
  funext r
  rw [Pi.sub_apply, sub_smul]

theorem leadingSlot_summable (I : FormalInput X X') (p : ℕ × ℕ) (hp : p ∈ polyOrders)
    (hSpin0 : ∀ x a, PowerSeries.coeff 0 (I.fineSpin x a) = if a = .pole then 1 else 0)
    (hSpin1 : ∀ x a, PowerSeries.coeff 1 (I.fineSpin x a) = spinFirst I x a)
    (hSum : ∀ o, Formal.SummableThrough 7
      (fun r : Fin p.2 → Site 0 0 × Site 0 0 => I.poly p.1 p.2 r • I.polyAt o r))
    (o : X) : Gram.SummableFamily fun r => I.poly p.1 p.2 r • leadingPoly I o r := by
  have h2 : 2*p.2 ≤ 7 := by
    simp only [polyOrders, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl <;> decide
  intro m
  have h := hSum o (2*p.2) h2 m
  simpa only [PowerSeries.coeff_smul, (polyAt_jet I hSpin0 hSpin1 o _).2] using h

theorem term2_same (I : FormalInput X X') (a : PolyCoef)
    (hSpin0 : ∀ x a, PowerSeries.coeff 0 (I.fineSpin x a) = if a = .pole then 1 else 0)
    (hSpin1 : ∀ x a, PowerSeries.coeff 1 (I.fineSpin x a) = spinFirst I x a)
    (hSame : ∀ p ∈ polyOrders, p.1 = 1 → I.poly p.1 p.2 = a p.1 p.2) (Y : X') :
    I.term 2 Y = ({I with poly := a} : FormalInput X X').term 2 Y := by
  have h := term_diff I a Y 1 hSpin0 hSpin1 (fun p hp h => by
    simp only [polyOrders, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl <;> omega)
  have hz : (∑ p ∈ polyOrders.filter (fun p => p.1 = 1),
        (leadingSlot I Y p (I.poly p.1 p.2) - leadingSlot I Y p (a p.1 p.2))) = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    rw [hSame p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2, sub_self]
  rw [hz, neg_zero] at h
  exact sub_eq_zero.mp h

omit [AddCommGroup X] [AddCommGroup X'] in
theorem gramMean_neg (n : ℕ) (C : X → X → ℝ) (F : Gram X X') :
    gramMean n C (-F) = -(gramMean n C F) := by
  ext m
  simp only [gramMean, coeff_gramSum, map_neg, neg_smul, tsum_neg]

theorem second_difference (I : FormalInput X X') (a : PolyCoef) (Y : X')
    (hI : (I.term 2 Y).HasMean I.n I.ops.cov)
    (hJ : (({I with poly := a} : FormalInput X X').term 2 Y).HasMean I.n I.ops.cov) :
    I.second Y - ({I with poly := a} : FormalInput X X').second Y =
      gramMean I.n I.ops.cov
        (-(I.term 2 Y - ({I with poly := a} : FormalInput X X').term 2 Y)) := by
  unfold FormalInput.second FormalInput.avgNoise
  rw [gramMean_neg, ← gramMean_sub _ _ _ _ hI hJ]
  abel

theorem fourth_difference (I : FormalInput X X') (a : PolyCoef) (Y : X')
    (hSame : ∀ Z, I.term 2 Z = ({I with poly := a} : FormalInput X X').term 2 Z)
    (hI : (I.term 4 Y).HasMean I.n I.ops.cov)
    (hJ : (({I with poly := a} : FormalInput X X').term 4 Y).HasMean I.n I.ops.cov) :
    I.fourth Y - ({I with poly := a} : FormalInput X X').fourth Y =
      gramMean I.n I.ops.cov
        (-(I.term 4 Y - ({I with poly := a} : FormalInput X X').term 4 Y)) := by
  unfold FormalInput.fourth FormalInput.avgNoise
  simp only [← hSame]
  rw [gramMean_neg, ← gramMean_sub _ _ _ _ hI hJ]
  abel

private theorem rank_of_order {p q : ℕ × ℕ} (hp : p ∈ polyOrders) (hq : q ∈ polyOrders)
    (h : q.1 < p.1 ∨ q.1 = p.1 ∧ p.2 < q.2) : polyRank q < polyRank p := by
  simp only [polyOrders, Finset.mem_insert, Finset.mem_singleton] at hp hq
  rcases hp with rfl|rfl|rfl|rfl|rfl <;>
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> simp_all [polyRank]

/-- The coefficient family on the diagonal is the prediction substitution. -/
theorem diagonal_mean_family (I : FormalInput Lattice Lattice) (a : PolyCoef)
    (Y : Lattice) (p : ℕ × ℕ) (hp : p ∈ polyOrders)
    (hSpin0 : ∀ x a, PowerSeries.coeff 0 (I.fineSpin x a) = if a = .pole then 1 else 0)
    (hSpin1 : ∀ x a, PowerSeries.coeff 1 (I.fineSpin x a) = spinFirst I x a)
    (hEarlier : ∀ q ∈ polyOrders, polyRank q < polyRank p →
      I.poly q.1 q.2 = a q.1 q.2)
    (S : Finset Lattice) (hS : ∀ o ∉ S, I.siteWeight Y o = 0)
    (hSumI : ∀ o q, q ∈ polyOrders → Formal.SummableThrough 7
      (fun r : Fin q.2 → Site 0 0 × Site 0 0 => I.poly q.1 q.2 r • I.polyAt o r))
    (hSumA : ∀ o q, q ∈ polyOrders → Formal.SummableThrough 7
      (fun r : Fin q.2 → Site 0 0 × Site 0 0 => a q.1 q.2 r • I.polyAt o r)) :
    coefFamily p.2 (gramMean I.n I.ops.cov
      (-(I.term (2*p.1) Y - ({I with poly := a} : FormalInput Lattice Lattice).term
        (2*p.1) Y))) =
      coefFamily p.2 (predictionSlot I Y p (I.poly p.1 p.2 - a p.1 p.2)) := by
  let J : FormalInput Lattice Lattice := {I with poly := a}
  have hearlier q hq h := hEarlier q hq (rank_of_order hp hq (.inl h))
  have hJ0 : ∀ x a, PowerSeries.coeff 0 (J.fineSpin x a) = if a = .pole then 1 else 0 :=
    hSpin0
  have hJ1 : ∀ x a, PowerSeries.coeff 1 (J.fineSpin x a) = spinFirst J x a := hSpin1
  rw [term_diff I a Y p.1 hSpin0 hSpin1 hearlier, neg_neg]
  let T := polyOrders.filter (fun q => q.1 = p.1)
  let F := fun q : ℕ × ℕ => leadingSlot I Y q (I.poly q.1 q.2 - a q.1 q.2)
  have hF : (∑ q ∈ T, (leadingSlot I Y q (I.poly q.1 q.2) -
      leadingSlot I Y q (a q.1 q.2))) = ∑ q ∈ T, F q := by
    apply Finset.sum_congr rfl
    intro q hq
    have hq' := (Finset.mem_filter.mp hq).1
    exact leadingSlot_sub I Y q _ _ S hS
      (leadingSlot_summable I q hq' hSpin0 hSpin1 (fun o => hSumI o q hq'))
      (leadingSlot_summable J q hq' hJ0 hJ1 (fun o => hSumA o q hq'))
  rw [hF]
  have hz (q : ℕ × ℕ) (hq : q ∈ T) (hlt : p.2 < q.2) : F q = 0 := by
    have hq' := Finset.mem_filter.mp hq
    have he := hEarlier q hq'.1 (rank_of_order hp hq'.1 (.inr ⟨hq'.2,hlt⟩))
    simp [F, he, leadingSlot_zero]
  have hDeg : DegreeLe (∑ q ∈ T, F q) (2*p.2) := by
    apply degree_sum
    intro q hq
    by_cases h : q.2 ≤ p.2
    · exact degree_mono (leadingSlot_degree I Y q _) (Nat.mul_le_mul_left _ h)
    · rw [hz q hq (by omega)]
      exact degree_zero _
  funext r
  unfold coefFamily
  rw [mean_top_coeff I.n I.ops.cov _ (2*p.2) hDeg _
    (outerDegree_pairMonomial p.2 r) (pairMonomial_outer p.2 r)]
  congr 1
  rw [map_sum, Finset.sum_eq_single p]
  · rw [← coeff_outerPart _ _ (pairMonomial_outer p.2 r), show outerPart (F p) =
      predictionSlot I Y p (I.poly p.1 p.2 - a p.1 p.2) from leadingSlot_outer _ _ _ _]
  · intro q hq hne
    have hq' := Finset.mem_filter.mp hq
    by_cases h : p.2 < q.2
    · rw [hz q hq h, map_zero]
    · have hlt : q.2 < p.2 := by
        have hne' : q.2 ≠ p.2 := fun he => hne (Prod.ext hq'.2 he)
        omega
      by_contra hn
      have hd := leadingSlot_degree I Y q _ _ hn
      have hl := outerDegree_le_legDegree (pairMonomial r)
      rw [outerDegree_pairMonomial] at hl
      omega
  · intro h
    exact False.elim (h (Finset.mem_filter.mpr ⟨hp,rfl⟩))

omit [AddCommGroup X] [AddCommGroup X'] in
theorem formalSum_smul {ι : Type*} (t : ℝ) (F : ι → Formal X X') :
    t • formalSum F = formalSum (fun i => t • F i) := by
  apply PowerSeries.ext
  intro j
  ext m
  simp only [PowerSeries.coeff_smul, coeff_formalSum, MvPowerSeries.coeff_smul,
    coeff_gramSum, tsum_mul_left]

private theorem oldSlot_zero (I : FormalInput X X') (Y : X') (p : ℕ × ℕ) :
    oldSlot {I with poly := 0} Y p = 0 := by
  apply PowerSeries.ext
  intro j
  unfold oldSlot
  have hz : (formalSum fun o =>
      ({I with poly := 0} : FormalInput X X').siteWeight Y o •
        formalSum (fun r : Fin p.2 → Site 0 0 × Site 0 0 =>
          (0 : ℝ) • ({I with poly := 0} : FormalInput X X').polyAt o r)) = 0 := by
    apply PowerSeries.ext
    intro k
    simp only [coeff_formalSum, PowerSeries.coeff_smul, zero_smul, map_zero,
      gramSum_zero, smul_zero]
  rw [show (formalSum fun o =>
      ({I with poly := 0} : FormalInput X X').siteWeight Y o •
        formalSum (fun r : Fin p.2 → Site 0 0 × Site 0 0 =>
          ({I with poly := 0} : FormalInput X X').poly p.1 p.2 r •
            ({I with poly := 0} : FormalInput X X').polyAt o r)) = 0 from hz,
    mul_zero, map_zero]

private theorem oldSlot_scale (I : FormalInput X X') (t : ℝ) (Y : X') (p : ℕ × ℕ) :
    oldSlot {I with poly := t • I.poly} Y p = t • oldSlot I Y p := by
  unfold oldSlot
  have hSite : ({I with poly := t • I.poly} : FormalInput X X').siteWeight =
      I.siteWeight := rfl
  have hPoly (o : X) (r : Fin p.2 → Site 0 0 × Site 0 0) :
      ({I with poly := t • I.poly} : FormalInput X X').polyAt o r = I.polyAt o r := rfl
  simp only [hSite, hPoly, Pi.smul_apply, smul_eq_mul]
  rw [← Algebra.mul_smul_comm, formalSum_smul]
  congr 1
  congr 1
  funext o
  rw [smul_comm t, formalSum_smul t]
  congr 1
  congr 1
  funext r
  rw [smul_smul]

theorem term_scale (I : FormalInput X X') (t : ℝ) (j : ℕ) (Y : X') :
    ({I with poly := t • I.poly} : FormalInput X X').term j Y =
      ({I with poly := 0} : FormalInput X X').term j Y +
        t • (I.term j Y - ({I with poly := 0} : FormalInput X X').term j Y) := by
  let J : FormalInput X X' := {I with poly := t • I.poly}
  let Z : FormalInput X X' := {I with poly := 0}
  have hJ := exponent_diff J 0 Y
  have hI := exponent_diff I 0 Y
  change J.exponentAt Y - Z.exponentAt Y =
    -(∑ p ∈ polyOrders, (oldSlot J Y p - oldSlot Z Y p)) at hJ
  simp only [oldSlot_zero I, sub_zero] at hI hJ
  have he : J.exponentAt Y - Z.exponentAt Y = t • (I.exponentAt Y - Z.exponentAt Y) := by
    rw [hJ,hI, smul_neg, Finset.smul_sum]
    simp only [J, Z, oldSlot_scale, oldSlot_zero, sub_zero]
  have hh := congrArg (PowerSeries.coeff (j+2)) he
  simp only [map_sub, PowerSeries.coeff_smul] at hh
  change PowerSeries.coeff (j+2) (J.exponentAt Y) = _
  unfold FormalInput.term
  rw [← hh]
  abel

end SigmaModel.FormalContraction
