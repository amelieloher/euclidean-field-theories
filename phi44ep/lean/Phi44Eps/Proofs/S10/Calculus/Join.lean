module

public import Phi44Eps.Statements.S10.Calculus
import Phi44Eps.Proofs.S10.Calculus.JoinForm
import Phi44Eps.Proofs.S10.Calculus.Weights

/-!
# Lemma 10.6 (i): the join

Paper `paper/phi44eps.tex`, line 3571 (statement) and 3598–3602 (proof): `‖𝒥_B(μ,μ')‖ ≤ C‖μ‖‖μ'‖`. Both forms in `configForm_join_le` are localised. Then one integrates over the centres `a`, over
the configuration `b'` relative to `c`, over `c`, and over `b`.
-/

noncomputable section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs

open KernelNorm

variable {n : ℕ}

/-- The points of the join that belong to the labels `1,…,n`. -/
private def joinCentres (B : Finset (Fin n)) (b : Fin (#B + 1) → Space) (b' : Fin (#Bᶜ + 1) → Space) : Fin n → Space :=
  fun i => if i ∈ B then pointAt b (rank B i) else pointAt b' (rank Bᶜ i)

private theorem measurable_joinCentres (B : Finset (Fin n)) :
    Measurable fun p : (Fin (#B + 1) → Space) × (Fin (#Bᶜ + 1) → Space) => joinCentres B p.1 p.2 := by
  refine Measurable.of_eval fun i => ?_
  unfold joinCentres
  split_ifs
  · exact (measurable_pointAt _).comp measurable_fst
  · exact (measurable_pointAt _).comp measurable_snd

private theorem joinCentres_add (B : Finset (Fin n)) (b : Fin (#B + 1) → Space) (b' : Fin (#Bᶜ + 1) → Space) (x : Space) :
    joinCentres B (fun k => b k + x) (fun k => b' k + x) = fun i => joinCentres B b b' i + x := by
  funext i
  unfold joinCentres
  split_ifs with h
  · have h1 := (rank_lt h).trans (Nat.lt_succ_self _)
    rw [pointAt_of_lt _ h1, pointAt_of_lt _ h1]
  · have h1 := (rank_lt (Finset.mem_compl.2 h)).trans (Nat.lt_succ_self _)
    rw [pointAt_of_lt _ h1, pointAt_of_lt _ h1]

/-- The product of the weights of the localised unit tests with labels in `S`. -/
private def sideWeight (S : Finset (Fin n)) (K : ℝ) (a : Fin n → Space) (b : Fin (#S + 1) → Space) : ℝ≥0∞ :=
  ∏ i ∈ S, ENNReal.ofReal (K * nearOne (a i) (pointAt b (rank S i)))

private theorem sideWeight_mul (B : Finset (Fin n)) (K : ℝ) (a : Fin n → Space) (b : Fin (#B + 1) → Space) (b' : Fin (#Bᶜ + 1) → Space) :
    sideWeight B K a b * sideWeight Bᶜ K a b' = ENNReal.ofReal K ^ n * near (joinCentres B b b') a := by
  rw [← prod_nearOne, ← Finset.prod_mul_prod_compl B, sideWeight, sideWeight]
  congr 1
  · exact Finset.prod_congr rfl fun i hi => by simp only [joinCentres, hi, ite_true]
  · exact Finset.prod_congr rfl fun i hi => by simp only [joinCentres, Finset.mem_compl.1 hi, ite_false]

private theorem measurable_sideWeight (S : Finset (Fin n)) (K : ℝ) (a : Fin n → Space) : Measurable (sideWeight S K a) := by
  unfold sideWeight
  exact Finset.measurable_fun_prod _ fun i _ => (((measurable_nearOne _).comp (measurable_pointAt _)).const_mul _).ennreal_ofReal

/-- The factor of a configuration `b` in the bound, with its last point near `c`. -/
private def factor {k : ℕ} (μ : SignedMeasure (Fin (k + 1) → Space)) (b : Fin (k + 1) → Space) (c : Space) : ℝ≥0∞ :=
  ENNReal.ofReal (decay (b (Fin.last _) - c)) * testSup μ b

private theorem measurable_factor {k : ℕ} (μ : SignedMeasure (Fin (k + 1) → Space)) : Measurable fun p : (Fin (k + 1) → Space) × Space => factor μ p.1 p.2 :=
  (measurable_decay.comp (by fun_prop)).ennreal_ofReal.mul ((measurable_testSup (by omega) μ).comp measurable_fst)

/-- The localisation of one of the two forms (line 3598). -/
private theorem side_le {ψ : Space → ℝ} {P A : ℝ} (hψ : IsLocProfile ψ P) (hA : 0 ≤ A) (hloc : ∀ c, IsLoc ψ (fun b => A * decay (b - c)) (halfKernel c))
    {S : Finset (Fin n)} (hS : S.Nonempty) (μ : SignedMeasure (Fin (#S + 1) → Space)) {a : Fin n → Space} {q : Fin n → Space → ℝ} (hq : ∀ i, IsUnitTest (a i) (q i)) (c : Space) :
    ‖configForm μ (joinTests S q c)‖ₑ ≤ ENNReal.ofReal A * ∫⁻ b, sideWeight S (4 * 9 * P) a b * factor μ b c := by
  let w : Fin (#S + 1) → Space → ℝ :=
    Fin.snoc (α := fun _ => Space → ℝ) (fun k b => 4 * (9 * nearOne (a (S.orderEmbOfFin rfl k)) b) * P) fun b => A * decay (b - c)
  have w1 (k : Fin #S) : w k.castSucc = fun b => 4 * (9 * nearOne (a (S.orderEmbOfFin rfl k)) b) * P := Fin.snoc_castSucc (α := fun _ => Space → ℝ) _ _ _
  have w2 : w (Fin.last _) = fun b => A * decay (b - c) := Fin.snoc_last (α := fun _ => Space → ℝ) _ _
  have hw : ∀ k, IsLoc ψ (w k) (joinTests S q c k) := by
    refine Fin.lastCases ?_ fun k => ?_
    · rw [w2, joinTests_last]; exact hloc c
    · rw [w1, joinTests_castSucc]; exact isLoc_unitTest hψ (hq _)
  have hm : Measurable fun b => sideWeight S (4 * 9 * P) a b * factor μ b c :=
    (measurable_sideWeight S _ a).mul ((measurable_factor μ).comp (measurable_prodMk_right (y := c)))
  rw [← lintegral_const_mul _ hm]
  refine (localize μ hψ (isTuple_joinTests hS hq c) hw).trans_eq (lintegral_congr fun b => ?_)
  rw [Fin.prod_univ_castSucc, w2]
  simp only [w1]
  rw [prod_rank S (fun i y => ENNReal.ofReal (4 * (9 * nearOne (a i) y) * P)) b, ENNReal.ofReal_mul hA, sideWeight, factor]
  have h (i : Fin n) (y : Space) : 4 * (9 * nearOne (a i) y) * P = 4 * 9 * P * nearOne (a i) y := by ring
  simp only [h]
  ring

/-- The change of the weight (line 3602). -/
private theorem exists_weight_join : ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ (n : ℕ) (B : Finset (Fin n)) (b : Fin (#B + 1) → Space) (b' : Fin (#Bᶜ + 1) → Space) (c : Space) (a : Fin n → Space),
    (∀ i, ‖joinCentres B b b' i - a i‖ ≤ 2) → weight a ≤
      D * ((weight b * ENNReal.ofReal ((1 + ‖b (Fin.last _) - c‖) ^ 400)) * (weight b' * ENNReal.ofReal ((1 + ‖b' (Fin.last _) - c‖) ^ 400))) := by
  obtain ⟨D, hD, h⟩ := exists_weight_near
  obtain ⟨D', hD', h'⟩ := exists_weight_le 2 (by norm_num)
  refine ⟨D * D', ENNReal.mul_ne_top hD hD', fun n B b b' c a ha => (h n _ a ha).trans ?_⟩
  rw [mul_assoc]
  gcongr
  have hb := configDiam_nonneg b
  have hb' := configDiam_nonneg b'
  set s := ‖b (Fin.last _) - c‖ with hs
  set s' := ‖b' (Fin.last _) - c‖ with hs'
  have hs0 : 0 ≤ s := norm_nonneg _
  have hs0' : 0 ≤ s' := norm_nonneg _
  have p1 : 0 ≤ 1 + configDiam b := by linarith only [hb]
  have p2 : 0 ≤ 1 + configDiam b' := by linarith only [hb']
  have p3 : 0 ≤ 1 + s := by linarith only [hs0]
  have p4 : 0 ≤ 1 + s' := by linarith only [hs0']
  rw [weight_eq b, weight_eq b', ← ENNReal.ofReal_mul (pow_nonneg p1 _), ← ENNReal.ofReal_mul (pow_nonneg p2 _), ← mul_pow, ← mul_pow,
    ← ENNReal.ofReal_mul (pow_nonneg (mul_nonneg p1 p3) _), ← mul_pow]
  refine h' n _ _ ?_
  have h1 : configDiam (joinCentres B b b') ≤ 2 * (configDiam b + s + (configDiam b' + s')) := by
    have hc (i : Fin n) : ‖joinCentres B b b' i - c‖ ≤ configDiam b + s + (configDiam b' + s') := by
      unfold joinCentres
      split_ifs with hi
      · rw [pointAt_of_lt b ((rank_lt hi).trans (Nat.lt_succ_self _))]
        have h2 := norm_sub_le_norm_sub_add_norm_sub (b ⟨rank B i, (rank_lt hi).trans (Nat.lt_succ_self _)⟩) (b (Fin.last _)) c
        have h3 := dist_le_configDiam b ⟨rank B i, (rank_lt hi).trans (Nat.lt_succ_self _)⟩ (Fin.last _)
        linarith only [h2, h3, hs, hb', hs0']
      · have hi' := Finset.mem_compl.2 hi
        rw [pointAt_of_lt b' ((rank_lt hi').trans (Nat.lt_succ_self _))]
        have h2 := norm_sub_le_norm_sub_add_norm_sub (b' ⟨rank Bᶜ i, (rank_lt hi').trans (Nat.lt_succ_self _)⟩) (b' (Fin.last _)) c
        have h3 := dist_le_configDiam b' ⟨rank Bᶜ i, (rank_lt hi').trans (Nat.lt_succ_self _)⟩ (Fin.last _)
        linarith only [h2, h3, hs', hb, hs0]
    refine configDiam_le (by linarith only [hb, hb', hs0, hs0']) fun i k => ?_
    have h2 := norm_sub_le_norm_sub_add_norm_sub (joinCentres B b b' i) c (joinCentres B b b' k)
    rw [norm_sub_rev c] at h2
    linarith only [h2, hc i, hc k]
  have q1 : 1 + (configDiam b + s) ≤ (1 + configDiam b) * (1 + s) := by linarith only [mul_nonneg hb hs0]
  have q2 : 1 + (configDiam b' + s') ≤ (1 + configDiam b') * (1 + s') := by linarith only [mul_nonneg hb' hs0']
  have q3 := mul_le_mul q1 q2 (by linarith only [hb', hs0']) (mul_nonneg p1 p3)
  have q4 : 0 ≤ (configDiam b + s) * (configDiam b' + s') := mul_nonneg (by linarith only [hb, hs0]) (by linarith only [hb', hs0'])
  linarith only [h1, q3, q4]

/-- The weight and the factor of one configuration. -/
private theorem weight_mul_factor {k : ℕ} (μ : SignedMeasure (Fin (k + 1) → Space)) (b : Fin (k + 1) → Space) (c : Space) :
    weight b * ENNReal.ofReal ((1 + ‖b (Fin.last _) - c‖) ^ 400) * factor μ b c = tail (b (Fin.last _) - c) * (weight b * testSup μ b) := by
  rw [factor, tail_eq]
  ring

private theorem measurable_tail_last {k : ℕ} : Measurable fun p : Space × (Fin (k + 1) → Space) => tail (p.2 (Fin.last _) - p.1) := measurable_tail.comp (by fun_prop)

/-- The integral over a configuration relative to `c` (line 3602). -/
private theorem lintegral_tail_weight {k : ℕ} (μ : SignedMeasure (Fin (k + 1) → Space)) (c : Space) :
    ∫⁻ b, tail (b (Fin.last _) - c) * (weight b * testSup μ b) = tailMass * configNorm μ := by
  have hS := measurable_testSup (by omega) μ
  have hws : Measurable fun b => weight b * testSup μ b := measurable_weight.mul hS
  have ht : Measurable fun b : Fin (k + 1) → Space => tail (b (Fin.last _) - c) := measurable_tail_last.comp (measurable_prodMk_left (x := c))
  have htw : Measurable fun b => tail (b (Fin.last _) - c) * (weight b * testSup μ b) := ht.mul hws
  rw [lintegral_eq_pinned (by omega) htw, configNorm_eq, ← lintegral_const_mul _ hws]
  refine lintegral_congr fun b => ?_
  simp only [weight_add, testSup_add]
  have ht' : Measurable fun x : Space => tail (b (Fin.last _) + x - c) := measurable_tail.comp (by fun_prop)
  rw [lintegral_mul_const _ ht', lintegral_tail_add]

section Bound

variable (B : Finset (Fin n)) (μ : SignedMeasure (Fin (#B + 1) → Space)) (μ' : SignedMeasure (Fin (#Bᶜ + 1) → Space))

/-- The integrand of the bound, a function of the centres `a`, of `b`, `c` and `b'`. -/
@[irreducible] private def joinTerm (a : Fin n → Space) (b : Fin (#B + 1) → Space) (c : Space) (b' : Fin (#Bᶜ + 1) → Space) : ℝ≥0∞ :=
  near (joinCentres B b b') a * (factor μ b c * factor μ' b' c)

private theorem joinTerm_eq (a : Fin n → Space) (b : Fin (#B + 1) → Space) (c : Space) (b' : Fin (#Bᶜ + 1) → Space) :
    joinTerm B μ μ' a b c b' = near (joinCentres B b b') a * (factor μ b c * factor μ' b' c) := by rw [joinTerm]

private theorem measurable_joinTerm : Measurable fun p : (((Fin n → Space) × (Fin (#B + 1) → Space)) × Space) × (Fin (#Bᶜ + 1) → Space) =>
    joinTerm B μ μ' p.1.1.1 p.1.1.2 p.1.2 p.2 := by
  simp only [joinTerm_eq]
  refine Measurable.mul ?_ (Measurable.mul ?_ ?_)
  · exact measurable_near.comp (((measurable_joinCentres B).comp ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd)).prodMk
      (measurable_fst.comp (measurable_fst.comp measurable_fst)))
  · exact (measurable_factor μ).comp ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk (measurable_snd.comp measurable_fst))
  · exact (measurable_factor μ').comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))

private theorem factor_add {k : ℕ} (ν : SignedMeasure (Fin (k + 1) → Space)) (b : Fin (k + 1) → Space) (c x : Space) : factor ν (fun i => b i + x) (c + x) = factor ν b c := by
  simp only [factor, add_sub_add_right_eq_sub, testSup_add]

private theorem joinTerm_add (a : Fin n → Space) (b : Fin (#B + 1) → Space) (c : Space) (b' : Fin (#Bᶜ + 1) → Space) (x : Space) :
    joinTerm B μ μ' (fun i => a i + x) (fun i => b i + x) (c + x) (fun i => b' i + x) = joinTerm B μ μ' a b c b' := by
  rw [joinTerm_eq, joinTerm_eq, joinCentres_add, near_add, factor_add, factor_add]

/-- The integral over `c` and `b'`. -/
@[irreducible] private def joinBound (a : Fin n → Space) (b : Fin (#B + 1) → Space) : ℝ≥0∞ := ∫⁻ c, ∫⁻ b', joinTerm B μ μ' a b c b'

private theorem joinBound_eq (a : Fin n → Space) (b : Fin (#B + 1) → Space) : joinBound B μ μ' a b = ∫⁻ c, ∫⁻ b', joinTerm B μ μ' a b c b' := by rw [joinBound]

private theorem measurable_joinBound : Measurable fun p : (Fin n → Space) × (Fin (#B + 1) → Space) => joinBound B μ μ' p.1 p.2 := by
  simp only [joinBound_eq]
  exact (measurable_joinTerm B μ μ').lintegral_prod_right'.lintegral_prod_right'

private theorem joinBound_add (a : Fin n → Space) (b : Fin (#B + 1) → Space) (x : Space) : joinBound B μ μ' (fun i => a i + x) (fun i => b i + x) = joinBound B μ μ' a b := by
  rw [joinBound_eq, joinBound_eq, ← lintegral_add_right_eq_self _ x]
  refine lintegral_congr fun c => ?_
  rw [← lintegral_add_right_eq_self _ fun _ => x]
  exact lintegral_congr fun b' => joinTerm_add B μ μ' a b c b' x

/-- The bound of the supremum over unit tests (line 3600). -/
private theorem exists_testSup_join_le (n : ℕ) : ∃ E : ℝ≥0∞, E ≠ ⊤ ∧ ∀ B : Finset (Fin n), B.Nonempty → Bᶜ.Nonempty →
    ∀ (μ : SignedMeasure (Fin (#B + 1) → Space)) (μ' : SignedMeasure (Fin (#Bᶜ + 1) → Space)) (a : Fin n → Space),
      testSup (signedJoin heatLaw B μ μ') a ≤ E * ∫⁻ b, joinBound B μ μ' a b := by
  obtain ⟨ψ, P, hψ⟩ := exists_locProfile
  obtain ⟨A, hA, hloc⟩ := exists_isLoc_halfKernel hψ
  refine ⟨ENNReal.ofReal A * ENNReal.ofReal A * ENNReal.ofReal (4 * 9 * P) ^ n,
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top), fun B hB hB' μ μ' => ?_⟩
  refine testSup_le (fun a x => ?_) fun a q hq => (configForm_join_le hB hB' hq μ μ').trans ?_
  · congr 1
    rw [← lintegral_add_right_eq_self _ fun _ => x]
    exact lintegral_congr fun b => joinBound_add B μ μ' a b x
  have hΦ := measurable_joinTerm B μ μ'
  have m1 : Measurable fun p : Space × (Fin (#B + 1) → Space) => ∫⁻ b', joinTerm B μ μ' a p.2 p.1 b' :=
    hΦ.lintegral_prod_right'.comp ((measurable_const.prodMk measurable_snd).prodMk measurable_fst)
  have h1 (c : Space) : ‖configForm μ (joinTests B q c)‖ₑ * ‖configForm μ' (joinTests Bᶜ q c)‖ₑ ≤
      ENNReal.ofReal A * ENNReal.ofReal A * ENNReal.ofReal (4 * 9 * P) ^ n * ∫⁻ b, ∫⁻ b', joinTerm B μ μ' a b c b' := by
    have m2 : Measurable fun b => sideWeight B (4 * 9 * P) a b * factor μ b c :=
      (measurable_sideWeight B _ a).mul ((measurable_factor μ).comp (measurable_prodMk_right (y := c)))
    have m3 : Measurable fun b => sideWeight Bᶜ (4 * 9 * P) a b * factor μ' b c :=
      (measurable_sideWeight Bᶜ _ a).mul ((measurable_factor μ').comp (measurable_prodMk_right (y := c)))
    have m1c : Measurable fun b => ∫⁻ b', joinTerm B μ μ' a b c b' := m1.comp (measurable_prodMk_left (x := c))
    refine (mul_le_mul' (side_le hψ hA hloc hB μ hq c) (side_le hψ hA hloc hB' μ' hq c)).trans_eq ?_
    rw [mul_mul_mul_comm, ← lintegral_mul_const _ m2, mul_assoc (ENNReal.ofReal A * ENNReal.ofReal A), ← lintegral_const_mul _ m1c]
    congr 1
    refine lintegral_congr fun b => ?_
    have m4 : Measurable fun b' => joinTerm B μ μ' a b c b' := hΦ.comp (measurable_prodMk_left (x := ((a, b), c)))
    rw [← lintegral_const_mul _ m3, ← lintegral_const_mul _ m4]
    refine lintegral_congr fun b' => ?_
    rw [mul_mul_mul_comm, sideWeight_mul, mul_assoc, joinTerm_eq]
  refine (lintegral_mono h1).trans_eq ?_
  rw [lintegral_const_mul _ m1.lintegral_prod_right', lintegral_lintegral_swap m1.aemeasurable]
  simp only [joinBound_eq]

/-- The integral over the centres `a`, for fixed `b`, `c`, `b'`. -/
private theorem lintegral_joinTerm_le {D : ℝ≥0∞} (hweight : ∀ (b : Fin (#B + 1) → Space) (b' : Fin (#Bᶜ + 1) → Space) (c : Space) (a : Fin n → Space),
    (∀ i, ‖joinCentres B b b' i - a i‖ ≤ 2) → weight a ≤
      D * ((weight b * ENNReal.ofReal ((1 + ‖b (Fin.last _) - c‖) ^ 400)) * (weight b' * ENNReal.ofReal ((1 + ‖b' (Fin.last _) - c‖) ^ 400))))
    (b : Fin (#B + 1) → Space) (c : Space) (b' : Fin (#Bᶜ + 1) → Space) :
    ∫⁻ a, weight a * joinTerm B μ μ' a b c b' ≤
      D * ballVol ^ n * (tail (b (Fin.last _) - c) * (weight b * testSup μ b)) * (tail (b' (Fin.last _) - c) * (weight b' * testSup μ' b')) := by
  have m7 : Measurable fun a => weight a * near (joinCentres B b b') a := measurable_weight.mul (measurable_near_left _)
  simp only [joinTerm_eq, ← mul_assoc (weight _) (near _ _)]
  rw [lintegral_mul_const _ m7, ← weight_mul_factor, ← weight_mul_factor]
  refine (mul_le_mul_left (lintegral_weight_near_le _ fun a h => hweight b b' c a h) _).trans_eq ?_
  generalize ENNReal.ofReal ((1 + ‖b (Fin.last _) - c‖) ^ 400) = X
  generalize ENNReal.ofReal ((1 + ‖b' (Fin.last _) - c‖) ^ 400) = X'
  ring

/-- The integral over `a`, `b'` and `c`, for fixed `b` (line 3602). -/
private theorem lintegral_joinBound_le {D : ℝ≥0∞} (hweight : ∀ (b : Fin (#B + 1) → Space) (b' : Fin (#Bᶜ + 1) → Space) (c : Space) (a : Fin n → Space),
    (∀ i, ‖joinCentres B b b' i - a i‖ ≤ 2) → weight a ≤
      D * ((weight b * ENNReal.ofReal ((1 + ‖b (Fin.last _) - c‖) ^ 400)) * (weight b' * ENNReal.ofReal ((1 + ‖b' (Fin.last _) - c‖) ^ 400))))
    (b : Fin (#B + 1) → Space) :
    ∫⁻ a, weight a * joinBound B μ μ' a b ≤ D * ballVol ^ n * (tailMass * (tailMass * configNorm μ')) * (weight b * testSup μ b) := by
  have hΦ := measurable_joinTerm B μ μ'
  have hws' : Measurable fun b => weight b * testSup μ' b := measurable_weight.mul (measurable_testSup (by omega) μ')
  have m5 : Measurable fun p : ((Fin n → Space) × Space) × (Fin (#Bᶜ + 1) → Space) => weight p.1.1 * joinTerm B μ μ' p.1.1 b p.1.2 p.2 :=
    (measurable_weight.comp (measurable_fst.comp measurable_fst)).mul
      (hΦ.comp ((((measurable_fst.comp measurable_fst).prodMk measurable_const).prodMk (measurable_snd.comp measurable_fst)).prodMk measurable_snd))
  have h1 (a : Fin n → Space) : weight a * joinBound B μ μ' a b = ∫⁻ c, ∫⁻ b', weight a * joinTerm B μ μ' a b c b' := by
    have m6 : Measurable fun p : Space × (Fin (#Bᶜ + 1) → Space) => joinTerm B μ μ' a b p.1 p.2 :=
      hΦ.comp (((measurable_const (a := (a, b))).prodMk measurable_fst).prodMk measurable_snd)
    have m6c (c : Space) : Measurable fun b' => joinTerm B μ μ' a b c b' := m6.comp (measurable_prodMk_left (x := c))
    rw [joinBound_eq, ← lintegral_const_mul _ m6.lintegral_prod_right']
    exact lintegral_congr fun c => (lintegral_const_mul _ (m6c c)).symm
  have mt : Measurable fun c : Space => tail (b (Fin.last _) - c) := measurable_tail_last.comp (measurable_prodMk_right (y := b))
  simp only [h1]
  rw [lintegral_lintegral_swap m5.lintegral_prod_right'.aemeasurable]
  calc _ ≤ ∫⁻ c, D * ballVol ^ n * (tail (b (Fin.last _) - c) * (weight b * testSup μ b)) * (tailMass * configNorm μ') := by
        refine lintegral_mono fun c => ?_
        have m8 : Measurable fun p : (Fin n → Space) × (Fin (#Bᶜ + 1) → Space) => weight p.1 * joinTerm B μ μ' p.1 b c p.2 :=
          m5.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
        have m9 : Measurable fun b' : Fin (#Bᶜ + 1) → Space => tail (b' (Fin.last _) - c) * (weight b' * testSup μ' b') :=
          (measurable_tail_last.comp (measurable_prodMk_left (x := c))).mul hws'
        dsimp only
        rw [lintegral_lintegral_swap m8.aemeasurable, ← lintegral_tail_weight μ' c, ← lintegral_const_mul _ m9]
        exact lintegral_mono fun b' => lintegral_joinTerm_le B μ μ' hweight b c b'
    _ = _ := by
        rw [lintegral_mul_const _ ((mt.mul_const _).const_mul _), lintegral_const_mul _ (mt.mul_const _), lintegral_mul_const _ mt, lintegral_tail_sub_left]
        ring

end Bound

/-- The bound of the join, for configurations with `|B| + 1` and `|Bᶜ| + 1` points. -/
private theorem exists_join_le (n : ℕ) : ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ B : Finset (Fin n), B.Nonempty → Bᶜ.Nonempty →
    ∀ (μ : SignedMeasure (Fin (#B + 1) → Space)) (μ' : SignedMeasure (Fin (#Bᶜ + 1) → Space)),
      configNorm (signedJoin heatLaw B μ μ') ≤ D * (configNorm μ * configNorm μ') := by
  obtain ⟨D, hD, hweight⟩ := exists_weight_join
  obtain ⟨E, hE, hK⟩ := exists_testSup_join_le n
  refine ⟨E * (D * ballVol ^ n * (tailMass * tailMass)), ENNReal.mul_ne_top hE (ENNReal.mul_ne_top (ENNReal.mul_ne_top hD (ENNReal.pow_ne_top ballVol_ne_top))
    (ENNReal.mul_ne_top tailMass_ne_top tailMass_ne_top)), fun B hB hB' μ μ' => ?_⟩
  have hn : 1 ≤ n := by obtain ⟨i, _⟩ := id hB; have := i.isLt; omega
  have hws : Measurable fun b => weight b * testSup μ b := measurable_weight.mul (measurable_testSup (by omega) μ)
  have hH := measurable_joinBound B μ μ'
  have hHa (a : Fin n → Space) : Measurable fun b => joinBound B μ μ' a b := hH.comp (measurable_prodMk_left (x := a))
  have hWH : Measurable fun p : (Fin n → Space) × (Fin (#B + 1) → Space) => weight p.1 * joinBound B μ μ' p.1 p.2 := (measurable_weight.comp measurable_fst).mul hH
  calc configNorm (signedJoin heatLaw B μ μ') ≤ ∫⁻ a, E * (∫⁻ b, weight a * joinBound B μ μ' a b) ∂pinnedVolume n := by
        rw [configNorm_eq]
        refine lintegral_mono fun a => (mul_le_mul_right (hK B hB hB' μ μ' a) _).trans_eq ?_
        rw [lintegral_const_mul _ (hHa a)]
        exact mul_left_comm _ _ _
    _ = E * ∫⁻ b, (∫⁻ a, weight a * joinBound B μ μ' a b) ∂pinnedVolume (#B + 1) := by
        rw [lintegral_const_mul _ hWH.lintegral_prod_right']
        congr 1
        exact transport hn (by omega) hWH fun a b c => by rw [weight_add, joinBound_add]
    _ ≤ E * ∫⁻ b, D * ballVol ^ n * (tailMass * (tailMass * configNorm μ')) * (weight b * testSup μ b) ∂pinnedVolume (#B + 1) := by
        gcongr with b
        exact lintegral_joinBound_le B μ μ' (hweight n B) b
    _ = E * (D * ballVol ^ n * (tailMass * tailMass)) * (configNorm μ * configNorm μ') := by
        rw [lintegral_const_mul _ hws, ← configNorm_eq]
        ring

/-- **Lemma 10.6 (i)**, the join (line 3571). -/
public theorem kernelCalculusJoin : KernelCalculus.partJoin.Stmt := by
  intro n
  obtain ⟨D, hD, h⟩ := exists_join_le n
  refine ⟨D.toReal, fun B hB hB' m m' hm hm' μ μ' => ?_⟩
  subst hm hm'
  rw [ofReal_toReal_mul hD]
  exact h B hB hB' μ μ'

end Phi44Eps.Proofs
