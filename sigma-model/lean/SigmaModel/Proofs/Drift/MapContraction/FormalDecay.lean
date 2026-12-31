module

public import SigmaModel.Statements.Drift.StepDifference
public import SigmaModel.Statements.Step.Poly

/-!
# DriftMapContraction, L2418–L2422

The five formal Step families give a second triangular comparison for the
two scalar increments along the ordinary tower.
-/

public section

namespace SigmaModel.DriftMapContraction

private def orderAt (j : Fin 5) : ℕ × ℕ := ![(1, 2), (1, 1), (2, 3), (2, 2), (2, 1)] j

private theorem rank_orderAt (j : Fin 5) : polyRank (orderAt j) = j := by
  fin_cases j <;> decide

private def orderEmbedding : Fin 5 ↪ ℕ × ℕ :=
  ⟨orderAt, fun j k h => Fin.ext ((rank_orderAt j).symm.trans
    ((congrArg polyRank h).trans (rank_orderAt k)))⟩

private theorem all_orders : Finset.univ.map orderEmbedding = polyOrders := by decide

private theorem sum_orders (E : ℕ × ℕ → ℝ) :
    ∑ p ∈ polyOrders, E p = ∑ j : Fin 5, E (orderAt j) := by
  rw [← all_orders, Finset.sum_map]
  rfl

private theorem sum_earlier_orders (j : Fin 5) (E : ℕ × ℕ → ℝ) :
    ∑ p ∈ polyOrders.filter (fun p => polyRank p < polyRank (orderAt j)), E p =
      ∑ k ∈ Finset.univ.filter (· < j), E (orderAt k) := by
  rw [← all_orders, Finset.filter_map, Finset.sum_map]
  simp only [orderEmbedding, Function.comp_def, rank_orderAt]
  rfl

private theorem pairWeight_nonneg (σ : ℝ) {h : ℕ} (r : Fin h → Site 0 0 × Site 0 0) :
    0 ≤ pairWeight σ r := by
  have hWeight (x : Site 0 0) : 0 ≤ polyWeight σ x := by unfold polyWeight; positivity
  unfold pairWeight
  apply add_nonneg (Finset.prod_nonneg fun i _ => mul_nonneg (hWeight _) (hWeight _))
  split_ifs
  · exact mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (sq_nonneg _)
  · exact le_rfl

private noncomputable def familySize (a : PolyCoef) (σ : ℕ × ℕ → ℝ) (p : ℕ × ℕ) :=
  ∑' r, |a p.1 p.2 r| * pairWeight (σ p) r

private theorem family_size_le {a : PolyCoef} {σ : ℕ × ℕ → ℝ} {p : ℕ × ℕ} {B : ℝ}
    (h : FamilyLe (σ p) B (a p.1 p.2)) : familySize a σ p ≤ B :=
  Real.tsum_le_of_sum_le
    (fun _ => mul_nonneg (abs_nonneg _) (pairWeight_nonneg _ _)) h

private theorem family_le_size {a : PolyCoef} {σ : ℕ × ℕ → ℝ} {p : ℕ × ℕ} {B : ℝ}
    (h : FamilyLe (σ p) B (a p.1 p.2)) : FamilyLe (σ p) (familySize a σ p) (a p.1 p.2) := by
  have hn (r : Fin p.2 → Site 0 0 × Site 0 0) :
      0 ≤ |a p.1 p.2 r| * pairWeight (σ p) r :=
    mul_nonneg (abs_nonneg _) (pairWeight_nonneg _ _)
  exact fun S => (summable_of_sum_le hn h).sum_le_tsum S (fun r _ => hn r)

private theorem box_difference {σ B : ℕ × ℕ → ℝ} {a a' : PolyCoef}
    (ha : InBox σ B a) (ha' : InBox σ B a') :
    InBox σ (fun p => 2 * B p) (a - a') := by
  intro p hp S
  calc
    _ ≤ ∑ r ∈ S, (|a p.1 p.2 r| * pairWeight (σ p) r +
        |a' p.1 p.2 r| * pairWeight (σ p) r) := Finset.sum_le_sum fun r _ => by
      simp only [Pi.sub_apply, ← add_mul]
      exact mul_le_mul_of_nonneg_right (abs_sub _ _) (pairWeight_nonneg _ _)
    _ ≤ _ := by
      simp only [Finset.sum_add_distrib, two_mul]
      exact add_le_add (ha p hp S) (ha' p hp S)

private theorem box_difference_size {σ B : ℕ × ℕ → ℝ} {a a' : PolyCoef}
    (ha : InBox σ B a) (ha' : InBox σ B a') :
    InBox σ (familySize (a - a') σ) (a - a') :=
  fun p hp => family_le_size (box_difference ha ha' p hp)

theorem formal_scalar_decay (hBox : FormalBox.Stmt) (hTriangle : DriftTriangularDecay.Stmt)
    (Cl : StepClass) (n : ℕ) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ a E : ℝ, 0 < a → 0 < E →
      ∃ σ : ℕ × ℕ → ℝ, ∃ B : ℕ × ℕ → ℝ, ∃ C : ℝ, 0 < C ∧ (∀ p, 0 < σ p) ∧
        ∀ (T : FormalTower) κ C₀ ε,
          T.n = n → T.IsRegular Cl κ C₀ ε → (∀ i, (T.grid i).side = L) →
          (∀ i, T.grid (i + 1) = T.grid i) →
          (∀ i, ((T.ops (i + 2)).sub (T.ops (i + 1))).SmallOn (T.grid (i + 1))
            Periods.plane Periods.plane a (E * (1 / 4) ^ i)) →
          (∀ i, InBox σ B (T.poly i)) ∧
            ∀ i, |T.α (i + 1) - T.α i| + |T.ζ (i + 1) - T.ζ i| ≤ C * (3 / 4) ^ i := by
  obtain ⟨L₀, hb⟩ := hBox Cl n
  refine ⟨L₀, fun L hL a E ha hE => ?_⟩
  obtain ⟨σ, B, K, hσ, hK, hBoxL⟩ := hb L a ha
  let S := ∑ j : Fin 5, 2 * B (orderAt j)
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ => mul_nonneg (by norm_num) (hσ _).2
  obtain ⟨D, hD, hDecay⟩ := hTriangle 5 (K * max E 1) S (1 / 2) (1 / 4) (3 / 4)
    (by positivity) hS (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let C := max (2 * K) ((4 / 3) * (K * (E + 5 * D)))
  refine ⟨σ, B, C, (by positivity : 0 < 2 * K).trans_le (le_max_left _ _),
    fun p => (hσ p).1, fun T κ C₀ ε hn hT hside hg hOps => ?_⟩
  have hBoxStep (i : ℕ) := hBoxL (T.grid i) T.sym ((hside i).symm ▸ hL) (hside i).le
    (T.ops i) (κ i) (C₀ i) (ε i) (ε (i + 1)) (hT.adapted i) (T.poly i)
  have hInit : InBox σ B (T.poly 0) := by
    intro p _ U
    simpa [T.poly_zero] using (hσ p).2
  have hPoly (i : ℕ) : InBox σ B (T.poly i) := by
    induction i with
    | zero => exact hInit
    | succ i ih =>
      have he := (hBoxStep i ih).1
      rw [← hn, ← hT.c₀_eq] at he
      exact he
  refine ⟨hPoly, ?_⟩
  let e (i : ℕ) (p : ℕ × ℕ) := familySize (T.poly (i + 2) - T.poly (i + 1)) σ p
  let E' (i : ℕ) (j : Fin 5) := e i (orderAt j)
  have hE' (i : ℕ) (j : Fin 5) : 0 ≤ E' i j := by
    exact tsum_nonneg fun r => mul_nonneg (abs_nonneg _) (pairWeight_nonneg _ _)
  have hE₀ (j : Fin 5) : E' 0 j ≤ S := by
    have hj : orderAt j ∈ polyOrders := by
      rw [← all_orders]
      exact Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩
    exact (family_size_le (box_difference (hPoly 2) (hPoly 1) _ hj)).trans
      (Finset.single_le_sum (fun k _ => mul_nonneg (by norm_num) (hσ (orderAt k)).2)
        (Finset.mem_univ j))
  have step (i : ℕ) :
      (∀ p ∈ polyOrders, e (i + 1) p ≤ e i p / 2 + K *
        (E * (1 / 4) ^ i + ∑ q ∈ polyOrders.filter (fun q => polyRank q < polyRank p), e i q)) ∧
      |T.α (i + 2) - T.α (i + 1)| + |T.ζ (i + 2) - T.ζ (i + 1)| ≤
        K * (E * (1 / 4) ^ i + ∑ p ∈ polyOrders, e i p) := by
    have hAdapt := hT.adapted (i + 1)
    rw [← hg (i + 1)] at hAdapt
    have hOp := hOps i
    rw [← hg (i + 1)] at hOp
    have he := (hBoxStep (i + 2) (hPoly (i + 2))).2.2 (T.ops (i + 1)) (κ (i + 1))
      (C₀ (i + 1)) (ε (i + 1)) (ε (i + 2)) T.sym hAdapt (T.poly (i + 1))
      (E * (1 / 4) ^ i) (e i) (Or.inl rfl) (hPoly (i + 1)) (by positivity) hOp
      (box_difference_size (hPoly (i + 2)) (hPoly (i + 1)))
    rw [← hn, ← hT.c₀_eq] at he
    have hOut : formalStep (formalInput T.n T.c₀ T.sym (T.grid (i + 2))
        (T.ops (i + 1)) (T.poly (i + 1)) Periods.plane Periods.plane) = T.out (i + 1) := by
      rw [hg (i + 1)]
      rfl
    dsimp only at he
    rw [hOut] at he
    have he' : (∀ p ∈ polyOrders, FamilyLe (σ p)
        (e i p / 2 + K * (E * (1 / 4) ^ i +
          ∑ q ∈ polyOrders.filter (fun q => polyRank q < polyRank p), e i q))
        (T.poly (i + 3) p.1 p.2 - T.poly (i + 2) p.1 p.2)) ∧
        |T.α (i + 2) - T.α (i + 1)| + |T.ζ (i + 2) - T.ζ (i + 1)| ≤
          K * (E * (1 / 4) ^ i + ∑ p ∈ polyOrders, e i p) := he
    exact ⟨fun p hp => family_size_le (he'.1 p hp), he'.2⟩
  have hEStep (i : ℕ) (j : Fin 5) : E' (i + 1) j ≤ (1 / 2) * E' i j +
      (K * max E 1) * ((1 / 4) ^ i + ∑ k ∈ Finset.univ.filter (· < j), E' i k) := by
    have hj : orderAt j ∈ polyOrders := by
      rw [← all_orders]
      exact Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩
    have h := (step i).1 (orderAt j) hj
    rw [sum_earlier_orders] at h
    refine h.trans ?_
    change _ ≤ (1 / 2) * e i (orderAt j) + _
    have hsum : 0 ≤ ∑ k ∈ Finset.univ.filter (· < j), E' i k :=
      Finset.sum_nonneg fun k _ => hE' i k
    have hpow : 0 ≤ (1 / 4 : ℝ) ^ i := by positivity
    have he := mul_le_mul_of_nonneg_right (le_max_left E 1) hpow
    have hs := mul_le_mul_of_nonneg_right (le_max_right E 1) hsum
    dsimp only [E'] at *
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add he hs) hK.le]
  have hRate := hDecay E' hE' hE₀ hEStep
  intro i
  cases i with
  | zero =>
    have hb (i : ℕ) := (hBoxStep i (hPoly i)).2.1
    rw [← hn, ← hT.c₀_eq] at hb
    have hb' (i : ℕ) : |T.α i| + |T.ζ i| ≤ K := by
      have h := hb i
      change |(T.out i).d₂| + |(T.out i).d₄| + |T.α i| + |T.ζ i| ≤ K at h
      linarith [abs_nonneg (T.out i).d₂, abs_nonneg (T.out i).d₄]
    rw [pow_zero, mul_one]
    exact (show |T.α 1 - T.α 0| + |T.ζ 1 - T.ζ 0| ≤ 2 * K by
      linarith [abs_sub (T.α 1) (T.α 0), abs_sub (T.ζ 1) (T.ζ 0), hb' 0, hb' 1]).trans
      (le_max_left _ _)
  | succ i =>
    refine (step i).2.trans ?_
    rw [sum_orders]
    have hSum : ∑ j : Fin 5, e i (orderAt j) ≤ 5 * (D * (3 / 4) ^ i) := by
      calc
        _ ≤ ∑ _j : Fin 5, D * (3 / 4) ^ i := Finset.sum_le_sum fun j _ => hRate i j
        _ = _ := by simp
    have hPow : (1 / 4 : ℝ) ^ i ≤ (3 / 4 : ℝ) ^ i :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    calc
      _ ≤ K * ((E + 5 * D) * (3 / 4) ^ i) := by
        apply mul_le_mul_of_nonneg_left _ hK.le
        linarith [mul_le_mul_of_nonneg_left hPow hE.le, hSum]
      _ = (4 / 3) * (K * (E + 5 * D)) * (3 / 4) ^ (i + 1) := by rw [pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end SigmaModel.DriftMapContraction
