module

public import SigmaModel.Statements.Drift.Map

/-!
# DriftMapContraction, L2414–L2422

Iteration of the upper bounds and consecutive difference estimates in the
six coefficient norms.
-/

public section

open scoped ENNReal

namespace SigmaModel.DriftMapContraction

theorem sum_jetPartDistance {d : ℕ} (h : ℝ) (T T' : DriftSeries d Lattice) :
    (∑ j, driftJetPartDistance h T T' j) = driftSeriesNorm h T T' := by
  simp only [driftJetPartDistance, driftSeriesNorm, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Fin.succ_zero_eq_one, Matrix.cons_val_zero, Matrix.cons_val_succ, add_zero]
  have hK (j : Fin 3) : (fun x => T.K j 0 x - T'.K j 0 x) = T.K j 0 - T'.K j 0 := rfl
  have hF (j : Fin 2) : (fun I w => T.F j I w - T'.F j I w) = T.F j - T'.F j := rfl
  have hG : (fun I w => T.G I w - T'.G I w) = T.G - T'.G := rfl
  simp only [show (1 : Fin 2).succ = (2 : Fin 3) by decide, hK, hF, hG]
  have hAdd (a b c d e f : ℝ≥0∞) :
      a + (d + (b + (f + (e + c)))) = (a + (b + c)) + (d + e) + f := by ac_rfl
  exact hAdd _ _ _ _ _ _

private theorem quarter_bound {U A : ℝ} (hU : 0 ≤ U) (hA : 0 ≤ A)
    (hAU : 2 * A ≤ U) :
    ENNReal.ofReal (1 / 4) * ENNReal.ofReal U + ENNReal.ofReal A ≤ ENNReal.ofReal U := by
  calc
    _ = ENNReal.ofReal ((1 / 4) * U + A) := by
      rw [ENNReal.ofReal_add (by positivity) hA, ENNReal.ofReal_mul (by norm_num)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)

theorem uniform_parts {m : ℕ} {X : Type*} (N : X → ℕ → Fin m → ℝ≥0∞)
    (B : ℝ) (hB : 0 < B) (hInit : ∀ x j, N x 0 j ≤ ENNReal.ofReal B)
    (hStep : ∀ U : ℝ, 0 < U → ∃ A : ℝ, 0 < A ∧
      ∀ x i j, (∀ k < j, N x i k ≤ ENNReal.ofReal U ∧ N x (i + 1) k ≤ ENNReal.ofReal U) →
        N x (i + 1) j ≤ ENNReal.ofReal (1 / 4) * N x i j + ENNReal.ofReal A) :
    ∃ U : ℝ, 0 < U ∧ ∀ x i j, N x i j ≤ ENNReal.ofReal U := by
  have bound : ∀ p : ℕ, ∃ U : ℝ, 0 < U ∧
      ∀ x i (j : Fin m), j.val < p → N x i j ≤ ENNReal.ofReal U := by
    intro p
    induction p with
    | zero => exact ⟨B, hB, fun _ _ _ hj => (Nat.not_lt_zero _ hj).elim⟩
    | succ p ih =>
      obtain ⟨U, hU, hPrev⟩ := ih
      obtain ⟨A, hA, hAstep⟩ := hStep U hU
      let V := max U (max B (2 * A))
      have hUV : U ≤ V := le_max_left _ _
      have hBV : B ≤ V := (le_max_left _ _).trans (le_max_right _ _)
      have hAV : 2 * A ≤ V := (le_max_right _ _).trans (le_max_right _ _)
      have hV := hU.trans_le hUV
      refine ⟨V, hV, fun x i j hj => ?_⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | hj'
      · exact (hPrev x i j hj').trans (ENNReal.ofReal_le_ofReal hUV)
      induction i with
      | zero => exact (hInit x j).trans (ENNReal.ofReal_le_ofReal hBV)
      | succ i hi =>
        calc
          _ ≤ ENNReal.ofReal (1 / 4) * N x i j + ENNReal.ofReal A :=
            hAstep x i j fun k hk =>
              ⟨hPrev x i k (hj' ▸ hk), hPrev x (i + 1) k (hj' ▸ hk)⟩
          _ ≤ ENNReal.ofReal (1 / 4) * ENNReal.ofReal V + ENNReal.ofReal A := by gcongr
          _ ≤ _ := quarter_bound hV.le hA.le hAV
  obtain ⟨U, hU, hBound⟩ := bound m
  exact ⟨U, hU, fun x i j => hBound x i j j.isLt⟩

private theorem sum_below_bound {m : ℕ} (s : Finset (Fin m)) (f : Fin m → ℝ≥0∞)
    {E : ℝ} (hE : 0 ≤ E) (hf : ∀ k ∈ s, f k ≤ ENNReal.ofReal E) :
    ∑ k ∈ s, f k ≤ ENNReal.ofReal ((m : ℝ) * E) := by
  calc
    _ ≤ ∑ _ ∈ s, ENNReal.ofReal E := Finset.sum_le_sum hf
    _ = ENNReal.ofReal ((s.card : ℝ) * E) := by
      rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul' hE, ENNReal.ofReal_natCast]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (s.card_le_univ.trans_eq (Fintype.card_fin m))) hE)

private theorem geometric_barrier {D E A : ℝ} (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hA : 0 ≤ A) {m i : ℕ} (h : 4 * (A * (m * E)) ≤ D) :
    ENNReal.ofReal (1 / 4) * ENNReal.ofReal (D * (1 / 2) ^ i) +
      ENNReal.ofReal A * ENNReal.ofReal (m * (E * (1 / 2) ^ i)) ≤
        ENNReal.ofReal (D * (1 / 2) ^ (i + 1)) := by
  rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 4), ← ENNReal.ofReal_mul hA,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [pow_succ]
  calc
    _ = (D / 4 + A * (m * E)) * (1 / 2) ^ i := by ring
    _ ≤ (D / 2) * (1 / 2) ^ i := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

theorem geometric_parts {m : ℕ} {X : Type*} (δ : X → ℕ → Fin m → ℝ≥0∞)
    (B A : ℝ) (hB : 0 < B) (hA : 0 ≤ A) (hInit : ∀ x j, δ x 0 j ≤ ENNReal.ofReal B)
    (hStep : ∀ x i j, δ x (i + 1) j ≤ ENNReal.ofReal (1 / 4) * δ x i j +
      ENNReal.ofReal A * ∑ k ∈ Finset.univ.filter (· < j), δ x i k) :
    ∃ D : ℝ, 0 < D ∧ ∀ x i j, δ x i j ≤ ENNReal.ofReal (D * (1 / 2) ^ i) := by
  have bound : ∀ p : ℕ, ∃ D : ℝ, 0 < D ∧
      ∀ x i (j : Fin m), j.val < p → δ x i j ≤ ENNReal.ofReal (D * (1 / 2) ^ i) := by
    intro p
    induction p with
    | zero => exact ⟨B, hB, fun _ _ _ hj => (Nat.not_lt_zero _ hj).elim⟩
    | succ p ih =>
      obtain ⟨E, hE, hPrev⟩ := ih
      let D := max E (max B (4 * (A * (m * E))))
      have hED : E ≤ D := le_max_left _ _
      have hBD : B ≤ D := (le_max_left _ _).trans (le_max_right _ _)
      have hAD : 4 * (A * (m * E)) ≤ D := (le_max_right _ _).trans (le_max_right _ _)
      have hD := hE.trans_le hED
      refine ⟨D, hD, fun x i j hj => ?_⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | hj'
      · exact (hPrev x i j hj').trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right hED (by positivity)))
      induction i with
      | zero =>
        simpa using (hInit x j).trans (ENNReal.ofReal_le_ofReal hBD)
      | succ i hi =>
        have hs := sum_below_bound (Finset.univ.filter (· < j)) (δ x i)
          (by positivity : 0 ≤ E * (1 / 2) ^ i) fun k hk =>
            hPrev x i k (hj' ▸ (Finset.mem_filter.mp hk).2)
        calc
          _ ≤ ENNReal.ofReal (1 / 4) * δ x i j +
              ENNReal.ofReal A * ∑ k ∈ Finset.univ.filter (· < j), δ x i k := hStep x i j
          _ ≤ ENNReal.ofReal (1 / 4) * ENNReal.ofReal (D * (1 / 2) ^ i) +
              ENNReal.ofReal A * ENNReal.ofReal (m * (E * (1 / 2) ^ i)) := by gcongr
          _ ≤ _ := geometric_barrier hD.le hE.le hA hAD
  obtain ⟨D, hD, hBound⟩ := bound m
  exact ⟨D, hD, fun x i j => hBound x i j j.isLt⟩

end SigmaModel.DriftMapContraction
