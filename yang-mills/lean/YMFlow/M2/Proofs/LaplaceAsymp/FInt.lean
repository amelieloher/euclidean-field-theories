module

public import YMFlow.M2.Proofs.LaplaceAsymp.GInt
import YMFlow.Lib.Gaussian.Gaussian05

/-!
# `FormalIntegrable` for the polynomials `Y_j` (with `f = 1`)
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.LaplaceAsymp

open MeasureTheory ProbabilityTheory Finset

variable {N : ℕ} {ε : ℝ} {c : ℝ} {Cj : ℕ → ℝ}

/-- A uniform bound for `Y_j`, `j ≤ n`, along `A = A₀ + Z`. -/
theorem torusYj_shift_bound (K : Construction N ε) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj)
    (G : HaarChart N) (Lc : ℕ+) (n : ℕ) (A₀ : Field (Torus (K.fineSide Lc)) (Lie N))
    (B : Field (Torus Lc) (Lie N)) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ j ≤ n, Continuous (fun x : EuclideanSpace ℝ (Link (Torus (K.fineSide Lc)) × LieIdx N) =>
          torusYj K W G j (A₀ + fieldOfCoord x) B) ∧
        ∀ x : EuclideanSpace ℝ (Link (Torus (K.fineSide Lc)) × LieIdx N),
          |torusYj K W G j (A₀ + fieldOfCoord x) B| ≤ C * (1 + ‖x‖) ^ (j + 2) := by
  choose CC hCC0 hCCc hCCb using fun j => torusYj_cont_bound K W G Lc j
  set CY := ∑ j ∈ range (n + 1), CC j
  have hCY : ∀ j ≤ n, CC j ≤ CY := fun j hj =>
    single_le_sum (fun i _ => hCC0 i) (mem_range.2 (Nat.lt_succ_of_le hj))
  have hCY0 : 0 ≤ CY := sum_nonneg fun i _ => hCC0 i
  set D := 1 + ‖A₀‖ + ‖B‖ + Fintype.card (LieIdx N)
  have hD : 1 ≤ D := by
    have := norm_nonneg A₀; have := norm_nonneg B
    have hc0 : (0 : ℝ) ≤ Fintype.card (LieIdx N) := Nat.cast_nonneg _
    linarith
  have hD0 : 0 ≤ D := by linarith
  refine ⟨CY * D ^ (n + 2), mul_nonneg hCY0 (pow_nonneg hD0 _), fun j hj => ⟨?_, fun x => ?_⟩⟩
  · have hf : Continuous fun x : EuclideanSpace ℝ (Link (Torus (K.fineSide Lc)) × LieIdx N) =>
        ((A₀ + fieldOfCoord x, B) : Field (Torus (K.fineSide Lc)) (Lie N) × Field (Torus Lc) (Lie N)) :=
      (continuous_const.add Lib.Gaussian.continuous_fieldOfCoord).prodMk continuous_const
    have h := Continuous.comp (g := fun p : Field (Torus (K.fineSide Lc)) (Lie N) ×
      Field (Torus Lc) (Lie N) => torusYj K W G j p.1 p.2) (hCCc j) hf
    exact h.congr fun x => by simp only [Function.comp_apply]
  · have h1 : 1 + ‖A₀ + fieldOfCoord x‖ + ‖B‖ ≤ D * (1 + ‖x‖) := by
      have := norm_add_le A₀ (fieldOfCoord x)
      have := norm_fieldOfCoord_le (N := N) x
      have := norm_nonneg x
      have := norm_nonneg A₀
      have := norm_nonneg B
      have hc0 : (0 : ℝ) ≤ Fintype.card (LieIdx N) := Nat.cast_nonneg _
      nlinarith
    have h2 : 0 ≤ 1 + ‖A₀ + fieldOfCoord x‖ + ‖B‖ := by positivity
    have h3 : 0 ≤ D * (1 + ‖x‖) := mul_nonneg hD0 (by positivity)
    calc |torusYj K W G j (A₀ + fieldOfCoord x) B| ≤
          CC j * (1 + ‖A₀ + fieldOfCoord x‖ + ‖B‖) ^ (j + 2) := hCCb j _ _
      _ ≤ CY * (D * (1 + ‖x‖)) ^ (j + 2) :=
          mul_le_mul (hCY j hj) (pow_le_pow_left₀ h2 h1 _) (pow_nonneg h2 _) hCY0
      _ = CY * D ^ (j + 2) * (1 + ‖x‖) ^ (j + 2) := by rw [mul_pow]; ring
      _ ≤ CY * D ^ (n + 2) * (1 + ‖x‖) ^ (j + 2) := by
          gcongr

/-- **`FormalIntegrable`** with `f = 1`. -/
theorem formalIntegrable_torus (K : Construction N ε) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj)
    (G : HaarChart N) (Lc : ℕ+) (n : ℕ) (B : Field (Torus Lc) (Lie N)) :
    FormalIntegrable (torusGamma K (W 0) Lc (K.fineSide Lc))
      (jmapT K.params Lc (K.fineSide Lc) (W 0).kernel) (fun j => torusYj K W G j)
      (fun _ _ => 1) n B := by
  obtain ⟨C, hC, hY⟩ := torusYj_shift_bound K W G Lc n
    (applyJT (jmapT K.params Lc (K.fineSide Lc) (W 0).kernel) B) B
  intro v hv js hjs hsum
  have hjn : ∀ i, js i ≤ n := fun i => (single_le_sum (fun i _ => Nat.zero_le (js i))
    (mem_univ i)).trans hsum
  have hint : Integrable (fun x => ∏ i, torusYj K W G (js i)
      (applyJT (jmapT K.params Lc (K.fineSide Lc) (W 0).kernel) B + fieldOfCoord x) B)
      (multivariateGaussian 0 (covMatT (N := N) (torusGamma K (W 0) Lc (K.fineSide Lc)))) :=
    integrable_poly_mvGaussian _ _ (continuous_finsetProd _ fun i _ => (hY (js i) (hjn i)).1) (C ^ v)
      (∑ i, (js i + 2)) fun x => abs_prod_poly_le _ _ (fun i x => (hY (js i) (hjn i)).2 x) x
  exact ⟨by simpa using hint, hint⟩

end YMFlow.M2.Proofs.LaplaceAsymp
