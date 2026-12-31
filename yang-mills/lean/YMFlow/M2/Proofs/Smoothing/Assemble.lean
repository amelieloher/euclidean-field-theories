module

public import YMFlow.M2.Proofs.Smoothing.Bound
public import YMFlow.M2.Proofs.Smoothing.Count
import YMFlow.Lib.Misc.Misc12
import YMFlow.Lib.Series.Series02

/-!
# l.smoothing: bounds for the moments of the near and far row sums (10:126-131)

`‖Φ(A+Z)‖₂` and `E[far(A+Z)]` from the bounds of l.localisation: by `Bound` and `Far` for every field,
or by `Moment` (Minkowski in `L²`) at the fields with `|A|_{e,D} ≤ (log β)^D`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.Smoothing

open YMFlow YMFlow.M2

variable {N : ℕ}

/-! ## Monotonicity in the exponent and in the set of terms -/

theorem weightedSup_anti (A : Field ℤ (Lie N)) (e : Link ℤ) {D D' : ℝ} (h : D ≤ D') :
    weightedSup A e D' ≤ weightedSup A e D := by
  refine iSup_mono fun f => ENNReal.ofReal_le_ofReal ?_
  have h1 : (1 : ℝ) ≤ 1 + (ldist e f : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg _)
  exact div_le_div_of_nonneg_left (norm_nonneg _) (Real.rpow_pos_of_pos (by linarith) _)
    (Real.rpow_le_rpow_of_exponent_le h1 h)

theorem termRowSum_le_univ {β : ℝ} (R : WeaklyLocal N β) (S : Set (Pt ℤ × Finset (Link ℤ))) (l' : ℕ)
    (A : Field ℤ (Lie N)) (e : Link ℤ) (D : ℝ) : termRowSum R S l' A e D ≤ termRowSum R Set.univ l' A e D :=
  ENNReal.tsum_le_tsum fun es => mul_le_mul_right ((Lib.Series.tsum_subtype_le' S
    (fun t => dirDerivSup (R.term t) A (Fin.cons e es : Fin (l' + 1) → Link ℤ))).trans_eq
    (tsum_univ (f := fun t => dirDerivSup (R.term t) A (Fin.cons e es : Fin (l' + 1) → Link ℤ))).symm) _

/-! ## `L²` bounds -/

theorem sq_rpow_half (x : ℝ≥0∞) : (x ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = x := by
  rw [← ENNReal.rpow_mul]; norm_num

theorem lintegral_mul_sq {Ω₀ : Type} [MeasurableSpace Ω₀] (P : Measure Ω₀) {k : ℝ≥0∞} (hk : k ≠ ∞)
    (h : Ω₀ → ℝ≥0∞) : (∫⁻ ω, (k * h ω) ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) =
      k * (∫⁻ ω, h ω ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) := by
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hk),
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), sq_rpow_half]

/-- Minkowski: if `g ≤ k(h + t)` and `E[h²] ≤ s²` then `E[g²]^{1/2} ≤ k(s + t)`. -/
theorem l2_bound {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
    {g h : Ω₀ → ℝ≥0∞} (hh : AEMeasurable h P) {k s t : ℝ≥0∞} (hk : k ≠ ∞)
    (hle : ∀ ω, g ω ≤ k * (h ω + t)) (hint : ∫⁻ ω, h ω ^ 2 ∂P ≤ s ^ 2) :
    (∫⁻ ω, g ω ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) ≤ k * (s + t) := by
  calc (∫⁻ ω, g ω ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ)
      ≤ (∫⁻ ω, (((fun ω => k * h ω) + fun _ => k * t : Ω₀ → ℝ≥0∞) ω) ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow (lintegral_mono fun ω => ENNReal.rpow_le_rpow
          ((hle ω).trans_eq (mul_add _ _ _)) (by norm_num)) (by norm_num)
    _ ≤ (∫⁻ ω, (k * h ω) ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) + (∫⁻ _ω, (k * t) ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) :=
        ENNReal.lintegral_Lp_add_le (hh.const_mul k) aemeasurable_const (by norm_num)
    _ ≤ k * s + k * t := by
        rw [lintegral_mul_sq P hk, lintegral_const, measure_univ, mul_one, sq_rpow_half]
        gcongr
        calc (∫⁻ ω, h ω ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) ≤ (s ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
              gcongr
              simp_rw [ENNReal.rpow_two]
              exact hint
          _ = s := sq_rpow_half s
    _ = k * (s + t) := (mul_add _ _ _).symm

/-! ## The near and far row sums -/

section Rows

variable {β : ℝ} (R : WeaklyLocal N β) (e : Link ℤ) {c C : ℝ} (hdec : HasDecayOf R.a β c C)
  {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
  (A : Field ℤ (Lie N)) (Z : Ω₀ → Field ℤ (Lie N))

/-- `E[far(A+Z)] ≤ |𝔤-indices| · K` if the far termwise row sums are at most `K`. -/
theorem far_l1 (D : ℝ) {K : ℝ}
    (hfar : ∀ B, termRowSum R (farTerms β e) 2 B e D ≤ ENNReal.ofReal K) :
    ∫⁻ ω, farRow R e D (A + Z ω) ∂P ≤ ENNReal.ofReal (Fintype.card (Fin 3 → LieIdx N) * K) := by
  calc ∫⁻ ω, farRow R e D (A + Z ω) ∂P
      ≤ ∫⁻ _ω, (Fintype.card (Fin 3 → LieIdx N) : ℝ≥0∞) * ENNReal.ofReal K ∂P :=
        lintegral_mono fun ω => (farRow_le R e D _).trans (mul_le_mul_right (hfar _) _)
    _ = _ := by
        rw [lintegral_const, measure_univ, mul_one, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]

include hdec in
/-- `‖Φ(A+Z)‖₂ ≤ |𝔤-indices| (s + t)` if `E[‖D³𝓡(A+Z)‖²_{e,D'}] ≤ s²`, `D ≤ D'`, and the far termwise
row sums are at most `t`. -/
theorem near_l2 {D D' s t : ℝ} (hDD : D ≤ D') (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hm : AEMeasurable (fun ω => wlRowNorm R 2 (A + Z ω) e D') P)
    (hint : ∫⁻ ω, wlRowNorm R 2 (A + Z ω) e D' ^ 2 ∂P ≤ ENNReal.ofReal (s ^ 2))
    (hfar : ∀ B, termRowSum R (farTerms β e) 2 B e D ≤ ENNReal.ofReal t) :
    (∫⁻ ω, nearRow R e D (A + Z ω) ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (Fintype.card (Fin 3 → LieIdx N) * (s + t)) := by
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_add hs ht]
  refine l2_bound hm (ENNReal.natCast_ne_top _) (fun ω => (nearRow_le R e hdec D _).trans ?_) ?_
  · gcongr
    · exact Lib.Misc.coefRowNorm_mono _ e hDD
    · exact hfar _
  · rwa [← ENNReal.ofReal_pow hs]

include hdec in
/-- `‖Φ(A+Z)‖₂ ≤ |𝔤-indices| · 2K` if the row norms and the termwise row sums are at most `K`. -/
theorem near_l2_triv {D K : ℝ} (hK : 0 ≤ K) (hwl : ∀ B, wlRowNorm R 2 B e D ≤ ENNReal.ofReal K)
    (hall : ∀ B, termRowSum R Set.univ 2 B e D ≤ ENNReal.ofReal K) :
    (∫⁻ ω, nearRow R e D (A + Z ω) ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (Fintype.card (Fin 3 → LieIdx N) * (2 * K)) := by
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ← zero_add (ENNReal.ofReal (2 * K))]
  refine l2_bound (P := P) (g := fun ω => nearRow R e D (A + Z ω)) (h := fun _ => 0) aemeasurable_const (ENNReal.natCast_ne_top _)
    (s := 0) (fun ω => (nearRow_le R e hdec D _).trans ?_) (by simp)
  rw [zero_add, two_mul, ENNReal.ofReal_add hK hK]
  gcongr
  · exact hwl _
  · exact (termRowSum_le_univ R _ 2 _ e D).trans (hall _)

end Rows

/-! ## The final arithmetic -/

theorem assemble {a fs n n' f f' : ℝ≥0∞} {x y z S T : ℝ} (ha : a ≤ ENNReal.ofReal x)
    (hn : n ≤ ENNReal.ofReal y) (hn' : n' ≤ ENNReal.ofReal y) (hf : f ≤ ENNReal.ofReal z)
    (hf' : f' ≤ ENNReal.ofReal z) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hS : x * (2 * y) ≤ S)
    (hT : 2 * z ≤ T) :
    a * fs * (n + n') + (f + f') ≤ ENNReal.ofReal S * fs + ENNReal.ofReal T := by
  calc a * fs * (n + n') + (f + f')
      ≤ ENNReal.ofReal x * fs * (ENNReal.ofReal y + ENNReal.ofReal y) +
          (ENNReal.ofReal z + ENNReal.ofReal z) := by gcongr
    _ = ENNReal.ofReal (x * (2 * y)) * fs + ENNReal.ofReal (2 * z) := by
        rw [two_mul, two_mul, ENNReal.ofReal_mul hx, ENNReal.ofReal_add hy hy, ENNReal.ofReal_add hz hz,
          mul_right_comm]
    _ ≤ ENNReal.ofReal S * fs + ENNReal.ofReal T := by
        gcongr

end YMFlow.M2.Proofs.Smoothing
