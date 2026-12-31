module

public import YMFlow.M2.Proofs.Output.Series
public import YMFlow.M2.Proofs.Output.Fix
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import YMFlow.Lib.Critical.Critical07
import YMFlow.Lib.Misc.RL1

/-!
# Comparison of Laplace integrals

* `torusPj_eq_of_close`: if the logarithms of the Laplace integrals `I_{ε₂}` at `exp(β^{-1/2}B')` and at
  `exp(β^{-1/2}B)` differ by `O(e^{-c'β})`, then `P^Λ_j(B') = P^Λ_j(B)` (both are expansions of almost the same
  function, l.laplace (i), and expansions are unique).
* `log_close_regions`: by l.laplace (ii) (`RegionBody`, uniform in the region), the logarithms of the integrals over
  two Laplace regions differ by `O(e^{-c'β})`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.Output

open Finset

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

theorem exp_neg_le_rpow {c' : ℝ} (hc : 0 < c') (a : ℝ) :
    ∃ β₂ : ℝ, 0 < β₂ ∧ ∀ β, β₂ ≤ β → Real.exp (-(c' * β)) ≤ β ^ (-a) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero a c' hc).eventually
    (gt_mem_nhds (one_pos : (0 : ℝ) < 1))
  obtain ⟨β₂, hβ₂⟩ := Filter.eventually_atTop.1 h
  refine ⟨max β₂ 1, by positivity, fun β hβ => ?_⟩
  have hβ0 : 0 < β := by linarith [le_max_right β₂ 1]
  have h1 := hβ₂ β ((le_max_left _ _).trans hβ)
  have hp : 0 < β ^ a := Real.rpow_pos_of_pos hβ0 a
  rw [Real.rpow_neg hβ0.le]
  have e : Real.exp (-(c' * β)) = (β ^ a)⁻¹ * (β ^ a * Real.exp (-c' * β)) := by
    rw [← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul]; ring_nf
  rw [e]
  calc (β ^ a)⁻¹ * (β ^ a * Real.exp (-c' * β)) ≤ (β ^ a)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left h1.le (inv_nonneg.2 hp.le)
    _ = (β ^ a)⁻¹ := mul_one _

theorem isLaplaceRegion_regionV (K : Construction N ε) (Lc : ℕ+) {ε₁ ε₂ ε' : ℝ} (h0 : 0 < ε')
    (h' : ε' ≤ ε₂) (h1 : ε₂ ≤ ε₁) (h2 : ε₁ ≤ K.δ₀ / 4) : IsLaplaceRegion K ε₁ ε' (regionV K Lc ε₂) :=
  ⟨h0, h'.trans h1, h2, Lib.Critical.measurableSet_regionV K Lc ε₂, fun _ hU e => (hU e).trans h',
    fun _ hU e => (hU e).trans h1, fun g hg U => (mem_regionV_gauge K g hg ε₂ U).symm⟩

/-- **Two Laplace regions give the same integral up to `e^{-c'β}`** (l.laplace (ii)). -/
theorem log_close_regions (K : Construction N ε) {q : ℕ} {W : Fin (q + 1) → LocalAction N c Cj}
    {C₂ ε₀ : ℝ} (hreg : _root_.YMFlow.M2.Laplace.RegionBody K c Cj C₂ ε₀)
    (hC₂ : SecondDerivBounds (W 0).toLocalTerms C₂) (Lc : ℕ+) {ε₁ : ℝ} (h1 : 0 < ε₁) (h2 : ε₁ ≤ ε₀)
    (r₀ : ℝ) {ε' : ℝ} (hε' : 0 < ε') :
    ∃ C c' β₀ : ℝ, 0 < c' ∧ 0 < β₀ ∧ ∀ 𝒱 𝒱' : Set (Field (Torus (K.fineSide Lc)) (SU N)),
      IsLaplaceRegion K ε₁ ε' 𝒱 → IsLaplaceRegion K ε₁ ε' 𝒱' → ∀ β, β₀ ≤ β →
        ∀ B : Field (Torus Lc) (Lie N), (∀ f, ‖B f‖ ≤ r₀) →
          0 < laplaceOn K W β 𝒱 (expField (β ^ (-(1 : ℝ) / 2) • B)) ∧
          |Real.log (laplaceOn K W β 𝒱 (expField (β ^ (-(1 : ℝ) / 2) • B))) -
            Real.log (laplaceOn K W β 𝒱' (expField (β ^ (-(1 : ℝ) / 2) • B)))| ≤
              C * Real.exp (-(c' * β)) := by
  obtain ⟨c', C, β₀, hc', hβ₀, hR⟩ := hreg q W hC₂ Lc ε₁ h1 h2 r₀ ε' hε'
  set β₄ := Real.log (2 * |C| + 1) / c' with hβ₄
  refine ⟨4 * |C|, c', max β₀ β₄, hc', lt_max_of_lt_left hβ₀, fun 𝒱 𝒱' h𝒱 h𝒱' β hβ B hB => ?_⟩
  have hββ₀ : β₀ ≤ β := (le_max_left _ _).trans hβ
  have hδ : |C| * Real.exp (-(c' * β)) ≤ 1 / 2 := by
    have hl : Real.log (2 * |C| + 1) ≤ c' * β := by
      have := (le_max_right _ _).trans hβ
      rw [hβ₄, div_le_iff₀ hc'] at this
      linarith
    have he : Real.exp (-(c' * β)) ≤ (2 * |C| + 1)⁻¹ := by
      rw [← Real.exp_log (by positivity : (0 : ℝ) < 2 * |C| + 1), ← Real.exp_neg]
      exact Real.exp_le_exp.2 (by linarith)
    have hC0 := abs_nonneg C
    calc |C| * Real.exp (-(c' * β)) ≤ |C| * (2 * |C| + 1)⁻¹ := mul_le_mul_of_nonneg_left he hC0
      _ ≤ 1 / 2 := by
        rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
        linarith
  obtain ⟨hI, hb⟩ := hR 𝒱 h𝒱 β hββ₀ B hB
  obtain ⟨-, hb'⟩ := hR 𝒱' h𝒱' β hββ₀ B hB
  have hb1 : |laplaceOn K W β 𝒱 (expField (β ^ (-(1 : ℝ) / 2) • B)) -
      Ieps K W β ε₁ (expField (β ^ (-(1 : ℝ) / 2) • B))| ≤
      (|C| * Real.exp (-(c' * β))) * Ieps K W β ε₁ (expField (β ^ (-(1 : ℝ) / 2) • B)) :=
    hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C)
      (Real.exp_pos _).le) hI.le)
  have hb2 : |laplaceOn K W β 𝒱' (expField (β ^ (-(1 : ℝ) / 2) • B)) -
      Ieps K W β ε₁ (expField (β ^ (-(1 : ℝ) / 2) • B))| ≤
      (|C| * Real.exp (-(c' * β))) * Ieps K W β ε₁ (expField (β ^ (-(1 : ℝ) / 2) • B)) :=
    hb'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C)
      (Real.exp_pos _).le) hI.le)
  obtain ⟨hx, hl1⟩ := Lib.Misc.abs_log_sub_le hI hδ hb1
  obtain ⟨-, hl2⟩ := Lib.Misc.abs_log_sub_le hI hδ hb2
  refine ⟨hx, ?_⟩
  calc _ ≤ |Real.log (laplaceOn K W β 𝒱 (expField (β ^ (-(1 : ℝ) / 2) • B))) -
        Real.log (Ieps K W β ε₁ (expField (β ^ (-(1 : ℝ) / 2) • B)))| +
        |Real.log (laplaceOn K W β 𝒱' (expField (β ^ (-(1 : ℝ) / 2) • B))) -
        Real.log (Ieps K W β ε₁ (expField (β ^ (-(1 : ℝ) / 2) • B)))| := by
        rw [abs_sub_comm (Real.log (laplaceOn K W β 𝒱' _))]
        exact abs_sub_le _ _ _
    _ ≤ _ := by linarith

/-- The expansion of l.laplace (i) to the order `j`, from the one to the order `j + 1`. -/
theorem body_expansion (K : Construction N ε) {q : ℕ} {W : Fin (q + 1) → LocalAction N c Cj} {C₂ ε₀ : ℝ}
    (hbody : _root_.YMFlow.M2.LaplaceAsymp.Body K c Cj C₂ ε₀) (hC₂ : SecondDerivBounds (W 0).toLocalTerms C₂)
    (H : HaarChart N) (Lc : ℕ+) {ε₂ : ℝ} (h0 : 0 < ε₂) (hle : ε₂ ≤ ε₀) (r₀ : ℝ) (j : ℕ) :
    ∃ C₁ β₁ : ℝ, 1 ≤ β₁ ∧ ∀ β, β₁ ≤ β → ∀ B : Field (Torus Lc) (Lie N), (∀ f, ‖B f‖ ≤ r₀) →
      0 < Ieps K W β ε₂ (expField (β ^ (-(1 : ℝ) / 2) • B)) ∧ 0 < Ieps K W β ε₂ (1 : Field (Torus Lc) (SU N)) ∧
      |(-Real.log (Ieps K W β ε₂ (expField (β ^ (-(1 : ℝ) / 2) • B))) +
          Real.log (Ieps K W β ε₂ (1 : Field (Torus Lc) (SU N)))) -
        ∑ i ∈ range (j + 1), β ^ (-(i : ℝ) / 2) * torusPj K W H (K.fineSide Lc) i B| ≤
        (|C₁| + |torusPj K W H (K.fineSide Lc) (j + 1) B|) * β ^ (-((j : ℝ) + 1) / 2) := by
  obtain ⟨-, -, h3⟩ := hbody q W hC₂ H Lc
  obtain ⟨C₁, β₁, -, hb⟩ := h3 ε₂ h0 hle (j + 1) (by omega) r₀
  refine ⟨C₁, max β₁ 1, le_max_right _ _, fun β hβ B hB => ?_⟩
  obtain ⟨hp1, hp2, hb'⟩ := hb β ((le_max_left _ _).trans hβ) B hB
  refine ⟨hp1, hp2, ?_⟩
  rw [Real.log_div hp1.ne' hp2.ne'] at hb'
  have e : -Real.log (Ieps K W β ε₂ (expField (β ^ (-(1 : ℝ) / 2) • B))) +
      Real.log (Ieps K W β ε₂ (1 : Field (Torus Lc) (SU N))) =
      -(Real.log (Ieps K W β ε₂ (expField (β ^ (-(1 : ℝ) / 2) • B))) -
        Real.log (Ieps K W β ε₂ (1 : Field (Torus Lc) (SU N)))) := by ring
  rw [e]
  exact expansion_drop (P := fun i => torusPj K W H (K.fineSide Lc) i B) ((le_max_right _ _).trans hβ) hb'

theorem bound_sum {Lc : ℕ+} (B : Field (Torus Lc) (Lie N)) (f : Link (Torus Lc)) : ‖B f‖ ≤ ∑ f, ‖B f‖ :=
  Finset.single_le_sum (f := fun f => ‖B f‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ f)

/-- **Close Laplace integrals have the same coefficients.** -/
theorem torusPj_eq_of_close (K : Construction N ε) {q : ℕ} {W : Fin (q + 1) → LocalAction N c Cj}
    {C₂ ε₀ : ℝ} (hbody : _root_.YMFlow.M2.LaplaceAsymp.Body K c Cj C₂ ε₀)
    (hC₂ : SecondDerivBounds (W 0).toLocalTerms C₂) (H : HaarChart N) (Lc : ℕ+) {ε₂ : ℝ} (h0 : 0 < ε₂)
    (hle : ε₂ ≤ ε₀) (B B' : Field (Torus Lc) (Lie N)) {C c' β₀ : ℝ} (hc' : 0 < c')
    (hclose : ∀ β, β₀ ≤ β →
      |Real.log (Ieps K W β ε₂ (expField (β ^ (-(1 : ℝ) / 2) • B'))) -
        Real.log (Ieps K W β ε₂ (expField (β ^ (-(1 : ℝ) / 2) • B)))| ≤ C * Real.exp (-(c' * β)))
    (j : ℕ) : torusPj K W H (K.fineSide Lc) j B' = torusPj K W H (K.fineSide Lc) j B := by
  set r₀ := (∑ f, ‖B f‖) + ∑ f, ‖B' f‖
  have hB : ∀ f, ‖B f‖ ≤ r₀ := fun f =>
    (bound_sum B f).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _))
  have hB' : ∀ f, ‖B' f‖ ≤ r₀ := fun f =>
    (bound_sum B' f).trans (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => norm_nonneg _))
  obtain ⟨C₁, β₁, hβ₁, hb⟩ := body_expansion K hbody hC₂ H Lc h0 hle r₀ j
  obtain ⟨β₂, -, he⟩ := exp_neg_le_rpow hc' (((j : ℝ) + 1) / 2)
  set β₃ := max β₁ (max β₂ β₀)
  have hβ₃ : 0 < β₃ := lt_of_lt_of_le one_pos (hβ₁.trans (le_max_left _ _))
  have key := expansion_unique (C' := |C₁| + |torusPj K W H (K.fineSide Lc) (j + 1) B'| + |C|) (β₀' := β₃)
    (F := fun β => -Real.log (Ieps K W β ε₂ (expField (β ^ (-(1 : ℝ) / 2) • B))) +
      Real.log (Ieps K W β ε₂ (1 : Field (Torus Lc) (SU N))))
    (a := fun i => torusPj K W H (K.fineSide Lc) i B) (a' := fun i => torusPj K W H (K.fineSide Lc) i B')
    hβ₃ (fun β hβ => (hb β ((le_max_left _ _).trans hβ) B hB).2.2) (fun β (hβ : β₃ ≤ β) => ?_) j le_rfl
  · exact key.symm
  have h1 := (hb β ((le_max_left _ _).trans hβ) B' hB').2.2
  have h2 := hclose β ((le_max_right _ _).trans ((le_max_right _ _).trans hβ))
  have h3 := he β ((le_max_left _ _).trans ((le_max_right _ _).trans hβ))
  have h4 : C * Real.exp (-(c' * β)) ≤ |C| * β ^ (-((j : ℝ) + 1) / 2) := by
    rw [neg_div]
    exact (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_left h3 (abs_nonneg C))
  set x := β ^ (-((j : ℝ) + 1) / 2)
  set S' := ∑ i ∈ range (j + 1), β ^ (-(i : ℝ) / 2) * torusPj K W H (K.fineSide Lc) i B'
  set lB := Real.log (Ieps K W β ε₂ (expField (β ^ (-(1 : ℝ) / 2) • B)))
  set lB' := Real.log (Ieps K W β ε₂ (expField (β ^ (-(1 : ℝ) / 2) • B')))
  set l1 := Real.log (Ieps K W β ε₂ (1 : Field (Torus Lc) (SU N)))
  have e : -lB + l1 - S' = (-lB' + l1 - S') + (lB' - lB) := by ring
  show |-lB + l1 - S'| ≤ (|C₁| + |torusPj K W H (K.fineSide Lc) (j + 1) B'| + |C|) * x
  rw [e, add_mul]
  exact (abs_add_le _ _).trans (by linarith)

end YMFlow.M2.Proofs.Output
