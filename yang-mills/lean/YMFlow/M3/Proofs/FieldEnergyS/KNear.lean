module

public import YMFlow.M3.Proofs.FieldEnergyS.Chart

/-!
# l.fieldenergy, stage A2: the kernels of a gauge condition near the flat field

The chart bounds of `Chart` for `𝔨` and `(𝔨𝒟(0))⁻¹` (from `IsGaugeCondOn` at every field with small plaquettes),
and through `slice_near` (`Near`) their slices `t ↦ 𝔨_{exp(B(t))}`: `C^n` on a ball around `0` with derivatives of
order `m ≤ n` at most `m! M D^m e^{-c_n d}`, `d` the distance of the two labels, uniformly in the labels.
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace YMFlow.M3.Proofs.FieldEnergyS

variable {N : ℕ} {T : Type} {coarse : Pt ℤ → Prop} {tg : GaugeTarget ℤ N T} {δ c : ℝ} {C : ℕ → ℝ}
  {G : GaugeKernels ℤ N T}

/-- The chart bound for `𝔨`. -/
theorem chart_k_bound (hG : IsGaugeCondOn coarse tg δ c C G) (hc : 0 < c) {U : Field ℤ (SU N)}
    (hU : ∀ p : Plaq ℤ, absSU (hol U p) ≤ δ) (τ : T) (i : FLab N) (l : ℕ) :
    ‖iteratedFDeriv ℝ l (chartB (fun U => G.k U τ i) U) 0‖ ≤
      kCoef c C N l * Real.exp (-(c / (l + 1) * (pdist (tg.site τ) i.1.1 : ℝ))) := by
  refine chart_bound_gen (g := fun A => G.k (expMul A U) τ i) hc (tg.site τ, (0 : Dir)) i.1 l
    (slice_k hG hU τ i l) (fun Ad => ?_) (fun es α => ?_)
  · have h := ((hG U hU).2.2.2.2.2.2.1 l Ad τ i).2
    convert h using 3
    congr
  · have h := (hG U hU).2.2.2.2.2.2.2.2.1 l es α τ i
    convert h using 2
    congr

/-- The chart bound for `(𝔨𝒟(0))⁻¹`. -/
theorem chart_inv_bound (hG : IsGaugeCondOn coarse tg δ c C G) (hc : 0 < c) {U : Field ℤ (SU N)}
    (hU : ∀ p : Plaq ℤ, absSU (hol U p) ≤ δ) (φ : GLab N) (τ : T) (l : ℕ) :
    ‖iteratedFDeriv ℝ l (chartB (fun U => G.inv U φ τ) U) 0‖ ≤
      kCoef c C N l * Real.exp (-(c / (l + 1) * (pdist φ.1 (tg.site τ) : ℝ))) := by
  refine chart_bound_gen (g := fun A => G.inv (expMul A U) φ τ) hc (φ.1, (0 : Dir)) (tg.site τ, (0 : Dir)) l
    (slice_inv hG hU φ τ l) (fun Ad => ?_) (fun es α => ?_)
  · have h := ((hG U hU).2.2.2.2.2.2.2.1 l Ad φ τ).2
    convert h using 3
    congr
  · have h := (hG U hU).2.2.2.2.2.2.2.2.2 l es α φ τ
    convert h using 2
    congr

/-- The sum of the coefficients up to the order `n`. -/
def kSum (c : ℝ) (C : ℕ → ℝ) (N n : ℕ) : ℝ := ∑ l ∈ Finset.range (n + 1), kCoef c C N l

theorem kSum_nonneg (c : ℝ) (C : ℕ → ℝ) (N n : ℕ) : 0 ≤ kSum c C N n :=
  Finset.sum_nonneg fun l _ => kCoef_nonneg c C N l

/-- The bound of order `l ≤ n` is at most the bound with the rate of order `n`. -/
theorem kexp_le (hc : 0 ≤ c) (C : ℕ → ℝ) (N : ℕ) {l n : ℕ} (hl : l ≤ n) {d : ℝ} (hd : 0 ≤ d) :
    kCoef c C N l * Real.exp (-(c / (l + 1) * d)) ≤ kSum c C N n * Real.exp (-(c / (n + 1) * d)) := by
  refine mul_le_mul ?_ ?_ (Real.exp_pos _).le (kSum_nonneg c C N n)
  · exact Finset.single_le_sum (f := fun l => kCoef c C N l) (fun l _ => kCoef_nonneg c C N l)
      (Finset.mem_range.2 (by omega))
  · rw [Real.exp_le_exp, neg_le_neg_iff]
    refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hc (by positivity) ?_) hd
    exact_mod_cast Nat.succ_le_succ hl

/-- **The slices of `𝔨` near the flat field.** -/
theorem near_k (hG : IsGaugeCondOn coarse tg δ c C G) (hc : 0 < c) (H : HaarChart N) (hN : 0 < N) (hδ : 0 < δ)
    {k : ℕ} (es : Fin k → Link ℤ) (Ys : Fin k → Lie N) (n : ℕ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ D : ℝ, 0 ≤ D ∧ ∀ (τ : T) (i : FLab N), ∀ t ∈ Metric.ball (0 : Fin k → ℝ) ρ,
      ContDiffAt ℝ n (fun t : Fin k → ℝ => G.k (expField (0 + ∑ r, t r • atLink (es r) (Ys r))) τ i) t ∧
      ∀ m ≤ n, ‖iteratedFDeriv ℝ m
        (fun t : Fin k → ℝ => G.k (expField (0 + ∑ r, t r • atLink (es r) (Ys r))) τ i) t‖ ≤
          m.factorial * (kSum c C N n * Real.exp (-(c / (n + 1) * (pdist (tg.site τ) i.1.1 : ℝ)))) * D ^ m := by
  obtain ⟨ρ, hρ, D, hD, h⟩ := slice_near (R := ℤ) H hN hδ es Ys n
  refine ⟨ρ, hρ, D, hD, fun τ i => h (fun U => G.k U τ i) _ fun U hU => ⟨?_, fun l hl => ?_⟩⟩
  · exact ((hG U hU).2.2.2.2.1 τ i).contDiffAt
  · exact (chart_k_bound hG hc hU τ i l).trans (kexp_le hc.le C N hl (by positivity))

/-- **The slices of `(𝔨𝒟(0))⁻¹` near the flat field.** -/
theorem near_inv (hG : IsGaugeCondOn coarse tg δ c C G) (hc : 0 < c) (H : HaarChart N) (hN : 0 < N)
    (hδ : 0 < δ) {k : ℕ} (es : Fin k → Link ℤ) (Ys : Fin k → Lie N) (n : ℕ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ D : ℝ, 0 ≤ D ∧ ∀ (φ : GLab N) (τ : T), ∀ t ∈ Metric.ball (0 : Fin k → ℝ) ρ,
      ContDiffAt ℝ n (fun t : Fin k → ℝ => G.inv (expField (0 + ∑ r, t r • atLink (es r) (Ys r))) φ τ) t ∧
      ∀ m ≤ n, ‖iteratedFDeriv ℝ m
        (fun t : Fin k → ℝ => G.inv (expField (0 + ∑ r, t r • atLink (es r) (Ys r))) φ τ) t‖ ≤
          m.factorial * (kSum c C N n * Real.exp (-(c / (n + 1) * (pdist φ.1 (tg.site τ) : ℝ)))) * D ^ m := by
  obtain ⟨ρ, hρ, D, hD, h⟩ := slice_near (R := ℤ) H hN hδ es Ys n
  refine ⟨ρ, hρ, D, hD, fun φ τ => h (fun U => G.inv U φ τ) _ fun U hU => ⟨?_, fun l hl => ?_⟩⟩
  · exact ((hG U hU).2.2.2.2.2.1 φ τ).contDiffAt
  · exact (chart_inv_bound hG hc hU φ τ l).trans (kexp_le hc.le C N hl (by positivity))

end YMFlow.M3.Proofs.FieldEnergyS
