module

public import YMFlow.Lib.Laplace.RQ5
public import YMFlow.Lib.Laplace.RQ3
public import YMFlow.Lib.Laplace.RQ14

/-!
# Laplace's expansion in powers of `β = s^{-2}` with smooth coefficients

From `LapSetup.expansion` (`log I = d log s - φ(c(B),B)/s² - G(B,s) + O(s⁶)`, `G` smooth and even in `s`),
Taylor's formula for `G` in `s` and `LapSetup.region`: on every smaller region `R'` containing the balls
`closedBall (c B) ρ'`, `-log I_{R'} + d log s = Σ_{k<4} β^{1-k} γ_k(B) + O(s⁶)` with `γ_0 = φ(c(·),·)`,
`γ_1 = G(·,0)`, `γ_2 = ∂_s²G(·,0)/2`, `γ_3 = ∂_s⁴G(·,0)/24`, all smooth.

Taken from `YMFlow.M3.Proofs.Reproduction.LapNice`, only the declarations
that the requested files need.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Metric

namespace YMFlow.Lib.Laplace

section Slice

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem iteratedDeriv_slice_eq {G : P × ℝ → ℝ} (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G)
    (B : P) (s : ℝ) (k : ℕ) :
    iteratedDeriv k (fun s => G (B, s)) s = iteratedFDeriv ℝ k G (B, s) (fun _ => ((0 : P), (1 : ℝ))) := by
  have h : (fun s => G (B, s)) = (fun w => G ((B, 0) + w)) ∘ (ContinuousLinearMap.inr ℝ P ℝ) := by
    funext s; simp
  have hG' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w : P × ℝ => G ((B, 0) + w)) :=
    hG.comp (contDiff_const.add contDiff_id)
  rw [iteratedDeriv_eq_iteratedFDeriv, h, ContinuousLinearMap.iteratedFDeriv_comp_right _ hG' s
    (by exact_mod_cast le_top), iteratedFDeriv_comp_add_left]
  simp

/-- The `k`-th derivative in `s` at `s = 0` is smooth in `B`. -/
theorem contDiff_sliceDeriv {G : P × ℝ → ℝ} (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G) (k : ℕ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun B => iteratedDeriv k (fun s => G (B, s)) 0) := by
  have e : (fun B => iteratedDeriv k (fun s => G (B, s)) 0) =
      fun B => iteratedFDeriv ℝ k G (B, 0) (fun _ => ((0 : P), (1 : ℝ))) :=
    funext fun B => iteratedDeriv_slice_eq hG B 0 k
  rw [e]
  refine contDiff_infty.2 fun m => ?_
  have hD : ContDiff ℝ m (iteratedFDeriv ℝ k G) := hG.iteratedFDeriv_right (by exact_mod_cast le_top)
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => P × ℝ) ℝ (fun _ => ((0 : P), (1 : ℝ)))).contDiff.comp
    (hD.comp (contDiff_id.prodMk contDiff_const))

end Slice

/-- `Σ_{k<4} β^{1-k} g_k` for `β = s^{-2}`. -/
theorem sum_four_rpow {s : ℝ} (hs : 0 < s) (g : Fin 4 → ℝ) :
    ∑ k : Fin 4, ((s ^ 2)⁻¹ : ℝ) ^ ((1 : ℝ) - (k : ℕ)) * g k =
      (s ^ 2)⁻¹ * g 0 + g 1 + s ^ 2 * g 2 + s ^ 4 * g 3 := by
  rw [Fin.sum_univ_four]
  have h2 : ((s ^ 2)⁻¹ : ℝ) ^ ((1 : ℝ) - ((2 : Fin 4) : ℕ)) = s ^ 2 :=
    inv_sq_rpow_nat hs _ 2 (by norm_num)
  have h3 : ((s ^ 2)⁻¹ : ℝ) ^ ((1 : ℝ) - ((3 : Fin 4) : ℕ)) = s ^ 4 :=
    inv_sq_rpow_nat hs _ 4 (by norm_num)
  rw [h2, h3]
  simp

variable {ι : Type} [Fintype ι] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
variable {φ : EuclideanSpace ℝ ι × P → ℝ} {c : P → EuclideanSpace ℝ ι}
  {A : EuclideanSpace ℝ ι × P × ℝ → ℝ} {R Kc : Set (EuclideanSpace ℝ ι)} {r₀ r₁ ρ lam : ℝ}

/-- **Laplace's expansion in powers of `β = s^{-2}`**, on every smaller region. -/
theorem LapSetup.nice (h : LapSetup φ c A R Kc r₀ r₁ ρ lam) :
    ∃ γ : Fin 4 → P → ℝ, (∀ k, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (γ k)) ∧
      ∀ {R' : Set (EuclideanSpace ℝ ι)}, MeasurableSet R' → R' ⊆ R → ∀ {r ρ' : ℝ}, 0 < ρ' → r ≤ r₀ →
        (∀ B ∈ closedBall (0 : P) r, closedBall (c B) ρ' ⊆ R') →
        ∃ s₁ C : ℝ, 0 < s₁ ∧ ∀ B ∈ closedBall (0 : P) r, ∀ s ∈ Ioc 0 s₁,
          0 < lapI φ A R' B s ∧
          |-Real.log (lapI φ A R' B s) + Fintype.card ι * Real.log s -
            ∑ k : Fin 4, ((s ^ 2)⁻¹ : ℝ) ^ ((1 : ℝ) - (k : ℕ)) * γ k B| ≤ C * s ^ 6 := by
  obtain ⟨G, hG, hGe, s₀, C₀, hs₀, hexp⟩ := h.expansion
  set tc : ℕ → P → ℝ := fun n B => iteratedDeriv n (fun s => G (B, s)) 0 / n.factorial with htc
  set γv : Fin 4 → P → ℝ := ![fun B => φ (c B, B), tc 0, tc 2, tc 4] with hγv
  have g0 : γv 0 = fun B => φ (c B, B) := rfl
  have g1 : γv 1 = tc 0 := rfl
  have g2 : γv 2 = tc 2 := rfl
  have g3 : γv 3 = tc 4 := rfl
  refine ⟨γv, fun k => ?_, ?_⟩
  · have hcd : ∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (tc n) := fun n =>
      (contDiff_sliceDeriv hG n).div_const _
    fin_cases k
    · exact h.hφ.comp (h.hc.prodMk contDiff_id)
    · exact hcd 0
    · exact hcd 2
    · exact hcd 4
  intro R' hR' hR'R r ρ' hρ' hr hb
  obtain ⟨s₁, C₁, hs₁, hreg⟩ := h.region hR' hR'R hρ' hr hb
  obtain ⟨C₂, hC₂⟩ := taylor_slice_bound hG (isCompact_closedBall (0 : P) r₀) s₀ 5
  refine ⟨min s₀ s₁, C₀ + C₁ + C₂, lt_min hs₀ hs₁, fun B hB s hs => ?_⟩
  have hB₀ : B ∈ closedBall (0 : P) r₀ := closedBall_subset_closedBall hr hB
  have hs0 := hs.1
  obtain ⟨-, hlog⟩ := hexp B hB₀ s ⟨hs0, hs.2.trans (min_le_left _ _)⟩
  obtain ⟨hpos', hlog'⟩ := hreg B hB s ⟨hs0, hs.2.trans (min_le_right _ _)⟩
  have ht := hC₂ B hB₀ s ⟨hs0.le, hs.2.trans (min_le_left _ _)⟩
  have hodd : ∀ n, Odd n → iteratedDeriv n (fun s => G (B, s)) 0 = 0 := fun n hn =>
    iteratedDeriv_slice_odd hGe B hn
  have hsum : ∑ k ∈ Finset.range (5 + 1), iteratedDeriv k (fun s => G (B, s)) 0 / k.factorial * s ^ k =
      tc 0 B + tc 2 B * s ^ 2 + tc 4 B * s ^ 4 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hodd 1 (by decide), hodd 3 (by decide),
      hodd 5 (by decide), htc]
    ring
  rw [hsum, show 5 + 1 = 6 from rfl] at ht
  refine ⟨hpos', ?_⟩
  rw [sum_four_rpow hs0, g0, g1, g2, g3]
  rw [show (s ^ 2)⁻¹ * φ (c B, B) = φ (c B, B) / s ^ 2 by rw [div_eq_inv_mul]]
  have e1 := abs_le.1 hlog
  have e2 := abs_le.1 hlog'
  have e3 := abs_le.1 ht
  rw [abs_le]
  constructor <;> nlinarith [pow_pos hs0 6]

end YMFlow.Lib.Laplace
