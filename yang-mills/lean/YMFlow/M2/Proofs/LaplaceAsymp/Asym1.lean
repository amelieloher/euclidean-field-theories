module

public import YMFlow.M2.Proofs.LaplaceAsymp.GaussId
public import YMFlow.M2.Proofs.LaplaceAsymp.LogCum
public import YMFlow.Lib.Laplace.Laplace02
public import YMFlow.Lib.Taylor.Taylor35

/-!
# The hypotheses of the Laplace estimate, uniformly in `|B| ≤ r₀`
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.LaplaceAsymp

open MeasureTheory Finset Matrix
open scoped RealInnerProductSpace

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-- **`LapHyp` for every `|B| ≤ r₀`**, with one set of constants. -/
theorem lapHyp_all (K : Construction N ε) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj)
    (G : HaarChart N) (Lc : ℕ+) (n : ℕ) (hN : 1 ≤ N) {cM : ℝ} (hcM : 0 < cM)
    (hlow : ∀ D : FreeT K.params.b (K.fineSide Lc) → Lie N, cM * ∑ e, ‖D e‖ ^ 2 ≤
        ∑ e, ∑ e', stepMatT K.params Lc (K.fineSide Lc) (W 0).kernel e e' * ⟪D e, D e'⟫)
    (hsq : ∀ (x : FreeT K.params.b (K.fineSide Lc) → ℝ) (B : Link (Torus Lc) → ℝ),
        x ⬝ᵥ (KMat K.params (K.fineSide Lc) (W 0).kernel *ᵥ x) +
          (B - TbMat K.params Lc (K.fineSide Lc) *ᵥ x) ⬝ᵥ (B - TbMat K.params Lc (K.fineSide Lc) *ᵥ x) =
        (x - jFieldT K.params Lc (K.fineSide Lc) (W 0).kernel B) ⬝ᵥ
            (stepMatT K.params Lc (K.fineSide Lc) (W 0).kernel *ᵥ
              (x - jFieldT K.params Lc (K.fineSide Lc) (W 0).kernel B)) +
          B ⬝ᵥ (Matrix.of (primeT K.params Lc (K.fineSide Lc) (W 0).kernel) *ᵥ B))
    {c₁ C ε₀ ε₁ r₀ rF : ℝ} (hc₁ : 0 < c₁)
    (hcoer : ∀ (A : Field (Torus (K.fineSide Lc)) (Lie N)) (B : Field (Torus Lc) (Lie N)),
        (∀ e, inTreeT K.b e → A e = 0) → (∀ e, ‖A e‖ ≤ 2 * ε₀) → (∀ f, ‖B f‖ ≤ 2 * ε₀) →
        c₁ * ∑ e, ‖A e‖ ^ 2 - C * (⨆ f, ‖B f‖) * Real.sqrt (∑ e, ‖A e‖ ^ 2) ≤
          torusPhi K (W 0) (expField A) (expField B))
    (hε₁ : 0 < ε₁) (hε : ε₁ ≤ ε₀) (hr₀ : 0 ≤ r₀)
    (hW : ∀ (h : Fin (q + 1)) (A : Field (Torus (K.fineSide Lc)) (Lie N)), ‖A‖ < rF →
      ContinuousAt (fun A => (W h).onTorus (expField A)) A)
    (hF : ∀ w : Field (Torus (K.fineSide Lc)) (Lie N) × Field (Torus Lc) (Lie N), ‖w‖ < rF →
      ContinuousAt (Lib.Taylor.Fphi K (W 0) Lc) w)
    (hrF : 2 * ε₁ < rF) (hJ : 2 * ε₁ < G.r) :
    ∃ c₀ C₀ C₁ C₂ ρ s₁ : ℝ, 0 < c₀ ∧ 0 < ρ ∧ 0 < s₁ ∧ s₁ ≤ 1 ∧ s₁ * r₀ < rF ∧
      ∀ B : Field (Torus Lc) (Lie N), (∀ f, ‖B f‖ ≤ r₀) →
        Lib.Laplace.LapHyp n c₀ C₀ C₁ C₂ ρ s₁ (fun s z => torusYs K W G s (emb z) B)
          (fun j z => torusYj K W G j (emb z) B) (fun s => regionSs K.b (K.fineSide Lc) N ε₁ s) := by
  set m := min (2 * ε₀) (rF / 2)
  have hm0 : 0 < m := lt_min (by linarith) (by linarith)
  set s₁ := min 1 (m / (r₀ + 1))
  have hs₁0 : 0 < s₁ := lt_min one_pos (by positivity)
  have hs₁1 : s₁ ≤ 1 := min_le_left _ _
  have hs₁r : s₁ * r₀ ≤ m := by
    have h1 : s₁ * (r₀ + 1) ≤ m := by
      have := min_le_right 1 (m / (r₀ + 1))
      rwa [le_div_iff₀ (by linarith)] at this
    nlinarith
  have hs₁a : s₁ * r₀ ≤ 2 * ε₀ := hs₁r.trans (min_le_left _ _)
  have hs₁b : s₁ * r₀ < rF := lt_of_le_of_lt (hs₁r.trans (min_le_right _ _)) (by linarith)
  obtain ⟨C0a, hY0⟩ := Y0_lower K W G Lc hcM hlow hsq hr₀
  obtain ⟨C₁, -, hYj⟩ := Yj_emb_bound K W G Lc n hr₀
  obtain ⟨ρ, hρ, C₂, hTay⟩ := taylor_hyp K W G Lc n hN hr₀ hε₁
  obtain ⟨C0b, hco⟩ := coer_hyp K W G Lc hc₁ hε₁ hcoer hε hr₀ hs₁a hW hrF hJ
  set c₀ := min (cM / 4) (c₁ / 2)
  set C₀ := max C0a C0b
  refine ⟨c₀, C₀, C₁, C₂, ρ, s₁, lt_min (by positivity) (by positivity), hρ, hs₁0, hs₁1, hs₁b,
    fun B hB => ⟨fun y => ?_, fun j hj => (hYj B hB j hj).1, fun j _ hj y => (hYj B hB j hj).2 y,
      fun s hs0 hs y hy => hTay B hB s hs0 (hs.trans hs₁1) y hy, fun s hs0 hs y hy => ?_,
      fun s hs0 hs => ?_⟩⟩
  · have h1 := hY0 B hB y
    have h2 : c₀ * ‖y‖ ^ 2 ≤ cM / 4 * ‖y‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
    have h3 : C0a ≤ C₀ := le_max_left _ _
    linarith
  · have h1 := hco B hB s hs0 hs (hs.trans hs₁1) y hy
    have h2 : c₀ * ‖y‖ ^ 2 ≤ c₁ / 2 * ‖y‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
    have h3 : C0b ≤ C₀ := le_max_right _ _
    linarith
  · refine aesm_Ys K W G Lc hW hF hε₁ hrF hJ s B ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs0]
    have := norm_le_of_forall hr₀ hB
    calc s * ‖B‖ ≤ s₁ * r₀ := mul_le_mul hs this (norm_nonneg _) hs₁0.le
      _ < rF := hs₁b

end YMFlow.M2.Proofs.LaplaceAsymp
