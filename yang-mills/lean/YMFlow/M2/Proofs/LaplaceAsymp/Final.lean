module

public import YMFlow.M2.Proofs.LaplaceAsymp.Asym2
public import YMFlow.M2.Proofs.LaplaceAsymp.Jeq
import YMFlow.Lib.Laplace.Laplace02
import YMFlow.Lib.Taylor.Taylor26
public import YMFlow.Lib.Taylor.Taylor35

/-!
# The expansion of `-log(I(exp(β^{-1/2}B))/I(1))` on one torus
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.LaplaceAsymp

open MeasureTheory Finset Matrix Module
open scoped RealInnerProductSpace

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

theorem torusPj_zero_zero (K : Construction N ε) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj)
    (G : HaarChart N) (Lc : ℕ+) :
    torusPj K W G (K.fineSide Lc) 0 (0 : Field (Torus Lc) (Lie N)) = 0 := by
  simp [torusPj]

theorem expand (K : Construction N ε) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj)
    (H G : HaarChart N) (Lc : ℕ+) (n : ℕ) (hN : 1 ≤ N) {cM : ℝ} (hcM : 0 < cM)
    (hM : (stepMatT K.params Lc (K.fineSide Lc) (W 0).kernel).PosDef)
    (hlow : ∀ D : FreeT K.params.b (K.fineSide Lc) → Lie N, cM * ∑ e, ‖D e‖ ^ 2 ≤
        ∑ e, ∑ e', stepMatT K.params Lc (K.fineSide Lc) (W 0).kernel e e' * ⟪D e, D e'⟫)
    (hsq : ∀ (x : FreeT K.params.b (K.fineSide Lc) → ℝ) (B : Link (Torus Lc) → ℝ),
        x ⬝ᵥ (KMat K.params (K.fineSide Lc) (W 0).kernel *ᵥ x) +
          (B - TbMat K.params Lc (K.fineSide Lc) *ᵥ x) ⬝ᵥ (B - TbMat K.params Lc (K.fineSide Lc) *ᵥ x) =
        (x - jFieldT K.params Lc (K.fineSide Lc) (W 0).kernel B) ⬝ᵥ
            (stepMatT K.params Lc (K.fineSide Lc) (W 0).kernel *ᵥ
              (x - jFieldT K.params Lc (K.fineSide Lc) (W 0).kernel B)) +
          B ⬝ᵥ (Matrix.of (primeT K.params Lc (K.fineSide Lc) (W 0).kernel) *ᵥ B))
    {c₁ C ε₀ ε₁ rF : ℝ} (hc₁ : 0 < c₁)
    (hcoer : ∀ (A : Field (Torus (K.fineSide Lc)) (Lie N)) (B : Field (Torus Lc) (Lie N)),
        (∀ e, inTreeT K.b e → A e = 0) → (∀ e, ‖A e‖ ≤ 2 * ε₀) → (∀ f, ‖B f‖ ≤ 2 * ε₀) →
        c₁ * ∑ e, ‖A e‖ ^ 2 - C * (⨆ f, ‖B f‖) * Real.sqrt (∑ e, ‖A e‖ ^ 2) ≤
          torusPhi K (W 0) (expField A) (expField B))
    (hε₁ : 0 < ε₁) (hε : ε₁ ≤ ε₀)
    (hW : ∀ (h : Fin (q + 1)) (A : Field (Torus (K.fineSide Lc)) (Lie N)), ‖A‖ < rF →
      ContinuousAt (fun A => (W h).onTorus (expField A)) A)
    (hF : ∀ w : Field (Torus (K.fineSide Lc)) (Lie N) × Field (Torus Lc) (Lie N), ‖w‖ < rF →
      ContinuousAt (Lib.Taylor.Fphi K (W 0) Lc) w)
    (hrF : 2 * ε₁ < rF) (hJ : 2 * ε₁ < G.r) (hδ : 4 * ε₁ ≤ K.δ₀)
    (hlog : ∀ V : SU N, absSU V ≤ ε₁ → ∃ X : Lie N, ‖X‖ ≤ 2 * ε₁ ∧ expSU X = V) (r₀ : ℝ) :
    ∃ C β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β → ∀ B : Field (Torus Lc) (Lie N), (∀ f, ‖B f‖ ≤ r₀) →
      0 < Ieps K W β ε₁ (expField (β ^ (-(1 : ℝ) / 2) • B)) ∧
      0 < Ieps K W β ε₁ (1 : Field (Torus Lc) (SU N)) ∧
      |-Real.log (Ieps K W β ε₁ (expField (β ^ (-(1 : ℝ) / 2) • B)) /
            Ieps K W β ε₁ (1 : Field (Torus Lc) (SU N))) -
          (torusPj K W H (K.fineSide Lc) 0 B +
            ∑ j ∈ Finset.Icc 1 n, β ^ (-(j : ℝ) / 2) * torusPj K W H (K.fineSide Lc) j B)| ≤
        C * β ^ (-((n : ℝ) + 1) / 2) := by
  set r₀' := max r₀ 0
  obtain ⟨κ, Ca, s₃, hs₃0, -, hs₃r, hasym⟩ := asym K W G Lc n hN hcM hM hlow hsq hc₁ hcoer hε₁ hε
    (le_max_right r₀ 0) hW hF hrF hJ
  refine ⟨2 * Ca, s₃⁻¹ ^ 2, by positivity, fun β hβ B hB => ?_⟩
  have hβ0 : 0 < β := lt_of_lt_of_le (by positivity) hβ
  obtain ⟨hs0, hs2, -⟩ := beta_s hβ0
  have hss₃ : β ^ (-(1 : ℝ) / 2) ≤ s₃ := by
    have h1 : s₃⁻¹ ^ 2 ≤ (β ^ (-(1 : ℝ) / 2))⁻¹ ^ 2 := by rw [hs2]; exact hβ
    have h2 : s₃⁻¹ ≤ (β ^ (-(1 : ℝ) / 2))⁻¹ :=
      (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h1
    exact (inv_le_inv₀ hs₃0 hs0).1 h2
  have hB' : ∀ f, ‖B f‖ ≤ r₀' := fun f => (hB f).trans (le_max_left _ _)
  have h0' : ∀ f, ‖(0 : Field (Torus Lc) (Lie N)) f‖ ≤ r₀' := fun f => by simp [r₀']
  have hsB : ∀ B : Field (Torus Lc) (Lie N), (∀ f, ‖B f‖ ≤ r₀') →
      ‖β ^ (-(1 : ℝ) / 2) • B‖ < rF := fun B hB => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs0]
    calc β ^ (-(1 : ℝ) / 2) * ‖B‖ ≤ s₃ * r₀' :=
          mul_le_mul hss₃ (norm_le_of_forall (le_max_right _ _) hB) (norm_nonneg _) hs₃0.le
      _ < rF := hs₃r
  have hI := fun (B : Field (Torus Lc) (Lie N)) (hB : ∀ f, ‖B f‖ ≤ r₀') =>
    Ieps_scaled K W G Lc hε₁ hJ hδ hlog hβ0 B
      (continuousOn_integrandI K W Lc hW hF hε₁ hrF β _ (hsB B hB))
  have h1 : (1 : Field (Torus Lc) (SU N)) = expField (β ^ (-(1 : ℝ) / 2) • (0 : Field (Torus Lc) (Lie N))) := by
    rw [smul_zero, Lib.Taylor.expField_zero]
  rw [h1, hI B hB', hI 0 h0']
  obtain ⟨hZB, hasB⟩ := hasym B hB' _ hs0 hss₃
  obtain ⟨hZ0, has0⟩ := hasym 0 h0' _ hs0 hss₃
  have hJ0 : 0 < G.J 0 := G.J_pos 0 (Metric.mem_ball_self G.r_pos)
  set s := β ^ (-(1 : ℝ) / 2)
  set pref := s ^ finrank ℝ (EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N)) *
    G.J 0 ^ Fintype.card (FreeT K.b (K.fineSide Lc))
  have hpref : 0 < pref := by positivity
  refine ⟨mul_pos hpref hZB, mul_pos hpref hZ0, ?_⟩
  rw [mul_div_mul_left _ _ hpref.ne', Real.log_div hZB.ne' hZ0.ne']
  simp only [torusPj_chart K W H G]
  rw [torusPj_zero_zero, add_zero] at has0
  have hsum : ∑ j ∈ Finset.Icc 1 n, β ^ (-(j : ℝ) / 2) * torusPj K W G (K.fineSide Lc) j B =
      ∑ j ∈ Icc 1 n, s ^ j * torusCumSum K W G (K.fineSide Lc) j B -
        ∑ j ∈ Icc 1 n, s ^ j * torusCumSum K W G (K.fineSide Lc) j (0 : Field (Torus Lc) (Lie N)) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun j hj => ?_
    have hj0 : j ≠ 0 := by simp only [mem_Icc] at hj; omega
    rw [Lib.Laplace.beta_pow_j hβ0 j, torusPj, if_neg hj0, mul_sub]
  rw [hsum, beta_pow_succ hβ0 n]
  set X := ∫ z, (regionSs K.b (K.fineSide Lc) N ε₁ s).indicator
    (fun z => Real.exp (-torusYs K W G s (emb z) B)) z
  set Y := ∫ z, (regionSs K.b (K.fineSide Lc) N ε₁ s).indicator
    (fun z => Real.exp (-torusYs K W G s (emb z) (0 : Field (Torus Lc) (Lie N)))) z
  have : -(Real.log X - Real.log Y) - (torusPj K W G (K.fineSide Lc) 0 B +
      (∑ j ∈ Icc 1 n, s ^ j * torusCumSum K W G (K.fineSide Lc) j B -
        ∑ j ∈ Icc 1 n, s ^ j * torusCumSum K W G (K.fineSide Lc) j (0 : Field (Torus Lc) (Lie N)))) =
      (-Real.log X - (κ + torusPj K W G (K.fineSide Lc) 0 B +
        ∑ m ∈ Icc 1 n, s ^ m * torusCumSum K W G (K.fineSide Lc) m B)) -
      (-Real.log Y - (κ + ∑ m ∈ Icc 1 n, s ^ m * torusCumSum K W G (K.fineSide Lc) m (0 : Field (Torus Lc) (Lie N)))) := by ring
  rw [this]
  calc _ ≤ _ := abs_sub _ _
    _ ≤ Ca * s ^ (n + 1) + Ca * s ^ (n + 1) := add_le_add hasB has0
    _ = 2 * Ca * s ^ (n + 1) := by ring

end YMFlow.M2.Proofs.LaplaceAsymp
