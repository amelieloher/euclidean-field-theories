module

public import YMFlow.M2.Proofs.LaplaceAsymp.Asym1
import YMFlow.Lib.Laplace.Laplace06
import YMFlow.Lib.Laplace.RO1
import YMFlow.Lib.Series.Series02
public import YMFlow.Lib.Taylor.Taylor35
import YMFlow.Lib.Torus.Torus03

/-!
# `-log Z(s,B) = log κ₀ + P₀(B) + Σ_{m=1}^n s^m (cumulant sum)_m(B) + O(s^{n+1})`, uniformly in `|B| ≤ r₀`
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.LaplaceAsymp

open MeasureTheory Finset Matrix
open scoped RealInnerProductSpace

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

theorem abs_P0_le (K : Construction N ε) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj)
    (G : HaarChart N) (Lc : ℕ+) {r₀ : ℝ} (hr₀ : 0 ≤ r₀) : ∃ PB : ℝ, 0 ≤ PB ∧
    ∀ B : Field (Torus Lc) (Lie N), (∀ f, ‖B f‖ ≤ r₀) → |torusPj K W G (K.fineSide Lc) 0 B| ≤ PB := by
  set CP := ∑ f, ∑ f', |torusKprime K (W 0) Lc (K.fineSide Lc) f f'|
  refine ⟨CP * r₀ ^ 2 / 2, by positivity, fun B hB => ?_⟩
  simp only [torusPj, if_true]
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have h : |∑ f, ∑ f', torusKprime K (W 0) Lc (K.fineSide Lc) f f' * ⟪B f, B f'⟫| ≤ CP * r₀ ^ 2 := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [sum_mul]
    refine sum_le_sum fun f _ => (abs_sum_le_sum_abs _ _).trans ?_
    rw [sum_mul]
    refine sum_le_sum fun f' _ => ?_
    rw [abs_mul]
    have hi : |⟪B f, B f'⟫| ≤ r₀ ^ 2 := by
      rw [sq]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hB f) (hB f') (norm_nonneg _) hr₀)
    exact mul_le_mul_of_nonneg_left hi (abs_nonneg _)
  linarith

/-- **The expansion of `-log Z(s,B)`**, uniformly in `|B| ≤ r₀`. -/
theorem asym (K : Construction N ε) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj)
    (G : HaarChart N) (Lc : ℕ+) (n : ℕ) (hN : 1 ≤ N) {cM : ℝ} (hcM : 0 < cM)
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
    ∃ κ Ca s₃ : ℝ, 0 < s₃ ∧ s₃ ≤ 1 ∧ s₃ * r₀ < rF ∧ ∀ B : Field (Torus Lc) (Lie N), (∀ f, ‖B f‖ ≤ r₀) →
      ∀ s, 0 < s → s ≤ s₃ →
        0 < ∫ z, (regionSs K.b (K.fineSide Lc) N ε₁ s).indicator
          (fun z => Real.exp (-torusYs K W G s (emb z) B)) z ∧
        |-Real.log (∫ z, (regionSs K.b (K.fineSide Lc) N ε₁ s).indicator
            (fun z => Real.exp (-torusYs K W G s (emb z) B)) z) -
          (κ + torusPj K W G (K.fineSide Lc) 0 B +
            ∑ m ∈ Icc 1 n, s ^ m * torusCumSum K W G (K.fineSide Lc) m B)| ≤ Ca * s ^ (n + 1) := by
  obtain ⟨c₀, C₀, C₁, C₂, ρ, s₁, hc₀, hρ, hs₁0, hs₁1, hs₁b, hLH⟩ :=
    lapHyp_all K W G Lc n hN hcM hlow hsq hc₁ hcoer hε₁ hε hr₀ hW hF hrF hJ
  obtain ⟨CL, s₂, hs₂0, -, hL⟩ := Lib.Laplace.laplace_estimate (ι := FreeT K.b (K.fineSide Lc) × LieIdx N) n
    (C₀ := C₀) (C₁ := C₁) (C₂ := C₂) hc₀ hρ hs₁0
  obtain ⟨D, hD0, hD⟩ := Lib.Laplace.integral_Y0_polyP (ι := FreeT K.b (K.fineSide Lc) × LieIdx N) n
    (C₀ := C₀) (C₁ := C₁) hc₀
  obtain ⟨κ₀, hκ0, hκ⟩ := gaussExpT_eq (N := N) _ hM (torusGamma K (W 0) Lc (K.fineSide Lc))
    (fun e e' => rfl)
  obtain ⟨PB, hPB0, hPB⟩ := abs_P0_le K W G Lc hr₀
  obtain ⟨Cc, hlog⟩ := Lib.Laplace.abstract_log n
  set E := Real.exp PB * κ₀
  have hE0 : 0 < E := by positivity
  set A := max 1 (max (E * D) (E * |CL|))
  have hA1 : 1 ≤ A := le_max_left _ _
  have hA0 : 0 < A := by linarith
  set s₃ := min s₂ (min s₁ (1 / (2 * (n + 1) * A)))
  have hs₃0 : 0 < s₃ := lt_min hs₂0 (lt_min hs₁0 (by positivity))
  have hs₃1 : s₃ ≤ s₁ := (min_le_right _ _).trans (min_le_left _ _)
  refine ⟨Real.log κ₀, Cc * A ^ ((n + 1) * (n + 1)), s₃, hs₃0, hs₃1.trans hs₁1,
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hs₃1 hr₀) hs₁b, fun B hB s hs0 hs => ?_⟩
  have hLHB := hLH B hB
  have hLs := hL _ _ _ hLHB s hs0 (hs.trans (min_le_left _ _))
  obtain ⟨H0, Hc, Hp, -, -, -⟩ := hLHB
  set Z := ∫ z, (regionSs K.b (K.fineSide Lc) N ε₁ s).indicator
    (fun z => Real.exp (-torusYs K W G s (emb z) B)) z
  set P0 := torusPj K W G (K.fineSide Lc) 0 B
  set μ : ℕ → ℝ := fun m => Lib.Series.muC (gaussExpT (N := N) (torusGamma K (W 0) Lc (K.fineSide Lc)))
    (fun j V => torusYj K W G j (torusJB K (W 0) (K.fineSide Lc) B + V) B) m
  set a : ℕ → ℝ := fun m => ∫ y, Real.exp (-torusYj K W G 0 (emb y) B) *
    Lib.Laplace.polyP (fun j y => torusYj K W G j (emb y) B) n m y
  have hcoef : ∀ m ≤ n, a m = Real.exp (-P0) * κ₀⁻¹ * μ m := fun m hm =>
    coeff_eq K W G Lc hsq hκ hκ0 B n m hm
  have hsum : ∑ m ∈ range (n + 1), s ^ m * a m =
      Real.exp (-P0) * κ₀⁻¹ * (1 + ∑ m ∈ Icc 1 n, s ^ m * μ m) := by
    calc ∑ m ∈ range (n + 1), s ^ m * a m =
          ∑ m ∈ range (n + 1), s ^ m * (Real.exp (-P0) * κ₀⁻¹ * μ m) :=
          sum_congr rfl fun m hm => by rw [hcoef m (Nat.lt_succ_iff.1 (mem_range.1 hm))]
      _ = Real.exp (-P0) * κ₀⁻¹ * ∑ m ∈ range (n + 1), s ^ m * μ m := by
          rw [mul_sum]; exact sum_congr rfl fun m _ => by ring
      _ = _ := by
          rw [Lib.Series.sum_range_Icc (fun m => s ^ m * μ m)]
          simp only [μ, muC_zero, pow_zero, one_mul]
  set epk := Real.exp P0 * κ₀
  have hk : epk * (Real.exp (-P0) * κ₀⁻¹) = 1 := by
    simp only [epk, Real.exp_neg]
    field_simp
  have hepk0 : 0 < epk := by positivity
  have hP0 : P0 ≤ PB := (le_abs_self _).trans (hPB B hB)
  have hepk : epk ≤ E := mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hP0) hκ0.le
  set w := epk * Z - 1
  have hw : |w - ∑ j ∈ Icc 1 n, s ^ j * μ j| ≤ s ^ (n + 1) * A := by
    have h1 : w - ∑ j ∈ Icc 1 n, s ^ j * μ j = epk * (Z - ∑ m ∈ range (n + 1), s ^ m * a m) := by
      rw [hsum]
      linear_combination (1 + ∑ j ∈ Icc 1 n, s ^ j * μ j) * hk
    rw [h1, abs_mul, abs_of_pos hepk0]
    have h2 : epk * |Z - ∑ m ∈ range (n + 1), s ^ m * a m| ≤ E * (|CL| * s ^ (n + 1)) :=
      mul_le_mul hepk (hLs.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)))
        (abs_nonneg _) hE0.le
    have h3 : E * |CL| ≤ A := (le_max_right (E * D) _).trans (le_max_right _ _)
    nlinarith [pow_nonneg hs0.le (n + 1)]
  have hμ : ∀ j ∈ Icc 1 n, |μ j| ≤ A := by
    intro j hj
    have hjn : j ≤ n := (mem_Icc.1 hj).2
    have h1 : μ j = epk * a j := by
      rw [hcoef j hjn, ← mul_assoc, hk, one_mul]
    rw [h1, abs_mul, abs_of_pos hepk0]
    have h2 := (hD _ H0 Hc Hp j).2
    have h3 : E * D ≤ A := (le_max_left _ _).trans (le_max_right _ _)
    calc epk * |a j| ≤ E * D := mul_le_mul hepk h2 (abs_nonneg _) hE0.le
      _ ≤ A := h3
  have hc : ∀ m ≤ n, ∑ v ∈ range (n + 1), (-1) ^ v / (v : ℝ) *
      Lib.Torus.compSum (Fin v) n m (fun js => ∏ i, μ (js i)) = torusCumSum K W G (K.fineSide Lc) m B :=
    fun m hm => coef_cum _ _ hm
  have hsA : (n + 1) * s * A ≤ 1 / 2 := by
    have h1 : s ≤ 1 / (2 * (n + 1) * A) := hs.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  obtain ⟨hw0, hlw⟩ := hlog A s w μ (fun m => torusCumSum K W G (K.fineSide Lc) m B) hA1 hs0.le
    (hs.trans (hs₃1.trans hs₁1)) hsA hμ hw hc
  have hZ : Z = (1 + w) / epk := by
    simp only [w]
    field_simp
    ring
  have hZ0 : 0 < Z := by rw [hZ]; positivity
  refine ⟨hZ0, ?_⟩
  have hlogZ : -Real.log Z = -Real.log (1 + w) + (Real.log κ₀ + P0) := by
    rw [hZ, Real.log_div hw0.ne' hepk0.ne', Real.log_mul (Real.exp_pos _).ne' hκ0.ne', Real.log_exp]
    ring
  rw [hlogZ]
  have : -Real.log (1 + w) + (Real.log κ₀ + P0) - (Real.log κ₀ + P0 +
      ∑ m ∈ Icc 1 n, s ^ m * torusCumSum K W G (K.fineSide Lc) m B) =
      -Real.log (1 + w) - ∑ m ∈ Icc 1 n, s ^ m * torusCumSum K W G (K.fineSide Lc) m B := by ring
  rw [this]
  calc _ ≤ Cc * s ^ (n + 1) * A ^ ((n + 1) * (n + 1)) := hlw
    _ = Cc * A ^ ((n + 1) * (n + 1)) * s ^ (n + 1) := by ring

end YMFlow.M2.Proofs.LaplaceAsymp
