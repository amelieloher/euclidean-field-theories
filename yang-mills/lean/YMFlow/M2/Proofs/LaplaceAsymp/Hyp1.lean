module

public import YMFlow.M2.Proofs.LaplaceAsymp.NormE
public import YMFlow.M2.Proofs.LaplaceAsymp.Y0Eq
public import YMFlow.M2.Proofs.LaplaceAsymp.YjBound
import YMFlow.Lib.SUChart.SUChart06

/-!
# The hypotheses of the Laplace estimate (1): `Y₀` is coercive, `Y_j` are polynomially bounded
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.LaplaceAsymp

open Matrix Finset
open scoped RealInnerProductSpace

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

theorem norm_JB_le (K : Construction N ε) (Kk : Kern) (Lc : ℕ+) {r₀ : ℝ} (hr₀ : 0 ≤ r₀)
    (B : Field (Torus Lc) (Lie N)) (hB : ∀ f, ‖B f‖ ≤ r₀) (e : Link (Torus (K.fineSide Lc))) :
    ‖∑ f, jmapT K.params Lc (K.fineSide Lc) Kk e f • B f‖ ≤
      (∑ e', ∑ f, |jmapT K.params Lc (K.fineSide Lc) Kk e' f|) * r₀ := by
  refine (norm_sum_le _ _).trans ?_
  calc ∑ f, ‖jmapT K.params Lc (K.fineSide Lc) Kk e f • B f‖ ≤
        ∑ f, |jmapT K.params Lc (K.fineSide Lc) Kk e f| * r₀ := sum_le_sum fun f _ => by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hB f) (abs_nonneg _)
    _ = (∑ f, |jmapT K.params Lc (K.fineSide Lc) Kk e f|) * r₀ := by rw [sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (single_le_sum (f := fun e' =>
          ∑ f, |jmapT K.params Lc (K.fineSide Lc) Kk e' f|)
          (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ e)) hr₀

/-- **`Y₀` is coercive**, uniformly in `|B| ≤ r₀`. -/
theorem Y0_lower (K : Construction N ε) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj)
    (G : HaarChart N) (Lc : ℕ+) {cM : ℝ} (hcM : 0 < cM)
    (hlow : ∀ D : FreeT K.params.b (K.fineSide Lc) → Lie N, cM * ∑ e, ‖D e‖ ^ 2 ≤
        ∑ e, ∑ e', stepMatT K.params Lc (K.fineSide Lc) (W 0).kernel e e' * ⟪D e, D e'⟫)
    (hsq : ∀ (x : FreeT K.params.b (K.fineSide Lc) → ℝ) (B : Link (Torus Lc) → ℝ),
        x ⬝ᵥ (KMat K.params (K.fineSide Lc) (W 0).kernel *ᵥ x) +
          (B - TbMat K.params Lc (K.fineSide Lc) *ᵥ x) ⬝ᵥ (B - TbMat K.params Lc (K.fineSide Lc) *ᵥ x) =
        (x - jFieldT K.params Lc (K.fineSide Lc) (W 0).kernel B) ⬝ᵥ
            (stepMatT K.params Lc (K.fineSide Lc) (W 0).kernel *ᵥ
              (x - jFieldT K.params Lc (K.fineSide Lc) (W 0).kernel B)) +
          B ⬝ᵥ (Matrix.of (primeT K.params Lc (K.fineSide Lc) (W 0).kernel) *ᵥ B))
    {r₀ : ℝ} (hr₀ : 0 ≤ r₀) : ∃ C₀ : ℝ, ∀ B : Field (Torus Lc) (Lie N), (∀ f, ‖B f‖ ≤ r₀) →
      ∀ z : EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N),
        cM / 4 * ‖z‖ ^ 2 - C₀ ≤ torusYj K W G 0 (emb z) B := by
  set CJ := ∑ e', ∑ f, |jmapT K.params Lc (K.fineSide Lc) (W 0).kernel e' f|
  set CP := ∑ f, ∑ f', |primeT K.params Lc (K.fineSide Lc) (W 0).kernel f f'|
  set nF : ℝ := (Fintype.card (FreeT K.b (K.fineSide Lc)) : ℝ)
  refine ⟨cM / 2 * (nF * (CJ * r₀) ^ 2) + CP * r₀ ^ 2 / 2, fun B hB z => ?_⟩
  rw [Y0_eq K W G Lc hsq _ (fun e he => emb_tree z e he) B]
  set V := emb z - torusJB K (W 0) (K.fineSide Lc) B
  have hq : cM * ∑ f : FreeT K.b (K.fineSide Lc), ‖V f.1‖ ^ 2 ≤
      qForm (stepMatT K.params Lc (K.fineSide Lc) (W 0).kernel) V := hlow fun f => V f.1
  have hV : ∀ f : FreeT K.b (K.fineSide Lc), ‖Lib.SUChart.coordE _ N z f‖ ^ 2 / 2 - (CJ * r₀) ^ 2 ≤ ‖V f.1‖ ^ 2 := by
    intro f
    have h1 : V f.1 = Lib.SUChart.coordE _ N z f - torusJB K (W 0) (K.fineSide Lc) B f.1 := by
      simp only [V, Pi.sub_apply, emb_free]
    have h2 : ‖torusJB K (W 0) (K.fineSide Lc) B f.1‖ ≤ CJ * r₀ := norm_JB_le K _ Lc hr₀ B hB f.1
    have h3 := norm_sub_norm_le (Lib.SUChart.coordE _ N z f) (torusJB K (W 0) (K.fineSide Lc) B f.1)
    rw [h1]
    have h4 := norm_nonneg (Lib.SUChart.coordE _ N z f - torusJB K (W 0) (K.fineSide Lc) B f.1)
    have h5 := norm_nonneg (torusJB K (W 0) (K.fineSide Lc) B f.1)
    set a := ‖Lib.SUChart.coordE _ N z f‖
    set b := ‖torusJB K (W 0) (K.fineSide Lc) B f.1‖
    set c := ‖Lib.SUChart.coordE _ N z f - torusJB K (W 0) (K.fineSide Lc) B f.1‖
    have hb2 : b ^ 2 ≤ (CJ * r₀) ^ 2 := pow_le_pow_left₀ h5 h2 2
    have key : a ^ 2 / 2 - b ^ 2 ≤ c ^ 2 := by
      rcases le_total b a with hab | hab
      · have : (a - b) ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ (by linarith) h3 2
        nlinarith [sq_nonneg (a - 2 * b)]
      · have ha : 0 ≤ a := norm_nonneg _
        have : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha hab 2
        nlinarith [sq_nonneg c]
    linarith
  have hsum : ‖z‖ ^ 2 / 2 - nF * (CJ * r₀) ^ 2 ≤ ∑ f : FreeT K.b (K.fineSide Lc), ‖V f.1‖ ^ 2 := by
    rw [← sum_norm_coordE_sq z, sum_div]
    have := sum_le_sum fun f (_ : f ∈ (univ : Finset (FreeT K.b (K.fineSide Lc)))) => hV f
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul] at this
    linarith
  have hP : -(CP * r₀ ^ 2 / 2) ≤ torusPj K W G (K.fineSide Lc) 0 B := by
    simp only [torusPj, if_true, torusKprime]
    have : -(CP * r₀ ^ 2) ≤ ∑ f, ∑ f', primeT K.params Lc (K.fineSide Lc) (W 0).kernel f f' *
        ⟪B f, B f'⟫ := by
      rw [neg_le, ← sum_neg_distrib, sum_mul]
      refine sum_le_sum fun f _ => ?_
      rw [← sum_neg_distrib, sum_mul]
      refine sum_le_sum fun f' _ => ?_
      have hi : |⟪B f, B f'⟫| ≤ r₀ ^ 2 := by
        rw [sq]
        exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hB f) (hB f') (norm_nonneg _) hr₀)
      have := abs_mul (primeT K.params Lc (K.fineSide Lc) (W 0).kernel f f') ⟪B f, B f'⟫
      have := neg_abs_le (primeT K.params Lc (K.fineSide Lc) (W 0).kernel f f' * ⟪B f, B f'⟫)
      have := mul_le_mul_of_nonneg_left hi (abs_nonneg (primeT K.params Lc (K.fineSide Lc)
        (W 0).kernel f f'))
      linarith
    linarith
  nlinarith

/-- **`Y_j` along `emb`**: continuous, with `|Y_j| ≤ C (1 + ‖z‖)^{j+2}` uniformly in `|B| ≤ r₀`. -/
theorem Yj_emb_bound (K : Construction N ε) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj)
    (G : HaarChart N) (Lc : ℕ+) (n : ℕ) {r₀ : ℝ} (hr₀ : 0 ≤ r₀) : ∃ C₁ : ℝ, 0 ≤ C₁ ∧
      ∀ B : Field (Torus Lc) (Lie N), (∀ f, ‖B f‖ ≤ r₀) → ∀ j ≤ n,
        Continuous (fun z : EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N) =>
          torusYj K W G j (emb z) B) ∧
        ∀ z : EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N),
          |torusYj K W G j (emb z) B| ≤ C₁ * (1 + ‖z‖) ^ (j + 2) := by
  choose CC hCC0 hCCc hCCb using fun j => torusYj_cont_bound K W G Lc j
  set CY := ∑ j ∈ range (n + 1), CC j
  have hCY : ∀ j ≤ n, CC j ≤ CY := fun j hj =>
    single_le_sum (fun i _ => hCC0 i) (mem_range.2 (Nat.lt_succ_of_le hj))
  have hCY0 : 0 ≤ CY := sum_nonneg fun i _ => hCC0 i
  have hR : 1 ≤ 1 + r₀ := by linarith
  refine ⟨CY * (1 + r₀) ^ (n + 2), mul_nonneg hCY0 (by positivity), fun B hB j hj => ⟨?_, fun z => ?_⟩⟩
  · have hf : Continuous fun z : EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N) =>
        ((emb z, B) : Field (Torus (K.fineSide Lc)) (Lie N) × Field (Torus Lc) (Lie N)) :=
      continuous_emb.prodMk continuous_const
    have h := Continuous.comp (g := fun p : Field (Torus (K.fineSide Lc)) (Lie N) ×
      Field (Torus Lc) (Lie N) => torusYj K W G j p.1 p.2) (hCCc j) hf
    exact h.congr fun x => by simp only [Function.comp_apply]
  · have hBn : ‖B‖ ≤ r₀ := norm_le_of_forall hr₀ hB
    have h1 : 1 + ‖(emb z : Field (Torus (K.fineSide Lc)) (Lie N))‖ + ‖B‖ ≤ (1 + r₀) * (1 + ‖z‖) := by
      have := norm_emb_le (N := N) z
      have := norm_nonneg z
      nlinarith
    have h2 : 0 ≤ 1 + ‖(emb z : Field (Torus (K.fineSide Lc)) (Lie N))‖ + ‖B‖ := by positivity
    calc |torusYj K W G j (emb z) B| ≤ CC j * (1 + ‖(emb z : Field (Torus (K.fineSide Lc)) (Lie N))‖ +
          ‖B‖) ^ (j + 2) := hCCb j _ _
      _ ≤ CY * ((1 + r₀) * (1 + ‖z‖)) ^ (j + 2) :=
          mul_le_mul (hCY j hj) (pow_le_pow_left₀ h2 h1 _) (pow_nonneg h2 _) hCY0
      _ = CY * (1 + r₀) ^ (j + 2) * (1 + ‖z‖) ^ (j + 2) := by rw [mul_pow]; ring
      _ ≤ CY * (1 + r₀) ^ (n + 2) * (1 + ‖z‖) ^ (j + 2) := by gcongr

end YMFlow.M2.Proofs.LaplaceAsymp
