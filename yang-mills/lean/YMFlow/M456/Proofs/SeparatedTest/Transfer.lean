module

public import YMFlow.M456.Statements.Local
public import YMFlow.M456.Proofs.SeparatedTest.Test
public import YMFlow.M456.Proofs.SeparatedTest.Gauss
public import YMFlow.M456.Proofs.SeparatedTest.Fourier
public import YMFlow.Lib.Torus.Torus01

/-!
# l.separatedtest, helper: the transfer (13:405-431)

The moments of order two and four of the coordinates `f_{(y,b)} = Z_{(y,pl)} · u_b` (`fZ`) under `μ_m` are within
`ε₀ = Cα^{-θ₀}` of those of the Gaussian coordinates `X_{(y,pl),b}` (l.movingmoments (i), the clause `MMAt`), which
have the covariance `δ_{bb'} γ((y,pl),(y',pl))` and satisfy Wick's formula. With `cov_main`, the Fourier bound
`curl_qform_le` (13:406) and the cone (13:392) this gives the variance and the covariance bounds of `F̃`.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace YMFlow.M456.Proofs.SeparatedTest

open YMFlow

variable {N : ℕ} {L : ℕ+} {Ω₀ : Type} [MeasurableSpace Ω₀]

/-- The Gaussian coordinates indexed like `fZ`. -/
def gZ (A : Ω₀ → Field ℤ (Lie N)) (i : Pt ℤ × LieIdx N) (ω : Ω₀) : ℝ := gX A ((i.1, plane12), i.2) ω

/-- Their covariance. -/
def gG (Γ : Kern) (i j : Pt ℤ × LieIdx N) : ℝ := gcov Γ ((i.1, plane12), i.2) ((j.1, plane12), j.2)

/-- The indices of the box `[-R̄, R̄]⁴`. -/
def SB (Rb : ℕ) : Set (Pt ℤ × LieIdx N) := {i | i.1 ∈ Lib.Torus.cubeN Rb}

/-- Part (i) of l.movingmoments at one level, root `z` and Gaussian field `A`. -/
def MMAt (μ : Measure (Field (Torus L) (SU N))) (α C : ℝ) (z : Pt (Torus L)) (P : Measure Ω₀)
    (A : Ω₀ → Field ℤ (Lie N)) : Prop :=
  ∀ (l : ℕ), (l = 2 ∨ l = 4) → ∀ (r : ℕ) (qs : Fin l → Plaq ℤ) (as : Fin l → LieIdx N),
    1 ≤ r → 4 * r < (L : ℕ) → (∀ i, PlaqWithin (InCube 0 r) (qs i)) →
    (∀ i, PlaqWithin (fun x : Pt ℤ => ∀ k, ((|x k| : ℤ) : ℝ) ≤ α ^ theta0) (qs i)) →
    Integrable (fun U => ∏ i, inner ℝ (rootedPlaq α z r U (plaqAt z (qs i))) (lieBasis N (as i))) μ ∧
    Integrable (fun ω => ∏ i, M456.lieInner (testField (qs i) (lieBasis N (as i))) (A ω)) P ∧
    |∫ U, ∏ i, inner ℝ (rootedPlaq α z r U (plaqAt z (qs i))) (lieBasis N (as i)) ∂μ -
        ∫ ω, ∏ i, M456.lieInner (testField (qs i) (lieBasis N (as i))) (A ω) ∂P| ≤
      C * α ^ (-theta0)

theorem within_SB {Rb r : ℕ} (hr : Rb + 1 ≤ r) {α : ℝ} (hα : (r : ℝ) ≤ α ^ theta0) {y : Pt ℤ}
    (hy : y ∈ Lib.Torus.cubeN Rb) :
    PlaqWithin (InCube 0 r) (y, plane12) ∧
      PlaqWithin (fun x : Pt ℤ => ∀ k, ((|x k| : ℤ) : ℝ) ≤ α ^ theta0) (y, plane12) := by
  have h1 : PlaqWithin (InCube 0 r) (y, plane12) :=
    plaqWithin_mono (fun x hx k => (hx k).trans (by exact_mod_cast hr)) (plaqWithin_Y le_rfl hy).2
  refine ⟨h1, plaqWithin_mono (fun x hx k => ?_) h1⟩
  have h := hx k
  simp only [Pi.zero_apply, sub_zero] at h
  have : ((|x k| : ℤ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast h
  linarith

variable {μ : Measure (Field (Torus L) (SU N))} {α C : ℝ} {z : Pt (Torus L)} {P : Measure Ω₀}
  {A : Ω₀ → Field ℤ (Lie N)}

theorem close2 (h : MMAt μ α C z P A) {r Rb : ℕ} (hr : 1 ≤ r) (h4 : 4 * r < (L : ℕ)) (hRb : Rb + 1 ≤ r)
    (hα : (r : ℝ) ≤ α ^ theta0) : Close2 μ P (fZ α z r) (gZ A) (SB Rb) (C * α ^ (-theta0)) := by
  intro i hi j hj
  have hw : ∀ k : Fin 2, (![i, j] k).1 ∈ Lib.Torus.cubeN Rb := by
    intro k; fin_cases k
    exacts [hi, hj]
  have := h 2 (Or.inl rfl) r (fun k => ((![i, j] k).1, plane12)) (fun k => (![i, j] k).2) hr h4
    (fun k => (within_SB hRb hα (hw k)).1) (fun k => (within_SB hRb hα (hw k)).2)
  simpa only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, fZ, gZ, gX] using this

theorem close4 (h : MMAt μ α C z P A) {r Rb : ℕ} (hr : 1 ≤ r) (h4 : 4 * r < (L : ℕ)) (hRb : Rb + 1 ≤ r)
    (hα : (r : ℝ) ≤ α ^ theta0) : Close4 μ P (fZ α z r) (gZ A) (SB Rb) (C * α ^ (-theta0)) := by
  intro i hi j hj k hk l hl
  have hw : ∀ t : Fin 4, (![i, j, k, l] t).1 ∈ Lib.Torus.cubeN Rb := by
    intro t; fin_cases t
    exacts [hi, hj, hk, hl]
  have := h 4 (Or.inr rfl) r (fun t => ((![i, j, k, l] t).1, plane12)) (fun t => (![i, j, k, l] t).2) hr h4
    (fun t => (within_SB hRb hα (hw t)).1) (fun t => (within_SB hRb hα (hw t)).2)
  simpa only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Matrix.cons_val_succ, fZ, gZ, gX] using this

theorem iz_mem (Rb : ℕ) (b : LieIdx N) : iz Rb b ∈ SB Rb := by
  show -eR Rb ∈ Lib.Torus.cubeN Rb
  rw [mem_Ycube]
  intro i
  simp only [eR, Pi.neg_apply]
  split_ifs <;> simp

/-- The hypotheses of the transfer at the root `z`, radius `r`, box `Y = [-a,a]⁴`. -/
theorem hyp [IsProbabilityMeasure P] {Γ : Kern} (h : MMAt μ α C z P A)
    (hA : IsCentredGaussianField P A (scalarCov Γ))
    (hW : ∀ x y z w : Link ℤ × LieIdx N,
      Integrable (fun υ => coordOf (A υ) x * coordOf (A υ) y * coordOf (A υ) z * coordOf (A υ) w) P ∧
      ∫ υ, coordOf (A υ) x * coordOf (A υ) y * coordOf (A υ) z * coordOf (A υ) w ∂P =
        scalarCov Γ x y * scalarCov Γ z w + scalarCov Γ x z * scalarCov Γ y w +
          scalarCov Γ x w * scalarCov Γ y z)
    {r Rb a : ℕ} (hr : 1 ≤ r) (h4 : 4 * r < (L : ℕ)) (hRb : Rb + 1 ≤ r) (hα : (r : ℝ) ≤ α ^ theta0)
    (har : a ≤ Rb) :
    Hyp μ P (fZ α z r) (gZ A) (SB Rb) (C * α ^ (-theta0)) (gG Γ) (sY a) (Lib.Torus.cubeN a).card (iz Rb) where
  c2 := close2 h hr h4 hRb hα
  c4 := close4 h hr h4 hRb hα
  g2 i j := gX_second hA _ _
  g4 i j k l := gX_wick hW _ _ _ _
  hs b i hi := by
    have hy := (Finset.mem_product.1 hi).1
    show i.1 ∈ Lib.Torus.cubeN Rb
    rw [mem_Ycube] at hy ⊢
    exact fun k => (hy k).trans (by exact_mod_cast har)
  hn b := by rw [sY, Finset.card_product, Finset.card_singleton, mul_one]
  h0 b := iz_mem Rb b

theorem bil_YY [DecidableEq (LieIdx N)] (Γ : Kern) (a : ℕ) (b b' : LieIdx N) :
    bil (gG Γ) (sY a b) 1 (sY a b') 1 =
      if b = b' then ∑ y ∈ Lib.Torus.cubeN a, ∑ y' ∈ Lib.Torus.cubeN a, curlCov Γ (y, plane12) (y', plane12) else 0 := by
  unfold bil sY gG gcov
  simp only [Finset.sum_product, Finset.sum_singleton, Pi.one_apply, one_mul]
  by_cases hb : b = b'
  · subst hb
    simp
  · simp [hb]

theorem bil_0Y [DecidableEq (LieIdx N)] (Γ : Kern) (Rb a : ℕ) (b b' : LieIdx N) :
    bil (gG Γ) {iz Rb b} 1 (sY a b') 1 =
      if b = b' then ∑ y ∈ Lib.Torus.cubeN a, curlCov Γ (q0 Rb) (y, plane12) else 0 := by
  unfold bil sY gG gcov iz q0
  simp only [Finset.sum_product, Finset.sum_singleton, Pi.one_apply, one_mul]
  by_cases hb : b = b'
  · subst hb
    simp
  · simp [hb]

theorem bil_00 (Γ : Kern) (Rb : ℕ) (b : LieIdx N) :
    bil (gG Γ) {iz Rb b} 1 {iz Rb b} 1 = curlCov Γ (q0 Rb) (q0 Rb) := by
  unfold bil gG gcov iz q0
  simp

/-- The variance of `F̃` and the covariance of `½|Z_{q₀}|²` with `F̃` under `μ_m` (13:405-431). -/
theorem transfer_bounds [DecidableEq (LieIdx N)] [IsProbabilityMeasure μ] {T : (Dir → ℝ) → Matrix Dir Dir ℂ}
    {CK ε c0 : ℝ} {Rb a r n : ℕ}
    (h : Hyp μ P (fZ α z r) (gZ A) (SB Rb) ε (gG (covKernel T)) (sY a) n (iz Rb))
    (hn : (Lib.Torus.cubeN a).card = n) (hT : Lib.SUChart.GoodSym CK T) (hCK : 0 ≤ CK) (hε : 0 ≤ ε) (hc0 : 0 ≤ c0)
    (hcone : ∀ y ∈ Lib.Torus.cubeN a, c0 ≤ curlCov (covKernel T) (q0 Rb) (y, plane12)) :
    ∫ x, (tF (fZ α z r) (sY a) n x - ∫ y, tF (fZ α z r) (sY a) n y ∂μ) ^ 2 ∂μ ≤
      (Fintype.card (LieIdx N) : ℝ) * (Fintype.card (LieIdx N) + 2) * CK ^ 2 / 4 +
        (Fintype.card (LieIdx N) : ℝ) ^ 2 * ((n : ℝ) ^ 2 * ε) / 4 ∧
    (Fintype.card (LieIdx N) : ℝ) * n * c0 ^ 2 / 2 -
        (Fintype.card (LieIdx N) : ℝ) ^ 2 * (1 + 2 * CK) * ((n : ℝ) ^ 2 * ε) -
        (Fintype.card (LieIdx N) : ℝ) ^ 2 * ((n : ℝ) ^ 2 * ε) ^ 2 ≤
      ∫ x, (tP (fZ α z r) (iz Rb) x - ∫ y, tP (fZ α z r) (iz Rb) y ∂μ) *
        (tF (fZ α z r) (sY a) n x - ∫ y, tF (fZ α z r) (sY a) n y ∂μ) ∂μ := by
  have h1 := curl_qform_le hT hCK (Lib.Torus.cubeN a) 1
  have h0 := curl_qform_nonneg hT (Lib.Torus.cubeN a) 1
  have h00 := curl_qform_le hT hCK {-eR Rb} 1
  simp only [Pi.one_apply, one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hn,
    Finset.sum_singleton, Finset.card_singleton, Nat.cast_one] at h1 h0 h00
  have hn1 : 1 ≤ n := by
    rw [← hn]
    exact Finset.card_pos.2 ⟨0, mem_Ycube.2 fun i => by simp⟩
  obtain ⟨-, -, -, hvar, hcov⟩ := cov_main h (bil_YY _ a) (bil_0Y _ Rb a) (bil_00 _ Rb) h0
    (by linarith) h00 hCK hε hn1
  refine ⟨hvar, le_trans ?_ hcov⟩
  have hB : (n : ℝ) * c0 ≤ ∑ y ∈ Lib.Torus.cubeN a, curlCov (covKernel T) (q0 Rb) (y, plane12) := by
    have := Finset.card_nsmul_le_sum (Lib.Torus.cubeN a) _ c0 hcone
    rwa [nsmul_eq_mul, hn] at this
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hsq : ((n : ℝ) * c0) ^ 2 ≤ (∑ y ∈ Lib.Torus.cubeN a, curlCov (covKernel T) (q0 Rb) (y, plane12)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hB 2
  have hd : (0 : ℝ) ≤ Fintype.card (LieIdx N) := by positivity
  have : (Fintype.card (LieIdx N) : ℝ) * n * c0 ^ 2 / 2 ≤
      (Fintype.card (LieIdx N) : ℝ) * (∑ y ∈ Lib.Torus.cubeN a, curlCov (covKernel T) (q0 Rb) (y, plane12)) ^ 2 /
        (2 * n) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hsq hd]
  linarith

end YMFlow.M456.Proofs.SeparatedTest
