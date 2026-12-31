module

public import SigmaModel.Proofs.Bg.Gauss.Charts.MatrixLogDet
public import SigmaModel.Proofs.Bg.Gauss.Jets.Basic
public import SigmaModel.Proofs.Bg.Gauss.Jets.Exponential
public import SigmaModel.Proofs.Bg.Gauss.Jets.Products

/-!
# Relative Gaussian density jets for DensityTransferBound (L1509–L1514)

The standardized displacement and the chart Jacobian are inputs to the log-density calculation.
-/

public section

namespace SigmaModel.DensityTransferBound

open Bg Matrix

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem jetNorm_const (r : ℕ) (x : E) (a : ℝ) :
    jetNorm r (fun _ : E => a) x = |a| := by
  unfold jetNorm jetNormOver
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    rw [iteratedFDeriv_const_of_ne hj]
    simp
  · simp


private theorem value_le_jetNorm (r : ℕ) (f : E → ℝ) (x : E) :
    |f x| ≤ jetNorm r f x := by
  simpa [jetNorm, jetNormOver] using
    (Finset.single_le_sum (s := Finset.range (r + 1))
      (f := fun j => ((j.factorial : ℝ)⁻¹) * ‖iteratedFDeriv ℝ j f x‖)
      (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.zero_lt_succ r)))

private theorem centered_jetNorm {r : ℕ} {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ r f x) : jetNorm r (fun v => f v - f x) x ≤ 2 * jetNorm r f x := by
  have h := JetNormAdd.proof r f (fun _ => -f x) x hf contDiffAt_const
  have heq : (fun v => f v - f x) = (fun v => f v + -f x) := by simp [sub_eq_add_neg]
  rw [heq]
  calc
    _ ≤ jetNorm r f x + jetNorm r (fun _ => -f x) x := h
    _ ≤ 2 * jetNorm r f x := by
      rw [jetNorm_const, abs_neg]
      linarith [value_le_jetNorm r f x]


private theorem finite_sum_jetNorm {ι : Type*} [DecidableEq ι] {r : ℕ} {x : E}
    (s : Finset ι) (f : ι → E → ℝ) (hf : ∀ i ∈ s, ContDiffAt ℝ r (f i) x) :
    ContDiffAt ℝ r (fun v => ∑ i ∈ s, f i v) x ∧
      jetNorm r (fun v => ∑ i ∈ s, f i v) x ≤ ∑ i ∈ s, jetNorm r (f i) x := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, jetNorm_const, abs_zero, le_refl, and_true]
    exact contDiffAt_const
  | @insert i s hi ih =>
    have hi' := hf i (Finset.mem_insert_self i s)
    obtain ⟨hs, hb⟩ := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    simp only [Finset.sum_insert hi]
    exact ⟨hi'.add hs, (JetNormAdd.proof r _ _ x hi' hs).trans (add_le_add_right hb _)⟩

private theorem displacement_jet {ι : Type*} [Fintype ι] {r : ℕ} {x : E}
    {f : ι → E → ℝ} (i : ι) (hf : ContDiffAt ℝ r (f i) x)
    {A : ℝ} (hA : 0 ≤ A) (h : jetNorm r (fun v => f i v - f i x) x ≤ A) :
    jetNorm r (f i) x ≤ (1 + A) * (1 + ∑ j, f j x ^ 2) := by
  have heq : f i = fun v => (f i v - f i x) + f i x := by ext; simp
  have hb := JetNormAdd.proof r (fun v => f i v - f i x) (fun _ => f i x) x
    (hf.sub contDiffAt_const) contDiffAt_const
  rw [← heq, jetNorm_const] at hb
  have hi : f i x ^ 2 ≤ ∑ j, f j x ^ 2 := Finset.single_le_sum
    (f := fun j => f j x ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have hv : |f i x| ≤ 1 + f i x ^ 2 := by nlinarith [sq_abs (f i x), sq_nonneg (|f i x| - 1)]
  have hs : 0 ≤ ∑ j, f j x ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg (f j x)
  exact hb.trans (by nlinarith only [h, hi, hv, mul_nonneg hA hs])


/-- A Gaussian log density with a chart Jacobian has polynomial relative jets. -/
theorem relativeGaussianJet (r : ℕ) :
    ∃ C : ℝ, ∃ p : ℕ, 0 < C ∧
    ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {ι : Type} [Fintype ι] [DecidableEq ι]
      (G : F → Matrix ι ι ℝ) (y : ι → F → ℝ) (a : F → ℝ) (x : F) (γ A : ℝ),
      0 < γ → 0 ≤ A →
      (G x - γ • (1 : Matrix ι ι ℝ)).PosSemidef →
      (∀ i j, ContDiffAt ℝ r (fun v => G v i j) x ∧ jetNorm r (fun v => G v i j) x ≤ A) →
      (∀ i, ContDiffAt ℝ r (y i) x ∧ jetNorm r (fun v => y i v - y i x) x ≤ A) →
      (ContDiffAt ℝ r a x ∧ jetNorm r a x ≤ A) →
      let f : F → ℝ := fun v => -(1 / 2 : ℝ) *
        (Real.log (G v).det + ∑ i, ∑ j, y i v * (G v)⁻¹ i j * y j v) + a v
      ContDiffAt ℝ r f x ∧ jetNorm r (Real.exp ∘ f) x ≤
        C * Real.exp (f x) * (1 + Fintype.card ι + A + γ⁻¹) ^ p *
          (1 + ∑ i, y i x ^ 2) ^ (2 * r) := by
  obtain ⟨C₁, p₁, hC₁, hMatrix⟩ := JetNormMatrixLogDet.proof r
  obtain ⟨C₂, hC₂, hExp⟩ := JetNormExp.proof r
  refine ⟨C₂ * (5 + 4 * C₁) ^ r, (p₁ + 4) * r, by positivity, ?_⟩
  intro F _ _ ι _ _ G y a x γ A hγ hA hG hentries hy ha f
  let S : ℝ := 1 + Fintype.card ι + A + γ⁻¹
  let T : ℝ := 1 + ∑ i, y i x ^ 2
  have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hS : 1 ≤ S := by dsimp [S]; linarith [inv_nonneg.mpr hγ.le]
  have hT : 1 ≤ T := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hcard : (Fintype.card ι : ℝ) ≤ S := by dsimp [S]; linarith [inv_nonneg.mpr hγ.le]
  have hAS : 1 + A ≤ S := by dsimp [S]; linarith [inv_nonneg.mpr hγ.le]
  have hB : 0 ≤ C₁ * S ^ p₁ := by positivity
  obtain ⟨hInv, hLog⟩ := hMatrix G x γ A hγ hA hG hentries
  have hyB (i : ι) : jetNorm r (y i) x ≤ S * T :=
    (displacement_jet i (hy i).1 hA (hy i).2).trans
      (mul_le_mul_of_nonneg_right hAS (by linarith))
  let Q (i j : ι) (v : F) := y i v * (G v)⁻¹ i j * y j v
  have hQ (i j : ι) : ContDiffAt ℝ r (Q i j) x :=
    ((hy i).1.mul (hInv i j).1).mul (hy j).1
  have hQb (i j : ι) : jetNorm r (Q i j) x ≤ C₁ * S ^ (p₁ + 2) * T ^ 2 := by
    have h₁ := JetNormMul.proof r (y i) (fun v => (G v)⁻¹ i j) x (hy i).1 (hInv i j).1
    have h₂ := JetNormMul.proof r (fun v => y i v * (G v)⁻¹ i j) (y j) x
      ((hy i).1.mul (hInv i j).1) (hy j).1
    have h₃ := h₁.trans (mul_le_mul (hyB i) (hInv i j).2
      (JetNormNonneg.proof r _ _) (by positivity : 0 ≤ S * T))
    calc
      jetNorm r (Q i j) x ≤ _ := h₂
      _ ≤ ((S * T) * (C₁ * S ^ p₁)) * (S * T) :=
        mul_le_mul h₃ (hyB j) (JetNormNonneg.proof r _ _) (by positivity)
      _ = _ := by rw [pow_add]; ring
  let q : F → ℝ := fun v => ∑ i, ∑ j, Q i j v
  have hi (i : ι) := finite_sum_jetNorm Finset.univ (Q i) (fun j _ => hQ i j)
  obtain ⟨hq, hqb⟩ := finite_sum_jetNorm Finset.univ (fun i v => ∑ j, Q i j v)
    (fun i _ => (hi i).1)
  have hqB : jetNorm r q x ≤ C₁ * S ^ (p₁ + 4) * T ^ 2 := by
    calc
      _ ≤ ∑ i : ι, ∑ j : ι, jetNorm r (Q i j) x :=
        hqb.trans (Finset.sum_le_sum fun i _ => (hi i).2)
      _ ≤ ∑ _ : ι, ∑ _ : ι, C₁ * S ^ (p₁ + 2) * T ^ 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hQb i j
      _ = (Fintype.card ι : ℝ) ^ 2 * (C₁ * S ^ (p₁ + 2) * T ^ 2) := by simp; ring
      _ ≤ S ^ 2 * (C₁ * S ^ (p₁ + 2) * T ^ 2) := by gcongr
      _ = _ := by rw [show p₁ + 4 = p₁ + 2 + 2 by omega, pow_add]; ring
  let l : F → ℝ := fun v => Real.log (G v).det + q v
  have hl : ContDiffAt ℝ r l x := hLog.1.add hq
  have hhalf : |-(1 / 2 : ℝ)| = 1 / 2 := by norm_num
  have hs : ContDiffAt ℝ r (fun v => -(1 / 2 : ℝ) * l v) x := contDiffAt_const.mul hl
  have hf : ContDiffAt ℝ r f x := hs.add ha.1
  refine ⟨hf, (hExp f x hf).trans ?_⟩
  let U := S ^ (p₁ + 4) * T ^ 2
  have hU₁ : 1 ≤ U := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hS) (one_le_pow₀ hT)
  have hUS : S ≤ U := calc
    _ ≤ S ^ (p₁ + 4) := le_self_pow₀ hS (by omega)
    _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hT)
  have hUP : S ^ p₁ ≤ U := calc
    _ ≤ S ^ (p₁ + 4) := pow_le_pow_right₀ hS (by omega)
    _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hT)
  have hlB : jetNorm r l x ≤ 2 * C₁ * U := by
    have h := JetNormAdd.proof r (fun v => Real.log (G v).det) q x hLog.1 hq
    have hq' : jetNorm r q x ≤ C₁ * U := by simpa only [U, mul_assoc] using hqB
    have hLog' := hLog.2.trans (mul_le_mul_of_nonneg_left hUP hC₁.le)
    exact h.trans (by linarith)
  have hm : jetNorm r (fun v => -(1 / 2 : ℝ) * l v) x ≤ (1 / 2) * (2 * C₁ * U) := by
    refine (JetNormMul.proof r (fun _ => -(1 / 2 : ℝ)) l x contDiffAt_const hl).trans ?_
    rw [jetNorm_const, hhalf]
    gcongr
  have hfB : jetNorm r f x ≤ (1 + C₁) * U := by
    refine (JetNormAdd.proof r _ _ x hs ha.1).trans ?_
    have hA' : A ≤ U := by linarith
    linarith [ha.2]
  have hcenter := centered_jetNorm hf
  have hcenter₀ := JetNormNonneg.proof r (fun v => f v - f x) x
  have hbase : 1 + jetNorm r (fun v => f v - f x) x ≤ (5 + 4 * C₁) * U := by
    nlinarith only [hcenter, hfB, hU₁, mul_nonneg hC₁.le (by linarith : 0 ≤ U)]
  calc
    _ ≤ C₂ * Real.exp (f x) * ((5 + 4 * C₁) * U) ^ r :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hbase _) (by positivity)
    _ = _ := by
      dsimp only [U]
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
      ring

end SigmaModel.DensityTransferBound
