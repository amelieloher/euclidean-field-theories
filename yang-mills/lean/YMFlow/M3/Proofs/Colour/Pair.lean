module

public import YMFlow.Lib.SUChart.SUChart04

/-!
# l.colour, helper: the values of `⟨𝔠,(L₀⊗L₁⊗L₂)𝔠⟩` for powers of `ad_X`

`cPair M₀ M₁ M₂ = Σ_{αβγ} T(M₀,M₁,M₂)_{αβγ} c_{αβγ}` with `T_{αβγ} = Σ c_{α'β'γ'}(M₀)_{α'α}(M₁)_{β'β}(M₂)_{γ'γ}`.
`cPair` is linear in each slot and invariant under the exchange of two slots (two signs of `c`);
`cPair(M,1,1) = 2N² tr M` (Killing); `T(M₀P,M₁,M₂)_{αβγ} = Σ_ρ T(M₀,M₁,M₂)_{ρβγ}P_{ρα}`, so the invariance of `c`
gives `cPair(a²,1,1) + cPair(a,a,1) + cPair(a,1,a) = 0` (B:1019); hence `cPair(a²,1,1) = -4N⁴` and
`cPair(a,a,1) = 2N⁴` for `a = adMat X`, `‖X‖ = 1`.
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Colour

open YMFlow

variable {N : ℕ}

private theorem sum3_rot {ι : Type} [Fintype ι] (f : ι → ι → ι → ℝ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ a, ∑ b, f a b c := by
  calc ∑ a, ∑ b, ∑ c, f a b c = ∑ a, ∑ c, ∑ b, f a b c :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

private theorem sum4_rot {ι : Type} [Fintype ι] (f : ι → ι → ι → ι → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ d, ∑ a, ∑ b, ∑ c, f a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ a, ∑ d, ∑ b, ∑ c, f a b c d :=
        Finset.sum_congr rfl fun a _ => sum3_rot (f a)
    _ = _ := Finset.sum_comm

/-- The tensor `(M₀ᵀ ⊗ M₁ᵀ ⊗ M₂ᵀ)𝔠`. -/
def T3 (M0 M1 M2 : LieEnd N) (α β γ : LieIdx N) : ℝ :=
  ∑ α', ∑ β', ∑ γ', cComp α' β' γ' * M0 α' α * M1 β' β * M2 γ' γ

theorem cPair_eq_T3 (M0 M1 M2 : LieEnd N) :
    cPair M0 M1 M2 = ∑ α, ∑ β, ∑ γ, T3 M0 M1 M2 α β γ * cComp α β γ := by
  simp only [cPair, T3, Finset.sum_mul]

private theorem T3_mul0 (M0 P M1 M2 : LieEnd N) (α β γ : LieIdx N) :
    T3 (M0 * P) M1 M2 α β γ = ∑ ρ, T3 M0 M1 M2 ρ β γ * P ρ α := by
  simp only [T3, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [sum4_rot]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

private theorem T3_M11 (M : LieEnd N) (α β γ : LieIdx N) :
    T3 M 1 1 α β γ = ∑ α', cComp α' β γ * M α' α := by
  simp [T3, Matrix.one_apply]

private theorem T3_1M1 (M : LieEnd N) (α β γ : LieIdx N) :
    T3 1 M 1 α β γ = ∑ β', cComp α β' γ * M β' β := by
  simp [T3, Matrix.one_apply]

private theorem T3_11M (M : LieEnd N) (α β γ : LieIdx N) :
    T3 1 1 M α β γ = ∑ γ', cComp α β γ' * M γ' γ := by
  simp [T3, Matrix.one_apply]

private theorem invariance_T3 (X : Lie N) (ρ β γ : LieIdx N) :
    T3 (adMat X) 1 1 ρ β γ + T3 1 (adMat X) 1 ρ β γ + T3 1 1 (adMat X) ρ β γ = 0 := by
  rw [T3_M11, T3_1M1, T3_11M, ← Lib.SUChart.invariance_coord X ρ β γ, Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [mul_comm (cComp _ _ _)]

/-- The invariance of `𝔠` in the form `cPair(a²,1,1) + cPair(a,a,1) + cPair(a,1,a) = 0`. -/
theorem cPair_invariance (X : Lie N) :
    cPair (adMat X * adMat X) 1 1 + cPair (adMat X) (adMat X) 1 + cPair (adMat X) 1 (adMat X) = 0 := by
  have e : ∀ α β γ, T3 (adMat X * adMat X) 1 1 α β γ + T3 (adMat X) (adMat X) 1 α β γ +
      T3 (adMat X) 1 (adMat X) α β γ = 0 := by
    intro α β γ
    have h1 : T3 (adMat X) (adMat X) 1 α β γ = T3 (1 * adMat X) (adMat X) 1 α β γ := by rw [Matrix.one_mul]
    have h2 : T3 (adMat X) 1 (adMat X) α β γ = T3 (1 * adMat X) 1 (adMat X) α β γ := by rw [Matrix.one_mul]
    rw [h1, h2, T3_mul0, T3_mul0, T3_mul0, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun ρ _ => by rw [← add_mul, ← add_mul, invariance_T3, zero_mul]
  simp only [cPair_eq_T3, ← Finset.sum_add_distrib, ← add_mul, e, zero_mul, Finset.sum_const_zero]

/-- `cPair(M,1,1) = 2N² tr M`. -/
theorem cPair_M11 (hN : N ≠ 0) (M : LieEnd N) : cPair M 1 1 = 2 * (N : ℝ) ^ 2 * ∑ α, M α α := by
  simp only [cPair_eq_T3, T3_M11, Finset.sum_mul]
  have h : ∀ α, ∑ β, ∑ γ, ∑ α', cComp α' β γ * M α' α * cComp α β γ =
      ∑ α', M α' α * (2 * (N : ℝ) ^ 2 * if α' = α then 1 else 0) := by
    intro α
    rw [sum3_rot]
    refine Finset.sum_congr rfl fun α' _ => ?_
    rw [← Lib.SUChart.killing_coord hN, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun γ _ => by ring
  simp only [h, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem cPair_swap01 (M0 M1 M2 : LieEnd N) : cPair M1 M0 M2 = cPair M0 M1 M2 := by
  unfold cPair
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun g' _ => ?_
  rw [Lib.SUChart.cComp_swap01 b' a' g', Lib.SUChart.cComp_swap01 b a g]
  ring

theorem cPair_swap12 (M0 M1 M2 : LieEnd N) : cPair M0 M2 M1 = cPair M0 M1 M2 := by
  unfold cPair
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun a' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun g' _ => ?_
  rw [Lib.SUChart.cComp_swap12 a' g' b', Lib.SUChart.cComp_swap12 a g b]
  ring

private theorem cPair_zero0 (M1 M2 : LieEnd N) : cPair 0 M1 M2 = 0 := by
  simp [cPair]

private theorem cPair_add0 (M M' M1 M2 : LieEnd N) : cPair (M + M') M1 M2 = cPair M M1 M2 + cPair M' M1 M2 := by
  simp only [cPair, Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

private theorem cPair_smul0 (r : ℝ) (M M1 M2 : LieEnd N) : cPair (r • M) M1 M2 = r * cPair M M1 M2 := by
  simp only [cPair, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem cPair_sum0 {ι : Type} (s : Finset ι) (x : ι → ℝ) (B : ι → LieEnd N) (M1 M2 : LieEnd N) :
    cPair (∑ i ∈ s, x i • B i) M1 M2 = ∑ i ∈ s, x i * cPair (B i) M1 M2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cPair_zero0]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, cPair_add0, cPair_smul0, ih]

/-- `cPair(a²,1,1) = -4N⁴`. -/
theorem cPair_sq (hN : N ≠ 0) (X : Lie N) (hX : inner ℝ X X = 1) :
    cPair (adMat X * adMat X) 1 1 = -(4 * (N : ℝ) ^ 4) := by
  rw [cPair_M11 hN]
  simp only [Matrix.mul_apply]
  rw [Lib.SUChart.trace_adMat_sq hN X hX]
  ring

/-- `cPair(a,a,1) = 2N⁴`. -/
theorem cPair_aa (hN : N ≠ 0) (X : Lie N) (hX : inner ℝ X X = 1) :
    cPair (adMat X) (adMat X) 1 = 2 * (N : ℝ) ^ 4 := by
  have h := cPair_invariance X
  rw [cPair_sq hN X hX, ← cPair_swap12 (adMat X) 1 (adMat X)] at h
  linarith

end YMFlow.M3.Proofs.Colour
