module

public import YMFlow.M3.Statements.Slope
public import YMFlow.M3.Proofs.Colour.Pair
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import YMFlow.Lib.Taylor.Taylor06
public import YMFlow.Lib.Taylor.Taylor19

/-!
# l.colour (Lemma B.16): `[t²]⟨𝔠,(L₀⊗L₁⊗L₂)𝔠⟩`

With `a = adMat X` and `L_b = Σ_n [L_b]_n tⁿaⁿ`, `⟨𝔠,(L₀⊗L₁⊗L₂)𝔠⟩ = Σ_{n,m,k} [L₀]_n[L₁]_m[L₂]_k cPair(aⁿ,aᵐ,aᵏ) t^{n+m+k}`
(`cPair` is linear in each slot), so `[t²]` keeps the six terms with `n + m + k = 2`. `cPair(a²,1,1) = -4N⁴` and
`cPair(a,a,1) = 2N⁴` (Pair.lean), and `cPair` is invariant under the exchange of two slots. The lemmas on
`taylorCoeff` are copied from TwoVertices/Taylor.lean.
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Colour

open YMFlow

variable {N : ℕ}

/-! ## Taylor coefficients (copied from TwoVertices/Taylor.lean) -/

/-! ## The expansion in powers of `t` -/

private theorem cPair_sum1 {ι : Type} (s : Finset ι) (y : ι → ℝ) (B : ι → LieEnd N) (M0 M2 : LieEnd N) :
    cPair M0 (∑ j ∈ s, y j • B j) M2 = ∑ j ∈ s, y j * cPair M0 (B j) M2 := by
  rw [← cPair_swap01, cPair_sum0]
  exact Finset.sum_congr rfl fun j _ => by rw [cPair_swap01]

private theorem cPair_sum2 {ι : Type} (s : Finset ι) (z : ι → ℝ) (B : ι → LieEnd N) (M0 M1 : LieEnd N) :
    cPair M0 M1 (∑ k ∈ s, z k • B k) = ∑ k ∈ s, z k * cPair M0 M1 (B k) := by
  rw [← cPair_swap12, cPair_sum1]
  exact Finset.sum_congr rfl fun k _ => by rw [cPair_swap12]

private theorem line_eq (X : Lie N) (s : Finset ℕ) (x : ℕ → ℝ) (t : ℝ) :
    ∑ n ∈ s, x n • zfrak X t ^ n = ∑ n ∈ s, (x n * t ^ n) • adMat X ^ n := by
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [zfrak, smul_pow, smul_smul]

private theorem sum_trunc (d : ℕ) (F : ℕ → ℝ) (hF : ∀ n, 3 ≤ n → F n = 0) :
    ∑ n ∈ Finset.range (d + 3), F n = F 0 + F 1 + F 2 := by
  rw [← Finset.sum_subset (Finset.range_subset_range.mpr (by omega : 3 ≤ d + 3))]
  · simp [Finset.sum_range_succ]
  · intro n _ hn
    exact hF n (by simpa using hn)

private theorem sum3_trunc (d : ℕ) (G : ℕ → ℕ → ℕ → ℝ) (hG : ∀ n m k, 3 ≤ n ∨ 3 ≤ m ∨ 3 ≤ k → G n m k = 0) :
    ∑ n ∈ Finset.range (d + 3), ∑ m ∈ Finset.range (d + 3), ∑ k ∈ Finset.range (d + 3), G n m k =
      ∑ n ∈ Finset.range 3, ∑ m ∈ Finset.range 3, ∑ k ∈ Finset.range 3, G n m k := by
  have h1 : ∀ n m, ∑ k ∈ Finset.range (d + 3), G n m k = ∑ k ∈ Finset.range 3, G n m k := fun n m => by
    rw [sum_trunc d _ fun k hk => hG n m k (by omega)]
    simp [Finset.sum_range_succ]
  have h2 : ∀ n, ∑ m ∈ Finset.range (d + 3), ∑ k ∈ Finset.range 3, G n m k =
      ∑ m ∈ Finset.range 3, ∑ k ∈ Finset.range 3, G n m k := fun n => by
    rw [sum_trunc d _ fun m hm => Finset.sum_eq_zero fun k _ => hG n m k (by omega)]
    simp [Finset.sum_range_succ]
  simp only [h1, h2]
  rw [sum_trunc d _ fun n hn => Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun k _ => hG n m k (by omega)]
  simp [Finset.sum_range_succ]

/-- **l.colour.** -/
theorem proof : ∀ (N : ℕ), _root_.YMFlow.M3.Colour.Stmt N := by
  intro N hN2 X hX d l
  have hN : N ≠ 0 := by omega
  have hXX : inner ℝ X X = 1 := by rw [real_inner_self_eq_norm_sq, hX, one_pow]
  set a := adMat X with ha
  set R := Finset.range (d + 3)
  let C : ℕ → ℕ → ℕ → ℝ := fun n m k => l 0 n * l 1 m * l 2 k * cPair (a ^ n) (a ^ m) (a ^ k)
  have hf : (fun t => cPair (∑ n ∈ R, l 0 n • zfrak X t ^ n) (∑ n ∈ R, l 1 n • zfrak X t ^ n)
      (∑ n ∈ R, l 2 n • zfrak X t ^ n)) = fun t => ∑ n ∈ R, ∑ m ∈ R, ∑ k ∈ R, C n m k * t ^ (n + m + k) := by
    funext t
    rw [line_eq, line_eq, line_eq, cPair_sum0]
    simp only [cPair_sum1]
    simp only [cPair_sum2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => ?_
    simp only [C, pow_add]
    ring
  have hc : ∀ (n m k : ℕ), ContDiff ℝ 2 (fun t : ℝ => C n m k * t ^ (n + m + k)) := fun n m k =>
    contDiff_const.mul (contDiff_id.pow _)
  rw [hf, Lib.Taylor.taylorCoeff_sum R (fun n => ContDiff.sum fun m _ => ContDiff.sum fun k _ => hc n m k) le_rfl]
  simp only [Lib.Taylor.taylorCoeff_sum R (fun m => ContDiff.sum fun k _ => hc _ m k) le_rfl,
    Lib.Taylor.taylorCoeff_sum R (fun k => hc _ _ k) le_rfl, Lib.Taylor.taylorCoeff_const_mul, Lib.Taylor.taylorCoeff_pow]
  refine (sum3_trunc d _ fun n m k h => ?_).trans ?_
  · rw [if_neg (by omega), mul_zero]
  have v1 : cPair (a * a) 1 1 = -(4 * (N : ℝ) ^ 4) := cPair_sq hN X hXX
  have v2 : cPair 1 (a * a) 1 = -(4 * (N : ℝ) ^ 4) := by rw [cPair_swap01]; exact v1
  have v3 : cPair 1 1 (a * a) = -(4 * (N : ℝ) ^ 4) := by rw [cPair_swap12]; exact v2
  have v4 : cPair a a 1 = 2 * (N : ℝ) ^ 4 := cPair_aa hN X hXX
  have v5 : cPair a 1 a = 2 * (N : ℝ) ^ 4 := by rw [cPair_swap12]; exact v4
  have v6 : cPair 1 a a = 2 * (N : ℝ) ^ 4 := by rw [cPair_swap01]; exact v5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, C, pow_zero, pow_one, pow_two]
  norm_num [v1, v2, v3, v4, v5, v6]
  ring

end YMFlow.M3.Proofs.Colour
