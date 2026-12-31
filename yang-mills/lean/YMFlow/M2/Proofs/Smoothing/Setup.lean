module

public import YMFlow.M2.Proofs.Smoothing.Assemble
public import YMFlow.M2.Statements.Linear
public import YMFlow.M1.Statements.Gauss
public import YMFlow.M1.Statements.Covariance
public import Mathlib.Analysis.Complex.ExponentialBounds
import YMFlow.Lib.Gaussian.Gaussian05
import YMFlow.Lib.Misc.Misc13

/-!
# l.smoothing: the Gaussian field `Z_m`, its covariance bounds, and the arithmetic of the constants

From l.km (`InClass` of `K_m`), Statement 4.9(i) (`c ≤ Γ_m` on `ℓ²_𝒯`, `|Γ_m(e,e')| ≤ C e^{-c|e-e'|}`,
`Γ_m = 0` on the tree) and Statement 4.15 (a realization of `Z_m`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.Smoothing

open YMFlow YMFlow.M2

variable {N : ℕ}

/-- The facts about `Z_m` used in the proof, for the constants `cΓ`, `CF`. -/
@[expose] def Setup {ε : ℝ} (K : Construction N ε) (cΓ CF : ℝ) : Prop :=
  ∀ m : ℕ, ∃ (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (P : Measure Ω₀) (Z : Ω₀ → Field ℤ (Lie N)),
    IsProbabilityMeasure P ∧ IsCentredGaussianField P Z (scalarCov (Gseq K.params m)) ∧
    (∀ᵐ ω ∂P, ∀ f, inTree K.b f → Z ω f = 0) ∧
    (∀ g : Field ℤ ℝ, FreeL2 K.b g → cΓ * l2sq g ≤ (Gseq K.params m).pair g g) ∧
    (∀ (f : Link ℤ) (a : LieIdx N), scalarCov (Gseq K.params m) (f, a) (f, a) ≤ CF)

theorem setup {ε : ℝ} {K : Construction N ε} (hK : _root_.YMFlow.M2.KmAll.Stmt N ε K)
    (hF : _root_.YMFlow.Fluctuation.Stmt N ε K) (hC : _root_.YMFlow.Covariance.Stmt N ε K) : ∃ cΓ CF : ℝ, 0 < cΓ ∧ Setup K cΓ CF := by
  obtain ⟨-, -, c0, ν0, C0, hc0, hc1, hν0, -, hbody, -⟩ := hK
  obtain ⟨cF, CF, hcF, hFb⟩ := hF c0 ν0 hc0 hc1 hν0
  obtain ⟨_, _, hR⟩ := hC
  refine ⟨cF, CF, hcF, fun m => ?_⟩
  have hI := (hFb (Kseq K.params m) (hbody m 0).1.2.1).1
  obtain ⟨Ω₀, mΩ, P, Z, hP, hfam⟩ := (hR m 1).1
  have hZ : IsCentredGaussianField P (Z 0) (scalarCov (Gseq K.params m)) := hfam.2 0
  refine ⟨Ω₀, mΩ, P, Z 0, hP, hZ, ?_, fun g hg => (hI.2.2.1 g hg).1, fun f a => ?_⟩
  · filter_upwards [ae_eq_zero_of_gamma hZ {f | inTree K.b f}
      (fun f hf => hI.1.1 f f (Or.inl hf))] with ω hω f hf
    exact hω f hf
  · simp only [scalarCov, if_true]
    refine (le_abs_self _).trans ((hI.2.2.2.1 f f).trans ?_)
    rw [Lib.Misc.ldist_self']
    simp

/-! ## The estimate at one level -/

/-- `‖E[D³𝓡(A+Z)] - E[D³𝓡(A'+Z)]‖_{e,D} ≤ 36 c^{-1/2} (1 + log β)^8 max_Y|A - A'| (‖Φ(A+Z)‖₂ +
‖Φ(A'+Z)‖₂) + E[far(A+Z)] + E[far(A'+Z)]`. -/
theorem core {β : ℝ} (hβ : 1 ≤ β) (R : WeaklyLocal N β) (e : Link ℤ) {c C : ℝ}
    (hdec : HasDecayOf R.a β c C) {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    [IsProbabilityMeasure P] {Z : Ω₀ → Field ℤ (Lie N)} {Γ : Kern} {b : ℕ}
    (hZ : IsCentredGaussianField P Z (scalarCov Γ)) (hT : ∀ᵐ ω ∂P, ∀ f, inTree b f → Z ω f = 0)
    {cΓ : ℝ} (hcΓ : 0 < cΓ) (hΓlow : ∀ g : Field ℤ ℝ, FreeL2 b g → cΓ * l2sq g ≤ Γ.pair g g) (D : ℝ)
    {A A' : Field ℤ (Lie N)} (hAA : ∀ f, inTree b f → A f = A' f) :
    coefRowNorm (l' := 2) (fun es Xs =>
        R.gaussDeriv Γ Kern.idK A es Xs - R.gaussDeriv Γ Kern.idK A' es Xs) e D ≤
      ENNReal.ofReal (36 / Real.sqrt cΓ * (1 + Real.log β) ^ 8) * fieldSup (A - A') (nearLinks β e) *
        ((∫⁻ ω, nearRow R e D (A + Z ω) ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) +
          (∫⁻ ω, nearRow R e D (A' + Z ω) ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ)) +
      (∫⁻ ω, farRow R e D (A + Z ω) ∂P + ∫⁻ ω, farRow R e D (A' + Z ω) ∂P) := by
  obtain ⟨Yf, hYf, hcard⟩ := exists_Yf hβ e b hcΓ
  refine (main_estimate R e hdec hZ hT hYf hcΓ hΓlow D hAA).trans ?_
  refine add_le_add (mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _) _) le_rfl
  calc 2 * Real.sqrt (Yf.card / cΓ) ≤ 2 * (18 / Real.sqrt cΓ * (1 + Real.log β) ^ 8) := by linarith
    _ = 36 / Real.sqrt cΓ * (1 + Real.log β) ^ 8 := by ring

/-! ## The arithmetic of the constants -/

/-- An exponent `D' ≥ D` with `CF ≤ (log β)^{2D'}` for every `β ≥ 3`. -/
theorem exists_D' (CF D : ℝ) (hD : 1 ≤ D) :
    ∃ D' : ℝ, D ≤ D' ∧ ∀ β : ℝ, 3 ≤ β → CF ≤ Real.log β ^ (2 * D') := by
  have hq : 1 ≤ Real.log 3 := Lib.Gaussian.one_le_log le_rfl
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt CF (lt_of_lt_of_le (by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]; linarith [Real.exp_one_lt_d9]) le_rfl :
      1 < Real.log 3)
  refine ⟨max D ((n : ℝ) / 2), le_max_left _ _, fun β hβ => ?_⟩
  have h2 : (n : ℝ) ≤ 2 * max D ((n : ℝ) / 2) := by
    have := le_max_right D ((n : ℝ) / 2); linarith
  have h0 : 0 ≤ 2 * max D ((n : ℝ) / 2) := by
    have := le_max_left D ((n : ℝ) / 2); linarith
  calc CF ≤ Real.log 3 ^ n := hn.le
    _ = Real.log 3 ^ (n : ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ Real.log 3 ^ (2 * max D ((n : ℝ) / 2)) := Real.rpow_le_rpow_of_exponent_le hq h2
    _ ≤ Real.log β ^ (2 * max D ((n : ℝ) / 2)) :=
        Real.rpow_le_rpow (by linarith) (Real.log_le_log (by norm_num) hβ) h0

theorem ofReal_le_max {β C : ℝ} (hβ : 1 ≤ β) :
    ENNReal.ofReal (C * β ^ C) ≤ ENNReal.ofReal (max C 0 * β ^ max C 0) := by
  refine ENNReal.ofReal_le_ofReal ?_
  rcases le_total 0 C with h | h
  · rw [max_eq_left h]
  · rw [max_eq_right h, zero_mul]
    exact mul_nonpos_of_nonpos_of_nonneg h (Real.rpow_nonneg (by linarith) _)

theorem ofReal_le_max' {β C w : ℝ} (hβ : 0 ≤ β) :
    ENNReal.ofReal (C * β ^ (-w)) ≤ ENNReal.ofReal (max C 0 * β ^ (-w)) :=
  ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hβ _))

theorem arithL {β c B κ : ℝ} (hβ : 1 ≤ β) (hc : 0 ≤ c) (hB : 0 ≤ B) (hκ : 0 ≤ κ) :
    c * β ^ (8 : ℝ) * (2 * (κ * (2 * (B * β ^ B)))) ≤
      max (c * (κ * (2 * (2 * B)))) (8 + B) * β ^ max (c * (κ * (2 * (2 * B)))) (8 + B) := by
  have h : c * β ^ (8 : ℝ) * (2 * (κ * (2 * (B * β ^ B)))) = c * (κ * (2 * (2 * B))) * β ^ (8 + B) := by
    rw [Real.rpow_add (by linarith)]; ring
  rw [h]
  exact mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_exponent_le hβ (le_max_right _ _))
    (by positivity) ((by positivity : 0 ≤ c * (κ * (2 * (2 * B)))).trans (le_max_left _ _))

theorem arithU {β u ε a M Cu c κ : ℝ} (hβ : 1 ≤ β) (hε : 0 < ε) (hCu : 0 ≤ Cu)
    (hc : 0 ≤ c) (hκ : 0 ≤ κ) :
    c * (a * β ^ (ε / 16)) ^ 8 * (2 * (κ * (M * β ^ (-u + ε / 2) + Cu * β ^ (-u)))) ≤
      c * a ^ 8 * (2 * (κ * (M + Cu))) * β ^ (-u + ε) := by
  have hβ0 : 0 < β := by linarith
  have h1 : (a * β ^ (ε / 16)) ^ 8 = a ^ 8 * β ^ (ε / 2) := by
    rw [mul_pow, ← Real.rpow_natCast (β ^ (ε / 16)), ← Real.rpow_mul hβ0.le]
    congr 2
    push_cast
    ring
  have h2 : β ^ (ε / 2) * β ^ (-u + ε / 2) = β ^ (-u + ε) := by
    rw [← Real.rpow_add hβ0]; ring_nf
  have h3 : β ^ (ε / 2) * β ^ (-u) ≤ β ^ (-u + ε) := by
    rw [← Real.rpow_add hβ0]
    exact Real.rpow_le_rpow_of_exponent_le hβ (by linarith)
  rw [h1]
  calc c * (a ^ 8 * β ^ (ε / 2)) * (2 * (κ * (M * β ^ (-u + ε / 2) + Cu * β ^ (-u))))
      = c * a ^ 8 * 2 * κ * (M * (β ^ (ε / 2) * β ^ (-u + ε / 2)) + Cu * (β ^ (ε / 2) * β ^ (-u))) := by
        ring
    _ ≤ c * a ^ 8 * 2 * κ * (M * β ^ (-u + ε) + Cu * β ^ (-u + ε)) := by
        rw [h2]; gcongr
    _ = _ := by ring

end YMFlow.M2.Proofs.Smoothing
