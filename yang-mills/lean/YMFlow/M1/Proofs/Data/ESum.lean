module

public import YMFlow.Lib.OneStep.XU1
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exponential
import YMFlow.Lib.Graphs.Graphs01
import YMFlow.Lib.Graphs.Graphs07
import YMFlow.Lib.OneStep.OneStep01
public import YMFlow.Lib.OneStep.OneStep04

/-!
# The sums over the terms of the torus decomposition of `Ē_m`

From the torus clause of `Sbar.Family` (the weighted sum `Σ_x Σ_Y [f ∈ θ_x Y] e^{c sdiam Y/(log α)²} τ^l
‖D^l(ē_Y ∘ θ_x)‖_∞ ≤ B`) to the sums of 6.4(b), (c): the polynomials `(1 + sdiam Y)^p` are absorbed by
the exponential weight at the cost of `(log α)^{2p}` (note, proof of 6.4(b)); the power `s^{j+1}` of the
derivative is at most `q^6 τ^l`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace YMFlow.M1.Data

open YMFlow

variable {N : ℕ}

theorem E_sum_le {L : ℕ+} (e : Finset (Link ℤ) → Field ℤ (SU N) → ℝ) (s : ℝ)
    (hS : Facts.SU.Stmt N) {Cm : ℝ} (hC : Lib.OneStep.CmProp N 6 Cm)
    (hdep : ∀ Y, DependsOn (e Y) (Y : Set (Link ℤ)))
    (hsm : ∀ Y V, ContDiffAt ℝ ((6 : ℕ) : WithTop ℕ∞) (chart (e Y) Y V) 0)
    (hs0 : 0 < s) (hs1 : s ≤ 1) {c ℓ ℓ' q τ B : ℝ} (hc : 0 < c) (hℓ : 1 ≤ ℓ) (hℓ' : 0 < ℓ')
    (hℓℓ : ℓ' ≤ ℓ) (hq : 1 ≤ q) (hsτ : s ≤ q * τ)
    (hfam : ∀ (f : Link (Torus L)) (l : ℕ), l ≤ 6 →
      (∑ x : Pt (Torus L), ∑' Y : Finset (Link ℤ), if f ∈ torusImage x Y then
        ENNReal.ofReal (Real.exp (c * sdiam Y / ℓ' ^ 2) * τ ^ l) *
          supDeriv (torusTerm (e Y) x) (torusImage x Y) l else 0) ≤ ENNReal.ofReal B)
    {j : ℕ} (hj : j + 1 ≤ 6) (D : ℝ) (hD : 0 ≤ D) (A : Field (Torus L) (Lie N))
    (e₁ : Link (Torus L)) (R' : ℝ) (hR : 0 ≤ R') (Q : Pt (Torus L) × Finset (Link ℤ) → Prop)
    [DecidablePred Q] (hQ : ∀ i, Q i → R' ≤ sdiam i.2) :
    ∑' es : Fin j → Link (Torus L),
        ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e₁ es : Fin (j + 1) → Link (Torus L)) : ℝ)) ^ D) *
          ∑' i, (if Q i then dirDerivSup ((torusDecompOf L e 1 s).term i) A
            (Fin.cons e₁ es : Fin (j + 1) → Link (Torus L)) else 0) ≤
      ENNReal.ofReal (Lib.OneStep.Mconst 1 Cm j * ((2 * (D + 4 * (j : ℝ)) / c) ^ (D + 4 * (j : ℝ)) *
        Real.exp (c / 2)) * ℓ ^ (2 * (D + 4 * (j : ℝ))) * Real.exp (-(c * R') / (2 * ℓ ^ 2)) *
          q ^ 6 * (6 * B)) := by
  classical
  have hCm : 0 ≤ Cm := by linarith [hC.1]
  have hp : 0 ≤ D + 4 * (j : ℝ) := by positivity
  have h := Lib.OneStep.coverTerms_torus L e 1 s hdep hsm
  refine ((Lib.OneStep.CoverTerms.sum_le h) hS hC hs0 (hs1.trans one_le_two) hj D hD A e₁ Q (fun i => sdiam i.2)
    (fun i => Lib.Graphs.sdiam_torusImage_le i.1 i.2)
    (fun i => Finset.card_image_le.trans (Lib.Graphs.card_le_sdiam_int i.2))).trans ?_
  set K0 : ℝ := Lib.OneStep.Mconst 1 Cm j * ((2 * (D + 4 * (j : ℝ)) / c) ^ (D + 4 * (j : ℝ)) *
        Real.exp (c / 2)) * ℓ ^ (2 * (D + 4 * (j : ℝ))) * Real.exp (-(c * R') / (2 * ℓ ^ 2)) *
          q ^ 6 with hK0
  have hK0nn : 0 ≤ K0 := by
    have := Lib.OneStep.Mconst_nonneg (κ := 1) hCm j
    have : 0 ≤ Real.exp (c / 2) := (Real.exp_pos _).le
    positivity
  have hA : ∀ i : Pt (Torus L) × Finset (Link ℤ),
      (if (Q i ∧ e₁ ∈ torusImage i.1 i.2) then
        ENNReal.ofReal (Lib.OneStep.Mconst 1 Cm j * (1 + ((sdiam i.2 : ℕ) : ℝ)) ^ (D + 4 * (j : ℝ)) * s ^ (j + 1)) *
          Lib.OneStep.Dsum (torusTerm (e i.2) i.1) (torusImage i.1 i.2) (j + 1) else 0) ≤
      ∑ l ∈ Finset.Icc 1 (j + 1), ENNReal.ofReal K0 * (if e₁ ∈ torusImage i.1 i.2 then
        ENNReal.ofReal (Real.exp (c * sdiam i.2 / ℓ' ^ 2) * τ ^ l) *
          supDeriv (torusTerm (e i.2) i.1) (torusImage i.1 i.2) l else 0) := by
    intro i
    by_cases hq' : Q i ∧ e₁ ∈ torusImage i.1 i.2
    · rw [if_pos hq']
      unfold Lib.OneStep.Dsum
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun l hl => ?_
      rw [if_pos hq'.2, ← mul_assoc, ← ENNReal.ofReal_mul hK0nn]
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
      have hl' := Finset.mem_Icc.1 hl
      exact Lib.OneStep.absorb (Lib.OneStep.Mconst_nonneg (κ := 1) hCm j) hp hc hℓ hℓ' hℓℓ hR (hQ i hq'.1) hs0.le hs1 hq hsτ
        hl'.2 hj
    · rw [if_neg hq']
      exact bot_le
  have hf : ∀ l ∈ Finset.Icc 1 (j + 1), ∑' i : Pt (Torus L) × Finset (Link ℤ),
      (if e₁ ∈ torusImage i.1 i.2 then ENNReal.ofReal (Real.exp (c * sdiam i.2 / ℓ' ^ 2) * τ ^ l) *
          supDeriv (torusTerm (e i.2) i.1) (torusImage i.1 i.2) l else 0) ≤ ENNReal.ofReal B := by
    intro l hl
    rw [Lib.OneStep.tsum_pt_prod]
    exact hfam e₁ l ((Finset.mem_Icc.1 hl).2.trans hj)
  calc _ ≤ ∑' i : Pt (Torus L) × Finset (Link ℤ), ∑ l ∈ Finset.Icc 1 (j + 1), ENNReal.ofReal K0 *
        (if e₁ ∈ torusImage i.1 i.2 then
          ENNReal.ofReal (Real.exp (c * sdiam i.2 / ℓ' ^ 2) * τ ^ l) *
            supDeriv (torusTerm (e i.2) i.1) (torusImage i.1 i.2) l else 0) :=
        ENNReal.tsum_le_tsum hA
    _ = ∑ l ∈ Finset.Icc 1 (j + 1), ENNReal.ofReal K0 * ∑' i : Pt (Torus L) × Finset (Link ℤ),
        (if e₁ ∈ torusImage i.1 i.2 then
          ENNReal.ofReal (Real.exp (c * sdiam i.2 / ℓ' ^ 2) * τ ^ l) *
            supDeriv (torusTerm (e i.2) i.1) (torusImage i.1 i.2) l else 0) := by
        rw [Summable.tsum_finsetSum fun l _ => ENNReal.summable]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [ENNReal.tsum_mul_left]
    _ ≤ ∑ l ∈ Finset.Icc 1 (j + 1), ENNReal.ofReal K0 * ENNReal.ofReal B :=
        Finset.sum_le_sum fun l hl => mul_le_mul' le_rfl (hf l hl)
    _ = ((j + 1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal K0 * ENNReal.ofReal B) := by
        rw [Finset.sum_const, Nat.card_Icc]
        simp
    _ ≤ ENNReal.ofReal 6 * (ENNReal.ofReal K0 * ENNReal.ofReal B) := by
        gcongr
        rw [ENNReal.ofReal_ofNat]
        exact_mod_cast hj
    _ = ENNReal.ofReal (K0 * (6 * B)) := by
        rw [← ENNReal.ofReal_mul hK0nn, ← ENNReal.ofReal_mul (by norm_num), mul_left_comm]

end YMFlow.M1.Data
