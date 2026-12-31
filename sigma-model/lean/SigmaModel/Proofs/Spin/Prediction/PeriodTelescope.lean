module

public import SigmaModel.Proofs.Spin.Prediction.Bayes
public import SigmaModel.Proofs.Spin.Prediction.PeriodTests
public import SigmaModel.Proofs.Spin.Prediction.NormalizeTelescope

/-!
# The normalized Bayes telescope on a period
L3516–L3517 and L3544–L3548. The initial test is the exact harmonic.
The positive amplitude normalizes the accumulated conditional error.
-/

public section

namespace SigmaModel.SpinPredictionBounds

open MeasureTheory Bg
open scoped ENNReal NNReal

theorem period_telescope {n l k j : ℕ} {X : TorusChain}
    {g : ℕ → StepGrid} {b B : ℕ → ℝ} {C : ℕ → Lattice → Lattice → ℝ}
    {Ag : ℕ → ℝ} {β A D₀ M Ct : ℝ} {K : ℕ}
    (hn : 3 ≤ n) (hkj : k ≤ j) (hcomp : X.IsCompatible g j)
    (hr : ∀ i < j, (g i).IsRegular Ag ∧ 0 < b i)
    (p : ℝ≥0) (hp : 1 ≤ p) (hA : 0 ≤ A) (hD₀ : 0 ≤ D₀)
    (D : SpinPredictionData n l g b k) (ht : SpinPredictionTests C B j A K D)
    (hdef : ∀ m < j-k, ∀ x,
      SpinLpLe (X.locMarginal g b β (k+m+1)) p
        (fun V => ∫ q, D.defect X m x q V ∂X.locBelow g b β (k+m) V)
        (D₀ * (b (k+m))^(-M)))
    (hZsum : ∀ m ≤ j-k, ∀ x, 0 < D.amplitude m x ∧
      (D.amplitude m x)⁻¹ * (∑ t ∈ Finset.range m,
        D.amplitude t x * (D₀ * (b (k+t))^(-M))) ≤ Ct*D₀*(B (k+m))^(1-M)) :
    ∀ m ≤ j-k, ∀ x,
      SpinLpLe (X.locMarginal g b β (k+m)) p
        (fun V => (D.amplitude m x)⁻¹ • X.spinBelowIter g b β k
          (fun q => harmonic l (q ((X.per k).proj x) : Amb n)) m V -
            D.eval (X.per (k+m)) m x V)
        (Ct*D₀*(B (k+m))^(1-M)) := by
  intro m hm x
  have hF (h : ℕ) (hh : h ≤ j-k) :
      D.eval (X.per (k+h)) h x ∈ boundedTests (Config (X.Grp (k+h)) n) (Tensor n l) :=
    ⟨eval_measurable _ D x (ht h hh x).2.2.2.1,A,hA,
      fun q => ((ht h hh x).2.2.2.2.2.2.2 _).1⟩
  have hfactor (h : ℕ) (hh : h < j-k) := (((ht h hh.le x).2.2.2.2.1 hh).1).le
  have htel₀ := bayes_telescope hn hcomp hr (show k+(j-k) ≤ j by omega)
    p hp D x hF hfactor (fun h => D₀*(b (k+h))^(-M))
    (fun h hh => by
      have hpos := (hr (k+h) (by omega)).2
      positivity) (fun h hh => hdef h hh x) m hm
  have hs := hZsum m hm x
  have hbase : D.eval (X.per k) 0 x = fun q => harmonic l (q ((X.per k).proj x) : Amb n) := by
    funext q
    exact (ht 0 (by omega) x).2.2.1 rfl _ (centre k 0 x) rfl
  rw [hbase] at htel₀
  have hscaled := lp_scale (inv_nonneg.mpr hs.1.le) htel₀
  have heq : (D.amplitude m x)⁻¹ • (fun V =>
      X.spinBelowIter g b β k (fun q => harmonic l (q ((X.per k).proj x) : Amb n)) m V -
        D.amplitude m x • D.eval (X.per (k+m)) m x V) =
    (fun V => (D.amplitude m x)⁻¹ •
      X.spinBelowIter g b β k (fun q => harmonic l (q ((X.per k).proj x) : Amb n)) m V -
        D.eval (X.per (k+m)) m x V) := by
    funext V
    simp only [Pi.smul_apply,smul_sub,smul_smul,inv_mul_cancel₀ hs.1.ne',one_smul]
  rw [heq] at hscaled
  exact ⟨hscaled.1,hscaled.2.trans (ENNReal.ofReal_le_ofReal hs.2)⟩

end SigmaModel.SpinPredictionBounds

