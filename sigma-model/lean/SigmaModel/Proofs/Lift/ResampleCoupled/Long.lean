module

public import SigmaModel.Proofs.Lift.ResampleCoupled.StepChoice
public import SigmaModel.Proofs.Lift.ResampleCoupled.Window

/-! Uniform probability estimate over the half-lag window, L3830–L3844. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.ResampleCoupled

variable {n J L : ℕ} {X : TorusChain} {g : ℕ → StepGrid} {b : ℕ → ℝ} {β : ℝ}
  {A : ℕ → ℝ} [IsProbabilityMeasure (sphUnif n)] {H : HistorySetup n J X g b β A}

/-- Exceptional-event coefficient for the at most eighteen blocks, in both copies. -/
@[expose] noncomputable def exceptionalCoeff (φ : ℝ → ℝ) (L : ℕ) (a : ℝ) : ℝ :=
  72 * (ordinaryGrid φ L).block.card * 6^(a+1)

/-- The probability prefactor of L3842. -/
@[expose] noncomputable def longCoeff (a C₀ C₁ Cg D : ℝ) (φ : ℝ → ℝ) (L : ℕ) : ℝ :=
  let E := exceptionalCoeff φ L a
  36*C₁*C₀*Cg + (144*C₁*E+E)*D^a

/-- Complete the coupling for a gap of at least four. -/
theorem couple_long (φ : ℝ → ℝ) (hg : g = fun _ => ordinaryGrid φ L) (hL : 2 ≤ L)
    (l k : ℕ) (hlk : l ≤ k) (hk : k < J) (hgap : 4 ≤ k-l)
    (P₀ : PairData H l (by omega)) (S₀ : Finset (X.Grp l))
    (hS₀ : S₀.card ≤ 18) (hs₀ : P₀.supported S₀)
    (a C₀ C₁ Cg D B : ℝ) (ha : 0 < a) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hD : 0 < D) (hB : 1 ≤ B) (hd : P₀.expectedChord ≤ ENNReal.ofReal (C₀*B^(-(1/2:ℝ))))
    (hscale : 1+((k-l:ℕ):ℝ) ≤ D*B)
    (hgeom : (1/2:ℝ)^((k-l)/2) ≤ Cg*(1+((k-l:ℕ):ℝ))^(-a))
    (hstrength : ∀ i, l ≤ i → i ≤ l+(k-l)/2 → 1 ≤ b i ∧ b i ≤ 2*B ∧ B ≤ 6*b i)
    (htail : ∀ i, l ≤ i → i ≤ l+(k-l)/2 → ∀ e : EdgeOf (X.Grp i),
      (X.locMarginal (n := n) g b β i) {q | testThreshold A L < ‖(X.per i).diff q e‖} ≤
        ENNReal.ofReal ((b i)^(-(a+1))))
    (rot : ∀ i, i < J → Nonempty (RotateStep n (g i) (b i)))
    (merge : ∀ i, i < J → 1 ≤ b i →
      Nonempty (MergeStep n (g i) (b i) (C₁ * Real.sqrt (b i) / (g i).side^2))) :
    ∃ P : PairData H J le_rfl,
      P.law (PairData.disagreement (X := X) (j := J) (n := n) k) ≤
        ENNReal.ofReal (longCoeff a C₀ C₁ Cg D φ L*(1+((k-l:ℕ):ℝ))^(-a)) := by
  let u := (k-l)/2
  let m := l+u
  have hm : m < J := by dsimp [m,u]; omega
  have hlm : l ≤ m := by dsimp [m]; omega
  have hb := hstrength m hlm le_rfl
  let δ := testThreshold A L
  let E := exceptionalCoeff φ L a
  have hE : 0 ≤ E := by unfold E exceptionalCoeff; positivity
  have hw : WindowBudget H l u δ (ENNReal.ofReal (E*B^(-(a+1)))) := by
    refine window_budget φ hg l u δ (testThreshold_small A L) B (a+1) (by linarith) ?_
    intro i hli hi _ e
    have hb' := hstrength i hli hi
    exact (htail i hli hi e).trans (ENNReal.ofReal_le_ofReal
      (inverse_power_compare (by linarith) (by linarith [hb'.1])
        (by norm_num : (0:ℝ) < 6) (by linarith : 0 < B) hb'.2.2))
  let c := C₁ * Real.sqrt (b m) / (g m).side^2
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hc' : c ≤ 2*C₁*Real.sqrt B := by
    have hL' : (1:ℝ) ≤ (g m).side := by rw [hg]; exact_mod_cast (by omega : 1 ≤ L)
    have hroot : Real.sqrt (b m) ≤ 2*Real.sqrt B := by
      calc
        _ ≤ Real.sqrt (4*B) := Real.sqrt_le_sqrt (by linarith [hb.2.1])
        _ = _ := by
          have hfour : Real.sqrt 4 = 2 := by
            rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]
          rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4), hfour]
    calc
      _ ≤ C₁ * Real.sqrt (b m) :=
        div_le_self (by positivity) (by nlinarith)
      _ ≤ C₁ * (2*Real.sqrt B) := mul_le_mul_of_nonneg_left hroot hC₁
      _ = _ := by ring
  exact merge_history l k hlk hk hgap P₀ S₀ hS₀ hs₀ a C₀ C₁ E D Cg B c ha hC₀ hC₁
    hE hD hB hc hc' hscale hgeom hd δ (testThreshold_pos A L).le hw
    (fun i hi => Classical.choice (rot i hi)) (Classical.choice (merge m hm hb.1))

end SigmaModel.ResampleCoupled
