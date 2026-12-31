module

public import KPZ.Proofs.Sec06.Expansion.LongInitialPlanar
import KPZ.Proofs.Sec06.Expansion.GaussianLimit
import KPZ.Proofs.Sec06.Expansion.LimitTails
import Mathlib.Data.Finset.Max

/-! Uniform Gaussian moments for the long-initial coefficients on the tori
and the plane (Step 5 of the proof of Theorem 6.4). -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace KPZ.Expansion

/-- The state-space moments of the two limits follow uniformly from the
finite-polynomial comparison and Gaussian domination. -/
public theorem longInitialMoments (η : Mollifier) (k n : ℕ) {a₀ c C α : ℝ} {N₀ : ℕ}
    (ha₀ : 1 ≤ a₀) (hc : 0 < c) (hC : 0 < C) (hα : 0 ≤ α) (hN₀ : 1 ≤ N₀)
    {αs : ℕ → ℕ → ℝ} {αo : ℕ → ℕ → ℕ → ℝ}
    (hαs : ∀ m q, 3 ≤ αs m q) (hαo : ∀ m r q, 3 ≤ αo m r q) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ {n₀ n₁ n₂ r₁ r₂ : ℕ}, n₀+n₁+n₂+r₁+r₂ ≤ n →
    ∀ (T : Icc (0:ℝ) 1) (A : FiniteTorus → PositionMeasures (n₀+n₁+n₂))
      (B : PositionMeasures (n₀+n₁+n₂)) (P : FiniteTorus → ℕ → ℕ → PositionMeasures (n₀+n₁+n₂)),
    (∀ p N, 1 ≤ N → Nonempty
      (PolynomialData η (k+1) n a₀ αs αo p.val.1 p.val.2 T N n₀ n₁ n₂ r₁ r₂ (P p N))) →
    ∀ j ≤ k,
    (∀ p, weightedVariation 1 (A p) ≤ ENNReal.ofReal C ∧
      ∀ N ≥ N₀, weightedVariation 1 (P p N j-A p) ≤ ENNReal.ofReal (C * Real.exp (-c*N))) →
    weightedVariation 1 B ≤ ENNReal.ofReal C →
    Tendsto (fun m => weightedVariation 1 (A (diagonalTorus hα m)-B)) atTop (𝓝 0) →
    (∀ p, ∫⁻ X, ENNReal.ofReal (Real.exp ((⨆ i, torusNorm p.val.2 (X i))^2/C'))
      ∂(A p).totalVariation ≤ ENNReal.ofReal C') ∧
    (∫⁻ X, ENNReal.ofReal (Real.exp ((⨆ i, torusNorm ⊤ (X i))^2/C')) ∂B.totalVariation) ≤
      ENNReal.ofReal C' := by
  let I := Fin (n+2*(k+1)+1) × Fin (n+1) × Fin (k+2)
  let f (p : I) := max 3 (max (αs p.1.val p.2.2.val) (αo p.1.val p.2.1.val p.2.2.val))
  obtain ⟨x,_,hx⟩ := Finset.exists_max_image (Finset.univ : Finset I) f Finset.univ_nonempty
  have hb : 0 ≤ f x := zero_le_three.trans (le_max_left _ _)
  have hmaxs : ∀ m ≤ n + 2*(k+1), ∀ q < k+1, αs m q ≤ f x := by
    intro m hm q hq
    let y : I := (⟨m,by omega⟩,0,⟨q,by omega⟩)
    exact (le_max_left (αs m q) (αo m 0 q)).trans
      ((le_max_right 3 _).trans (hx y (Finset.mem_univ _)))
  have hmaxo : ∀ m ≤ n, ∀ r ≤ n, ∀ q < k+1, αo m r q ≤ f x := by
    intro m hm r hr q hq
    let y : I := (⟨m,by omega⟩,⟨r,by omega⟩,⟨q,by omega⟩)
    exact (le_max_right (αs m q) (αo m r q)).trans
      ((le_max_right 3 _).trans (hx y (Finset.mem_univ _)))
  obtain ⟨U,D,hU,hD,htail⟩ :=
    finitePolynomial_gaussianTail η (k+1) n ha₀ hb hαs hαo hmaxs hmaxo
  let M := max C D
  have hM : 0 < M := hC.trans_le (le_max_left _ _)
  obtain ⟨G,γ,_,hγ,hlimit⟩ :=
    gaussianTail_of_approximation hM.le hU (by norm_num : (0:ℝ) < 1/8) hc N₀
  let V := max C G
  obtain ⟨C',hC',hmoment⟩ :=
    observationMoment_of_exit (hC.trans_le (le_max_left C G)) hγ
  refine ⟨C',hC',?_⟩
  intro n₀ n₁ n₂ r₁ r₂ hn T A B P hdata j hj hA hB hvar
  let m := n₀+n₁+n₂
  have hAtail (p : FiniteTorus) (R : ℝ) (hR : 0 ≤ R) :
      (A p).totalVariation (torusExit p.val.2 m R) ≤ ENNReal.ofReal (G*Real.exp (-γ*R^2)) := by
    apply hlimit m (fun N => P p N j) (A p) (torusExit p.val.2 m) ?_ ?_ R hR
    · intro N hN
      exact ((hA p).2 N hN).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
    · intro N hN r hr
      have hN' := hN₀.trans hN
      obtain ⟨Q⟩ := hdata p N hN'
      have h := htail p.property.1 p.property.2.1 hN' p.property.2.2.1 p.property.2.2.2
        T.property hn Q j (by omega) r hr
      rw [show r^2/8 = (1:ℝ)/8*r^2 by ring] at h
      exact h.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le))
  have hBtail (R : ℝ) (hR : 0 ≤ R) :
      B.totalVariation (torusExit ⊤ m R) ≤ ENNReal.ofReal (G*Real.exp (-γ*R^2)) :=
    planeExit_of_diagonal (fun N => A (diagonalTorus hα N)) B hvar
      (fun N => hAtail (diagonalTorus hα N) R hR)
  have ht (R : ℝ) :
      ENNReal.ofReal (G*Real.exp (-γ*R^2)) ≤ ENNReal.ofReal (V*Real.exp (-γ*R^2)) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
  have hV : ENNReal.ofReal C ≤ ENNReal.ofReal V := ENNReal.ofReal_le_ofReal (le_max_left _ _)
  exact ⟨fun p => hmoment p.val.2 m (A p) ((hA p).1.trans hV)
    (fun R hR => (hAtail p R hR).trans (ht R)),
    hmoment ⊤ m B (hB.trans hV) (fun R hR => (hBtail R hR).trans (ht R))⟩

end KPZ.Expansion
