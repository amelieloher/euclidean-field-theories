module

public import SigmaModel.Proofs.Step.FormalContraction.BoxConstruction

/-!
# The invariant box and same-symmetry comparison
FormalBoxSame, L1943–L1944, L1970–L1986 and L6823–L6857.
-/

public section

namespace SigmaModel

open FormalContraction

theorem FormalBoxSame.proof_of (hBounds : FormalBounds.Stmt) : FormalBoxSame.Stmt := by
  intro 𝒞 n
  classical
  by_cases hv : 𝒞.IsValid
  swap
  · refine ⟨0,fun Λ c' hc' => ?_⟩
    let σ : ℕ × ℕ → ℝ := fun p => 1/(1+(polyRank p : ℝ))
    refine ⟨σ,fun _ => 0,1,fun p => ⟨by dsimp [σ]; positivity,le_rfl⟩,one_pos,?_,?_,?_⟩
    · intro p hp q hq hlt
      dsimp [σ]
      apply one_div_lt_one_div_of_lt (by positivity)
      have hh : (polyRank p : ℝ) < polyRank q := by exact_mod_cast hlt
      linarith
    · intro U hU
      refine ⟨1,one_pos,?_⟩
      intro g sym sym' hℓ hΛ O O' κ κ' C C' ε ε' ε₁ ε₁' hO
      exact False.elim (hv hO.valid)
    · intro g sym hℓ hΛ O κ C ε ε' hO
      exact False.elim (hv hO.valid)
  obtain ⟨cP,BP,ℓP,hcP,hBP,hPred⟩ := Prediction.proof 𝒞.A 𝒞.F
  obtain ⟨σ₀,L,hσ₀,hL,hArray⟩ := PredictionArray.proof cP BP hcP hBP
  obtain ⟨σH,ℓH,hσH,hH⟩ := FormalContraction.proof_of hBounds 𝒞
  let ℓ₀ := max ℓP ℓH
  refine ⟨ℓ₀,?_⟩
  intro Λ c' hc'
  have hPred0 (g : StepGrid) (hℓ : ℓ₀ ≤ g.side)
      (O : StepOps Lattice Lattice) (κ : Lattice → ℝ) (C : Lattice → Lattice → ℝ)
      (ε ε' : EdgeCoef) (hO : O.IsRegularStep g 𝒞.A 𝒞.F 𝒞.c₀ 𝒞.c 𝒞.B κ C ε ε') :
      KernelLe (fun x Y => g.centreDist x Y/g.side) cP O.pred BP (BP*(g.side : ℝ)^2) := by
    obtain ⟨hDiff,_,_⟩ := hPred g hO.grid ((le_max_left _ _).trans hℓ)
      κ C hO.form hO.cov
    rw [← hO.step.2.1] at hDiff
    simpa [latticeDiff] using hDiff [] (by simp)
  obtain ⟨c,B,hc,hcc',hB,hKernel⟩ := class_uniform_smallOn Covariance.proof
    𝒞 hv ℓ₀ Λ c' cP BP hc' hcP hBP hPred0
  let s := min (min σ₀ σH) (c'/2)
  have hs : 0 < s := lt_min (lt_min hσ₀ hσH) (by positivity)
  obtain ⟨σ,τ,τmin,δ,hσ,hDec,hRate,hmin,hMap,hAll⟩ := select_rates 𝒞 n ℓ₀ Λ c' s hs
    (map_bounds_rate hBounds 𝒞 n ℓ₀ Λ c' c B hc hcc' hB hKernel)
  have hσArray p : σ p ≤ σ₀ := (hσ p).2.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hσHalf p : σ p ≤ σH := (hσ p).2.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hσc p : σ p ≤ c'/2 := (hσ p).2.trans (min_le_right _ _)
  have hRows (g : StepGrid) (sym : Finset (Bool × Bool × Bool)) (hℓ : ℓ₀ ≤ g.side)
      (_ : g.side ≤ Λ) (O : StepOps Lattice Lattice) (κ : Lattice → ℝ)
      (C : Lattice → Lattice → ℝ) (ε ε' : EdgeCoef) (hO : O.IsAdapted 𝒞 g sym κ C ε ε') :
      (∀ p, PredictionRows g O.pred (σ p) L) ∧ (∀ x, HasSum (O.pred x) 1) ∧
        ∀ x μ, HasSum (fun Y => O.pred x Y * g.centre Y μ) (x μ) := by
    have hg := hO.regular.grid.lawful
    obtain ⟨hPredDiff,hMass,hAffine⟩ := hPred g hO.regular.grid
      ((le_max_left _ _).trans hℓ) κ C hO.regular.form hO.regular.cov
    rw [← hO.regular.step.2.1] at hPredDiff hMass hAffine
    have hArrHyp : ∀ ds : List (Fin 2), ds.length ≤ 3 →
        ∀ (x : Lattice) (S : Finset Lattice),
          ∑ Y ∈ S, Real.exp (cP * (g.centreDist x Y / g.side)) *
            |latticeDiff ds (fun x => O.pred x Y) x| ≤ BP / (g.side : ℝ)^ds.length := by
      intro ds hds x S
      have h := (hPredDiff ds hds).1 x
      have hh := h.1.sum_le_tsum S
        (fun _ _ => mul_nonneg (Real.exp_nonneg _) (_root_.norm_nonneg _))
      simpa only [Real.norm_eq_abs] using hh.trans h.2
    refine ⟨fun p => ?_,hMass,hAffine⟩
    apply predictionRows_of_array g O.pred (hσ p).1.le hL.le hg.side_pos
    exact hArray g hg O.pred hArrHyp (latticeWeight (σ p))
      (.inr ⟨σ p,(hσ p).1,hσArray p,rfl⟩)
  have hHalf : HalfAt 𝒞 n ℓ₀ Λ σ := by
    intro g sym hℓ hΛ O κ C ε ε' hO U a a' ha ha'
    have h := hH g O sym κ C ε ε' hO ((le_max_right _ _).trans hℓ) n σ U a a'
      (fun p => ⟨(hσ p).1,hσHalf p⟩) ha ha'
    rw [boxInput_eq,boxInput_eq] at h
    exact h.1
  have hFormula := diagonal_formula FormalExact.proof hBounds 𝒞 n ℓ₀ Λ σ L c B hL.le hc
    (fun p => (hσ p).1) hKernel hRows
  have hDiag := diagonal_comparison 𝒞 n ℓ₀ Λ σ σ₀ L c' hL.le hc'
    (fun p => ⟨(hσ p).1.le,hσArray p,hσc p⟩)
    (fun g sym hℓ hΛ O κ C ε ε' hO => (hRows g sym hℓ hΛ O κ C ε ε' hO).1)
  have hCompare := triangular_comparison 𝒞 n ℓ₀ Λ c' σ τ τmin δ hRate hmin
    hMap hAll hHalf hFormula hDiag
  obtain ⟨A,K,hA,hK,hD,hComp,hInv⟩ := invariant_box 𝒞 n ℓ₀ Λ c' σ τ τmin δ
    (fun p => (hσ p).1) hDec hRate hmin hMap hAll hHalf hCompare
  exact ⟨σ,A,K,hA,hK,hD,hComp,hInv⟩

end SigmaModel
