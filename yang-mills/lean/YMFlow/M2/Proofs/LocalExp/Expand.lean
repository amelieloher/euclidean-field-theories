module

public import YMFlow.M2.Proofs.LocalExp.Step6
public import YMFlow.M2.Proofs.LocalExp.Assemble

/-!
# p.local: the expansion (e.localexp) and its coefficients

`f_{m,j} = lim_i P_{i,2j}(0)`, for the polynomials `P_{i,j}` of the order `n = 2q+3`.
-/

public section

open Finset Filter

namespace YMFlow.M2.Proofs.LocalExp

open YMFlow M2 YMFlow.Lib.Poly

variable {N : ℕ} {ε : ℝ}

/-- l.localcoeff in the form used here, with a nonnegative constant, and the limits of the `f_{m,j}`. -/
theorem localCoeff_data (K : Construction N ε) (hLC : M2.LocalCoeff.Stmt N ε K) {n : ℕ} (hn : 1 ≤ n)
    (Fd : PertFlow K n) (H : HaarChart N) {F : Field ℤ (SU N) → ℝ} {X : Finset (Link ℤ)}
    (hDep : DependsOn F (X : Set (Link ℤ))) (hCk : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) F X) (hinv : GaugeInv F) :
    ∃ c ν C : ℝ, 0 < c ∧ 0 < ν ∧ 0 ≤ C ∧ PBound K H Fd F ν C ∧ PDecay K H Fd F c ν C ∧
      ∀ j ≤ n, ∃ L, Tendsto (fun m => Llim K H Fd F m j) atTop (nhds L) := by
  obtain ⟨c, ν, C, hc, hν, h, hlim, -⟩ := hLC n hn Fd F X hDep hCk hinv H
  have hle : ∀ (i j : ℕ), C * (1 + (i : ℝ)) ^ (2 * j) * Real.exp (-(c * i)) ≤
      |C| * (1 + (i : ℝ)) ^ (2 * j) * Real.exp (-(c * i)) := fun i j => by
    gcongr; exact le_abs_self C
  refine ⟨c, ν, |C|, hc, hν, abs_nonneg C, fun m i j hj => ?_, fun m i j hj => ?_, fun j hj => ?_⟩
  · obtain ⟨h1, h2, -, h4, -⟩ := h m i j hj
    exact ⟨h1, h2, h4.trans (ENNReal.ofReal_le_ofReal (le_abs_self C))⟩
  · obtain ⟨-, -, h3, -, h5, h6⟩ := h m i j hj
    exact ⟨h3, h5.trans (ENNReal.ofReal_le_ofReal (hle i j)), h6.trans (hle i j)⟩
  · exact (limit_of_increments (fun m i => constTerm (Ploc K H n Fd.W Fd.a m F i j)) _
      (summable_pow_exp (2 * j) hc C) (fun m i => (h m i j hj).2.2.2.2.2) (fun i => hlim i j hj)).2.2

/-- The expansion part of p.local, from the first marginals of the joint laws. -/
theorem expansion (K : Construction N ε) (hfst : FstMarginal K) (hBM : M2.BackstepM.Stmt N ε K)
    (hBE : M2.BetaExp.Stmt N ε K) (hLC : M2.LocalCoeff.Stmt N ε K) (hKm : M2.KmAll.Stmt N ε K)
    (hSc : M2.ScalingAll.Stmt N ε K) (hTP : M2.TreePolyN.Stmt N) (hFZ : M2.FormalZ.Stmt N ε K)
    (hPt : M2.Perturbative.Stmt N ε K) (hMS : ManySteps.Stmt N ε K) (hCov : Covariance.Stmt N ε K)
    (hTl : Tail.Stmt N ε K) {c₁ : ℝ} (hc₁ : LogRadius N c₁) (H : HaarChart N) (hTG : TreeGauge.Stmt N) :
    M2.LocalExp.Expansion N ε K := by
  refine ⟨hKm.1, fun θ _ q F X hDep hCk hinv => ?_⟩
  obtain ⟨hB, hA, hL, -, hW, -⟩ := hFZ
  have hT := tpf hTP
  obtain ⟨Fd⟩ := hPt.1 (2 * q + 3) (by omega)
  obtain ⟨X₀, hX₀⟩ := YMFlow.Lib.SUChart.lie_unit K.two_le_N
  obtain ⟨c, ν, C, hc, hν, hC, hP, hD, hlim⟩ := localCoeff_data K hLC (by omega) Fd H hDep hCk hinv
  obtain ⟨A₅, Lb, -, hLb⟩ := Llim_tail K H Fd F hc hC hP hD
  have h1 : derivForm F X 1 = 0 := (remark (YMFlow.Lib.Misc.commutant N) F X hDep hCk hinv).1
  refine ⟨fun m j => Llim K H Fd F m (2 * j), fun i hi => hlim _ (by omega),
    Llim_zero K H Fd hT hA hW hDep hCk, fun _ m => ?_, fun _ h3 m => ?_, ?_⟩
  · refine Llim_lead K H Fd hT hA hL hW hMS hCov hKm hSc.2.2.2.1 hDep hCk hinv (Or.inl rfl) ?_ m
    intro i hi hi2
    obtain rfl : i = 1 := by omega
    exact h1
  · exact Llim_lead K H Fd hT hA hL hW hMS hCov hKm hSc.2.2.2.1 hDep hCk hinv (Or.inr rfl)
      (fun i hi hi4 => h3 i hi (by omega)) m
  · refine bound_of_large K hc₁ θ q F X hDep hCk _ ((q + 1) * Lb) (fun m => ?_) fun Cx hCx => ?_
    · refine (Finset.sum_le_sum fun i hi => (hLb m (2 * i) ?_).2).trans (le_of_eq ?_)
      · have := mem_range.1 hi; omega
      · rw [sum_const, card_range, nsmul_eq_mul]; push_cast; rfl
    · obtain ⟨B₀, C', h⟩ := large K hfst hBM hBE hTl hTG hT hB hA hL hc₁ hX₀ q Fd H hDep hCk hinv hc hν hC
        hP hD Cx hCx
      refine ⟨B₀, C', fun βss δ j βbar hX β hβ M hM Fl hFl m hmM hm hlg => ?_⟩
      exact h Fl M (def_of_exit K hX hβ hM hFl).1 (hX.2.2 β hβ M hM Fl hFl).2.2.2.2.1 m hmM hm hlg

end YMFlow.M2.Proofs.LocalExp
