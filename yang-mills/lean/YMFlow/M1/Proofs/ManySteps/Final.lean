module

public import YMFlow.M1.Proofs.ManySteps.Split
public import YMFlow.M1.Proofs.ManySteps.Assemble

/-!
# Assembly of Statement 8.5 from the constants of the earlier statements
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory YMFlow

namespace YMFlow.M1.ManySteps

variable {N : ℕ}

/-- Statement 8.5 from the properties of the kernels `J`, `Γ`, the realizations of Statement 4.15 and
the scaling of Statement 4.17. -/
theorem final {p : BlockParams} {c C : ℝ} (hJ : JHyp p c C)
    (hMo : _root_.YMFlow.Facts.Gauss.MomentStmt) (hGI : _root_.YMFlow.GradInv.Stmt N) {RG : ℝ}
    (hRG : ∀ m, RowQ (Gseq p m) 0 RG) {Ccov : ℝ}
    (hCovS : ∀ m j : ℕ,
      (∃ (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (P : Measure Ω₀) (Z : Fin j → Ω₀ → Field ℤ (Lie N)),
        _root_.YMFlow.Covariance.Realization p m j P Z) ∧
      ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P : Measure Ω₀) (Z : Fin j → Ω₀ → Field ℤ (Lie N)),
        _root_.YMFlow.Covariance.Realization p m j P Z →
          _root_.YMFlow.Covariance.Body p Ccov m j P Z)
    (hS : ∀ l, 1 ≤ l → ∀ ν : ℝ, 0 < ν → ∃ c : ℝ, 0 < c ∧ ScalingConst N p l ν c) :
    ∀ ν : ℝ, 0 < ν → ∀ d : ℕ, ∃ c : ℝ, 0 < c ∧ ManyStepsConst N p d ν c ∧
      ∀ (m' i : ℕ) (P : Poly N d), P.wnorm ν ≤ 1 → P.VanishesOnGrad →
        ∀ B : Field ℤ (Lie N), GrowsPoly B →
          GaussPolyAbsConv P ((Jmulti p m' i).act B) (scalarCov (covMulti p m' i)) := by
  intro ν hν d
  obtain ⟨cs, ν', Cs, hcs, hν', hCs, hS'⟩ := scaling_uniform hS hν d
  set Mt := Mtot d (momConst N Ccov) with hMt
  refine ⟨cs, hcs, ⟨ν', max Mt (d * Mt * Cs), hν', ?_⟩, ?_⟩
  · intro m' i P hP1 hPv
    have hP : P.wnorm ν ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hP1
    obtain ⟨Ω₀, _, μ, Z, hZ⟩ := (hCovS m' i).1
    haveI : IsProbabilityMeasure μ := hZ.1
    have hBody := (hCovS m' i).2 Ω₀ μ Z hZ
    obtain ⟨Q, hQv, hQe, hQc, hQn, hQw⟩ := exists_Q hJ hMo hGI hRG hν hS' hBody P hP1 hPv
    refine ⟨Q, hQv, hQe, hQc.trans (le_max_left _ _), ?_, ?_⟩
    · refine hQn.trans (ENNReal.ofReal_le_ofReal ?_)
      have he := Real.exp_pos (-(cs * i))
      calc (d : ℝ) * (Mt * (Cs * Real.exp (-(cs * i)))) = ((d : ℝ) * Mt * Cs) * Real.exp (-(cs * i)) := by
            ring
        _ ≤ max Mt (d * Mt * Cs) * Real.exp (-(cs * i)) := by
            gcongr
            exact le_max_right _ _
    · intro i' B hB
      obtain ⟨Ω', _, μ', Z', hZ'⟩ := (hCovS m' (i + i')).1
      haveI : IsProbabilityMeasure μ' := hZ'.1
      exact semigroup_real hJ hMo hRG hZ' (fun m j Z'' hh => (hCovS m j).2 Ω' μ' Z'' hh) hν hν'
        hP hQw hQe hB
  · intro m' i P hP1 hPv B hB
    have hP : P.wnorm ν ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hP1
    obtain ⟨Ω₀, _, μ, Z, hZ⟩ := (hCovS m' i).1
    haveI : IsProbabilityMeasure μ := hZ.1
    obtain ⟨-, hZs, -⟩ := (hCovS m' i).2 Ω₀ μ Z hZ
    obtain ⟨V, hV⟩ := covMulti_diag_bound hJ.hb hJ.hc hJ.hC hJ.hL hRG i
    obtain ⟨CB, q, hBb⟩ := hB
    have hCB0 : 0 ≤ CB := GrowsPoly.const_nonneg hBb
    obtain ⟨R, hR⟩ := jrowQ hJ m' i q
    exact gaussPolyAbsConv_of_field hZs
      (gauss_momBound hMo hZs (V := V) fun e a => by
        simpa [scalarCov] using (le_abs_self _).trans (hV m' e))
      hν hP (mul_nonneg hCB0 hR.nonneg) (fun e => (act_bound hR B hCB0 hBb e).2)

end YMFlow.M1.ManySteps
