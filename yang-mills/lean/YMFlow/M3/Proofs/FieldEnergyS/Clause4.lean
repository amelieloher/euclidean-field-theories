module

public import YMFlow.M3.Proofs.FieldEnergyS.Loc

/-!
# l.fieldenergy, stage A4: the fourth clause of `F2AbsConvS`

The vertex `logDetDerivZ` of `-log|det(𝔨_*𝒟(A))|` at `exp B` is a finite combination of the trace terms; each
trace term vanishes off the finite set `traceSet` of internal labels and is there a product of finite sums of
`𝒩 · 𝒟_B`. All these functions have localised derivatives at the flat field (`LocB`), so the derivatives of the
vertex in the directions of the field `Ã^{(1)}` of linear growth are summable over the links.
-/

@[expose] public section

noncomputable section

open scoped ENNReal Classical Topology
open Filter

namespace YMFlow.M3.Proofs.FieldEnergyS

variable {N : ℕ} {T : Type} {coarse : Pt ℤ → Prop} {tg : GaugeTarget ℤ N T} {δ c : ℝ} {C : ℕ → ℝ}
  {G : GaugeKernels ℤ N T} {b : ℕ}

variable (hb : 0 < b) (htg : tg.IsRepOn (InCoarseZ b) (InCellB b)) (hG : IsGaugeCondOn coarse tg δ c C G)
  (hN : 1 ≤ N) (hc : 0 < c) (H : HaarChart N) (hδ0 : 0 < δ)
include hb htg hG hN hc H hδ0

/-- A trace term of `logDetDerivZ`. -/
theorem locB_term {d m : ℕ} (is : Fin d → FLab N) {σ : Fin d → Fin m} (hσ : Function.Surjective σ)
    (φs : Fin m → GLab N) (n : ℕ) : YMFlow.Lib.Critical.LocB (fun B => logDetTerm tg G b (expField B) is σ φs) 0 n := by
  by_cases hco : ∀ k, ¬ InCoarseZ b (φs k).1
  · have hf : ∀ kk : Fin m, YMFlow.Lib.Critical.LocB (fun B => logDetFactor tg G b (expField B) is σ φs kk) 0 n := fun kk =>
      (LocB.congr (LocB.sum (linkLabs (rep is hσ kk).1) fun i _ =>
        (LocB.mul ((LocB.move (locB_nz hb htg hG hN hc H hδ0 (φs kk) i n)) 0))
          ((LocB.move (locB_dder (fun r => is (fiberEnum σ kk r)) i (φs (finRotate m kk)) n)) 0)))
        fun B => (logDetFactor_eq_sum is hσ φs kk B).symm
    exact (LocB.congr (LocB.prod Finset.univ fun kk _ => hf kk)) fun B => by
      simp only [logDetTerm, if_pos hco]
  · exact (LocB.congr (LocB.const (N := N) 0 0 n)) fun B => by
      simp only [logDetTerm, if_neg hco]

/-- The vertex `logDetDerivZ` of `-log|det|` at `exp B`. -/
theorem locB_logDet {d : ℕ} (is : Fin d → FLab N) (n : ℕ) :
    YMFlow.Lib.Critical.LocB (fun B => logDetDerivZ tg G b (expField B) is) 0 n := by
  refine (LocB.congr (LocB.sum (F := fun (m : Fin (d + 1)) (B : Field ℤ (Lie N)) => if (m : ℕ) = 0 then (0 : ℝ) else
    ((-1 : ℝ) ^ (m : ℕ) / (m : ℕ)) * ∑ σ : Fin d → Fin m, if Function.Surjective σ then
      ∑' φs : Fin m → GLab N, logDetTerm tg G b (expField B) is σ φs else 0) Finset.univ fun m _ => ?_))
    fun B => rfl
  by_cases hm : (m : ℕ) = 0
  · exact (LocB.congr (LocB.const (N := N) 0 0 n)) fun B => by rw [if_pos hm]
  refine (LocB.congr ((LocB.mul (LocB.const (N := N) ((-1 : ℝ) ^ (m : ℕ) / (m : ℕ)) 0 n)) (LocB.sum Finset.univ fun σ _ => ?_)))
    fun B => by rw [if_neg hm]
  by_cases hσ : Function.Surjective σ
  · refine (LocB.congr (LocB.sum (traceSet is hσ) fun φs _ => locB_term hb htg hG hN hc H hδ0 is hσ φs n)) fun B => ?_
    rw [if_pos hσ]
    exact (tsum_eq_sum fun φs hφ => logDetTerm_eq_zero is hσ hφ B).symm
  · exact (LocB.congr (LocB.const (N := N) 0 0 n)) fun B => by rw [if_neg hσ]

/-- **The fourth clause of `F2AbsConvS`** for every field of linear growth in place of `Ã^{(1)}`. -/
theorem clause4_gen (k : ℕ) (A : Field ℤ (Lie N)) {α β : ℝ} (hα : 0 ≤ α)
    (hA : ∀ e, ‖A e‖ ≤ α * (pdist e.1 0 : ℝ) + β) {d : ℕ} (is : Fin d → FLab N) :
    Summable fun es : Fin k → Link ℤ =>
      |dirDeriv (fun B => logDetDerivZ tg G b (expField B) is) 0 es (fun r => A (es r))| :=
  (LocB.summable (locB_logDet hb htg hG hN hc H hδ0 is k)) A hα hA

end YMFlow.M3.Proofs.FieldEnergyS
