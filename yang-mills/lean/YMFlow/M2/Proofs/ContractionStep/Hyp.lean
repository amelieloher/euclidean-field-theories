module

public import YMFlow.M2.Proofs.ContractionStep.Onestep
public import YMFlow.M1.Statements.Covariance

/-!
# p.contraction: the hypotheses of t.contraction for the remainders of a flow

The weakly local actions `RF k` (the remainder `𝓡_k` of `remWL` where `U_k` is defined, else zero), the
constant functions `C2`, `C3` read from the orders of the remainders and of (e.onestep), and the
verification of `ContractionHyp` for a flow up to a defined level `M ≥ 1`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace YMFlow.M2.Proofs.ContractionStep

open YMFlow YMFlow.M2

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- The weakly local action zero. -/
def zeroWL (β : ℝ) : WeaklyLocal N β where
  a := fun _ _ => 0
  dep := fun _ _ _ _ => rfl
  gauge := fun _ _ _ => rfl
  smooth := fun _ _ => contDiffAt_const
  symm := fun _ _ _ _ => by simp
  decay := ⟨1, 1, one_pos, one_pos, fun j' _ A e R _ => by
    have h0 : ∀ (t : Pt ℤ × Finset (Link ℤ)) (es : Fin j' → Link ℤ),
        dirDerivSup (wlTerm (fun _ _ => (0 : ℝ)) β t) A (Fin.cons e es : Fin (j' + 1) → Link ℤ) = 0 :=
      fun t es => dirDerivSup_const (fun _ _ _ => rfl) (Nat.succ_ne_zero j') A _
    simp [h0]⟩

theorem def_mono (F : Flow K) {k M : ℕ} (hM : F.Def M) (hk : k ≤ M) : F.Def k :=
  ⟨hM.1.trans' hk, fun i hi => hM.2 i (lt_of_lt_of_le hi hk)⟩

theorem normDOf_congr {f g : (j : ℕ) → Field ℤ (Lie N) → (Fin j → Link ℤ) → ℝ≥0∞}
    (h : ∀ j < 3, ∀ A es, f (j + 1) A es = g (j + 1) A es) (β D : ℝ) :
    normDOf f β D = normDOf g β D := by
  unfold normDOf
  refine iSup_congr fun j => iSup_congr fun hj => ?_
  simp only [h j (Finset.mem_range.1 hj)]

theorem normDOf_zero (β D : ℝ) :
    normDOf (fun j (_ : Field ℤ (Lie N)) (_ : Fin j → Link ℤ) =>
      coordDerivMax fun _ : Fin j → Lie N => (0 : ℝ)) β D = 0 := by
  simp [normDOf, coordDerivMax]

section Hyp

variable (hT : M2.Remainder.Terms N ε K) (hE : M2.Remainder.EveryFieldRem N ε K) (F : Flow K)
  {q : ℕ} (Fd : PertFlow K q)

open Classical in
/-- The remainders of the flow as weakly local actions. -/
def RF (k : ℕ) : WeaklyLocal N (F.βs k) :=
  if hk : F.Def k then remWL hT hE F k hk (Fd.W k) else zeroWL _

theorem RF_eq {k : ℕ} (hk : F.Def k) : RF hT hE F Fd k = remWL hT hE F k hk (Fd.W k) := by
  unfold RF
  rw [dif_pos hk]

theorem remWL_normD (m : ℕ) (hm : F.Def m) {c' : ℝ} {Cj' : ℕ → ℝ} (W : Fin (q + 1) → LocalAction N c' Cj')
    (D : ℝ) : (remWL hT hE F m hm W).normD D = F.remNormD m hm q W D := by
  unfold WeaklyLocal.normD Flow.remNormD
  refine normDOf_congr (fun j _ A es => ?_) _ _
  simp only [remWL_deriv hT hE F m hm W (Nat.succ_ne_zero j)]

theorem onestepNorm_eq (m : ℕ) (hm1 : F.Def (m + 1)) {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {Z : Ω₀ → Field ℤ (Lie N)} (hZ : IsCentredGaussianField P Z (scalarCov (Gseq K.params m))) (D : ℝ) :
    onestepNorm K.params m (F.lambdaSeq q Fd.a m) (remWL hT hE F m hm1.prev (Fd.W m))
        (remWL hT hE F (m + 1) hm1 (Fd.W (m + 1))) D =
      normDOf (fun _ B es => coordDerivMax fun Xs => onestepDerivZ F m hm1 q Fd.a Fd.W P Z B es Xs)
        (F.βs m) D := by
  unfold onestepNorm
  refine normDOf_congr (fun j hj B es => ?_) _ _
  congr 1
  funext Xs
  unfold onestepDeriv onestepDerivZ
  rw [remWL_deriv hT hE F (m + 1) hm1 _ (Nat.succ_ne_zero j),
    remWL_gaussDeriv hT hE F m hm1.prev _ B es Xs hZ _ (Nat.succ_ne_zero j) (by omega)]

end Hyp

/-- A realization of `Z_m` from M1 Covariance with `j = 1`. -/
theorem exists_real (hCov : _root_.YMFlow.Covariance.Stmt N ε K) (m : ℕ) :
    ∃ (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (P : Measure Ω₀) (Z : Ω₀ → Field ℤ (Lie N)),
      IsCentredGaussianField P Z (scalarCov (Gseq K.params m)) := by
  obtain ⟨C, _, h⟩ := hCov
  obtain ⟨Ω₀, hΩ, P, Z, hPZ⟩ := (h m 1).1
  refine ⟨Ω₀, hΩ, P, Z 0, ?_⟩
  have := hPZ.2.2 0
  simpa using this

end YMFlow.M2.Proofs.ContractionStep
