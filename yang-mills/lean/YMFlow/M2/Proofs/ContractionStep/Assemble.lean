module

public import YMFlow.M2.Proofs.ContractionStep.Hyp
import YMFlow.Lib.Laplace.Laplace01
import YMFlow.Lib.Misc.Misc09

/-!
# p.contraction: the remainders of a flow satisfy the hypotheses of t.contraction

For a flow defined up to a level `M ≥ 1`: the actions `RF k`, the parameters `β_k`, the numbers
`λ_k = Flow.lambdaSeq`, the constants `cdec`, `Cdec` of (e.everyfield) (x.remainder) and the constant
functions `C2`, `C3` read from "the remainders are of order `u`" and "(e.onestep) is of order `u + 1/2`".
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace YMFlow.M2.Proofs.ContractionStep

open YMFlow YMFlow.M2

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {q : ℕ} {Fd : PertFlow K q} {u v : ℝ}

open Classical in
/-- The constant of (ii): the constant of "the remainders are of order `u`". -/
def C2 (hu : RemaindersOfOrder K q Fd.W u) (D ε₁ : ℝ) : ℝ :=
  if h : 1 ≤ D ∧ 0 < ε₁ then Classical.choose (hu.2.2 D h.1 ε₁ h.2) else 0

theorem C2_spec (hu : RemaindersOfOrder K q Fd.W u) {D ε₁ : ℝ} (hD : 1 ≤ D) (hε : 0 < ε₁) (F : Flow K)
    (m : ℕ) (hm : F.Def m) :
    F.remNormD m hm q (Fd.W m) D ≤ ENNReal.ofReal (C2 hu D ε₁ * F.βs m ^ (-u + ε₁)) := by
  unfold C2
  rw [dif_pos ⟨hD, hε⟩]
  exact (Classical.choose_spec (hu.2.2 D hD ε₁ hε) F m hm).2

open Classical in
/-- The constant of (iii): the constant of "(e.onestep) is of order `v`". -/
def C3 (hO : OnestepOfOrder K q Fd.a Fd.W v) (D ε₁ : ℝ) : ℝ :=
  if h : 1 ≤ D ∧ 0 < ε₁ then Classical.choose (hO.2 D h.1 ε₁ h.2) else 0

theorem C3_spec (hO : OnestepOfOrder K q Fd.a Fd.W v) {D ε₁ : ℝ} (hD : 1 ≤ D) (hε : 0 < ε₁) (F : Flow K)
    (m : ℕ) (hm1 : F.Def (m + 1)) {Ω₀ : Type} [MeasurableSpace Ω₀] (P : Measure Ω₀)
    (Z : Ω₀ → Field ℤ (Lie N)) (hZ : IsCentredGaussianField P Z (scalarCov (Gseq K.params m))) :
    normDOf (fun _ B es => coordDerivMax fun Xs => onestepDerivZ F m hm1 q Fd.a Fd.W P Z B es Xs)
      (F.βs m) D ≤ ENNReal.ofReal (C3 hO D ε₁ * F.βs m ^ (-v + ε₁)) := by
  unfold C3
  rw [dif_pos ⟨hD, hε⟩]
  exact (Classical.choose_spec (hO.2 D hD ε₁ hε) F m hm1 Ω₀ P Z hZ).2

/-- **The remainders of a flow up to a defined level `M ≥ 1` satisfy the hypotheses of t.contraction.** -/
theorem contractionHyp (hRem : M2.Remainder.Stmt N ε K) (hCov : _root_.YMFlow.Covariance.Stmt N ε K)
    (hu : RemaindersOfOrder K q Fd.W u) (hO : OnestepOfOrder K q Fd.a Fd.W (u + 1 / 2))
    {cdec Cdec : ℝ} (hc : 0 < cdec) (hC : 0 < Cdec)
    (hdec : ∀ (F : Flow K) (m : ℕ) (hm : F.Def m) (W : Fin (q + 1) → LocalAction N Fd.c Fd.Cj),
      EveryFieldFam cdec Cdec (F.βs m) (F.remTerm m hm q W))
    (F : Flow K) {M : ℕ} (hM1 : 1 ≤ M) (hM : F.Def M) :
    ContractionHyp K u cdec Cdec (C2 hu) (C3 hO) M F.βs (RF hRem.1 hRem.2.2.2.2.2.2.1 F Fd)
      (F.lambdaSeq q Fd.a) where
  u_nonneg := hu.2.1
  one_le_M := hM1
  three_le := fun m hm => (@Lib.Misc.three_le_beta _ _ _ F _ (def_mono F hM hm))
  rough := fun m hm => by
    have h := F.rough m (def_mono F hM (Nat.succ_le_of_lt hm))
    rw [mul_assoc] at h
    exact h.trans (mul_le_mul_of_nonneg_right K.ε_le ((@Lib.Laplace.kappa_b_nonneg _ _ K)))
  cdec_pos := hc
  Cdec_pos := hC
  decay := fun m hm => by
    rw [RF_eq _ _ F Fd (def_mono F hM hm)]
    exact remWL_hasDecay _ _ F m _ _ (hdec F m (def_mono F hM hm) (Fd.W m))
  zero := fun j A es Xs _ => by
    have h0 : F.Def 0 := def_mono F hM (Nat.zero_le M)
    rw [RF_eq _ _ F Fd h0, remWL_deriv _ _ F 0 h0 _ (Nat.succ_ne_zero j)]
    exact (hRem.2.2.1 q Fd F h0 j A es Xs).2
  first := fun m hm e X => by
    have hm' : F.Def m := def_mono F hM hm
    rw [RF_eq _ _ F Fd hm', remWL_deriv _ _ F m hm' _ one_ne_zero]
    simp [hRem.2.1 q Fd.c Fd.Cj F m hm' (Fd.W m)]
  maxwell := fun m hm => by
    have hm' : F.Def m := def_mono F hM hm
    unfold WeaklyLocal.HasMaxwell WeaklyLocal.kernel0
    rw [RF_eq _ _ F Fd hm']
    simp only [remWL_deriv _ _ F m hm' (Fd.W m) two_ne_zero]
    exact hRem.2.2.2.1 q Fd F m hm'
  norm := fun D hD ε₁ hε m hm => by
    have hm' : F.Def m := def_mono F hM hm
    rw [RF_eq _ _ F Fd hm', remWL_normD]
    exact C2_spec hu hD hε F m hm'
  onestep_dom := fun D hD m hm B hB => by
    have hm1 : F.Def (m + 1) := def_mono F hM (Nat.succ_le_of_lt hm)
    obtain ⟨Ω₀, _, P, Z, hZ⟩ := exists_real hCov m
    have hdom := (Classical.choose_spec (hO.2 D hD 1 one_pos) F m hm1 Ω₀ P Z hZ).1 B hB
    rw [RF_eq _ _ F Fd hm1.prev]
    refine ⟨fun j' hj' es Xs => ?_, fun e =>
      (hdom 0 (by simp) (fun _ => e) (fun _ => 0)).2.2.2.1 e⟩
    have h := hdom j' (Finset.mem_range.2 hj') es Xs
    exact remWL_gaussDomain _ _ F m hm1.prev (Fd.W m) B es Xs hZ _ (by omega) h.2.2.1 h.2.2.2.2.2.1
      h.2.2.2.2.2.2.1
  onestep := fun D hD ε₁ hε m hm => by
    have hm1 : F.Def (m + 1) := def_mono F hM (Nat.succ_le_of_lt hm)
    obtain ⟨Ω₀, _, P, Z, hZ⟩ := exists_real hCov m
    rw [RF_eq _ _ F Fd hm1.prev, RF_eq _ _ F Fd hm1, onestepNorm_eq _ _ F Fd m hm1 hZ]
    exact C3_spec hO hD hε F m hm1 P Z hZ

end YMFlow.M2.Proofs.ContractionStep
