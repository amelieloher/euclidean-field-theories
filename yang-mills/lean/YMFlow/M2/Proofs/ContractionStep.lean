module

public import YMFlow.M2.Statements.Contraction
public import YMFlow.M2.Statements.Linear
public import YMFlow.M2.Proofs.ContractionStep.Assemble

/-!
# p.contraction (Proposition 4.7)

The proof of 10:46-56: the remainders `𝓡_m` of the flow are weakly local actions with parameter `β_m`
(x.remainder; `remWL`), with the constants of (e.decay) from (e.everyfield), which do not depend on `m`;
`𝓡_0 = 0`, the first derivative and the Maxwell coefficient vanish (x.remainder); (ii) is the order `u`
of the remainders and (iii) the order `u + 1/2` of (e.onestep). Theorem t.contraction, applied with
`M = m` (the remainder at a level `m ≥ 1`) and with `M = m + 1` (`λ_m`), gives the conclusions; at the
level `0` the remainder vanishes.
-/

public section

open scoped ENNReal

namespace YMFlow.M2.Proofs.ContractionStep

open YMFlow YMFlow.M2

/-- The norm of the remainder at the level `0` is zero (`𝓡_0 = 0`). -/
theorem remNormD_zero {N : ℕ} {ε : ℝ} {K : Construction N ε} (hZero : M2.Remainder.Zero N ε K) {q : ℕ}
    (Fd : PertFlow K q) (F : Flow K) (h0 : F.Def 0) (D : ℝ) : F.remNormD 0 h0 q (Fd.W 0) D = 0 := by
  unfold Flow.remNormD
  rw [← normDOf_zero (F.βs 0) D]
  refine normDOf_congr (fun j _ A es => ?_) _ _
  congr 1
  funext Xs
  exact (hZero q Fd F h0 j A es Xs).2

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.M2.Contraction.Stmt N ε K) → (_root_.YMFlow.M2.Perturbative.Stmt N ε K) →
    (_root_.YMFlow.M2.Remainder.Stmt N ε K) → (_root_.YMFlow.M2.TorusMoment.Stmt N ε K) →
    (_root_.YMFlow.Covariance.Stmt N ε K) → _root_.YMFlow.M2.ContractionStep.Stmt N ε K := by
  intro N ε K hCon _ hRem _ hCov q Fd u _ _ hu hO
  obtain ⟨cdec, Cdec, hc, hC, hdec⟩ := hRem.2.2.2.2.2.2.1 q Fd.c Fd.Cj
  have hyp := fun (F : Flow K) (M : ℕ) (h1 : 1 ≤ M) (hM : F.Def M) =>
    contractionHyp hRem hCov hu hO hc hC hdec F h1 hM
  refine ⟨⟨hu.1, by linarith [hu.2.1], fun D hD ε₁ hε => ?_⟩, fun ε₁ hε => ?_⟩
  · obtain ⟨C', hC'⟩ := hCon u cdec Cdec (C2 hu) (C3 hO) D hD ε₁ hε
    obtain ⟨C0, hC0⟩ := hu.2.2 D hD ε₁ hε
    refine ⟨C', fun F m hm => ⟨(hC0 F m hm).1, ?_⟩⟩
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · rw [remNormD_zero hRem.2.2.1 Fd F hm D]
      exact bot_le
    · have h := (hC' m F.βs _ (F.lambdaSeq q Fd.a) (hyp F m hpos hm)).1 m le_rfl
      rwa [RF_eq _ _ F Fd hm, remWL_normD] at h
  · obtain ⟨C', hC'⟩ := hCon u cdec Cdec (C2 hu) (C3 hO) 1 le_rfl ε₁ hε
    exact ⟨C', fun F m hm1 =>
      (hC' (m + 1) F.βs _ (F.lambdaSeq q Fd.a) (hyp F (m + 1) (by omega) hm1)).2 m (Nat.lt_succ_self m)⟩

end YMFlow.M2.Proofs.ContractionStep
