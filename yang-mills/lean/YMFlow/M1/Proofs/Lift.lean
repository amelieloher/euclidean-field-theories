module

public import YMFlow.M1.Statements.Covariance
public import YMFlow.M1.Proofs.Lift.Hyp
public import YMFlow.M1.Proofs.Lift.Final

/-!
# Statement 4.16 (Lift): proof

Part (i) is proved for every `ℓ¹` field by induction on `j` (`Lift/Ind`); (ii) from the pointwise bound
on `(e.longlift)` (`Lift/Point`) and the integrals over the cube (`Lift/Box`, `Lift/Sup`); (iii) from
the decay of `J_m` (`Lift/Decay`).
-/

public section

noncomputable section

namespace YMFlow.M1.Lift

open YMFlow

theorem proof (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε)
    (hFacts : _root_.YMFlow.Facts.Fourier.Stmt ∧ _root_.YMFlow.Facts.Fourier.L1Stmt ∧
      _root_.YMFlow.Facts.LaplacianStmt)
    (hLeg : _root_.YMFlow.Legendre.Stmt) (hSym : _root_.YMFlow.Symbols.Stmt N ε K)
    (hFl : _root_.YMFlow.Fluctuation.Stmt N ε K) (hKm : _root_.YMFlow.Km.Stmt N ε K)
    (hU : _root_.YMFlow.Uniform.Stmt N ε K) : _root_.YMFlow.Lift.Stmt N ε K := by
  have H := indHyp N ε K hFacts hLeg hSym hFl hKm hU
  obtain ⟨c₁, C₁, -, -, hS⟩ := hSym
  obtain ⟨c₀, C₀, hc₀, hC₀, hUm⟩ := hU
  obtain ⟨-, c', C', -, hC', hKm2⟩ := hKm
  have hJ : ∀ m (g f : Link ℤ), |Jseq K.params m g f| ≤
      C₀ * Real.exp (-(c₀ * (pdist g.1 (coarseZ K.params.b f.1) : ℝ))) := fun m => (hUm m).2.1
  have hb1 : 1 ≤ K.params.b := by have := K.three_le_b; show 1 ≤ K.b; omega
  have hr3 : 3 ≤ K.params.r := by have := K.four_le_r; show 3 ≤ K.r; omega
  have hT : ∀ (m : ℕ) (k : Dir → ℝ), hsq k ≠ 0 → ∃ G : Matrix Dir Dir ℂ,
      (Kseq K.params m).transInv k = piK k * G * piK k ∧
      mnorm (G - ((hsq k : ℂ)⁻¹) • (1 : Matrix Dir Dir ℂ)) ≤ C' := fun m k hk =>
    ⟨_, (hKm2 m).2.2.2 k hk |>.1, (hKm2 m).2.2.2 k hk |>.2.2.2⟩
  have hK : ∀ (m : ℕ) (k : Dir → ℝ), k ≠ 0 →
      mnorm ((Kseq K.params m).symbolK k - symbolK0 k) ≤ C' * kEuc k ^ 4 := fun m k hk =>
    ((hKm2 m).2.2.1 k hk).2.2
  have hA : ∀ j, Symbols.Alias K.params.b K.params.r j := fun j => (hS j).2.1
  set S₀ : ℝ := ∑' g : Link ℤ, Real.exp (-(c₀ / 2 * (pdist g.1 0 : ℝ))) with hS₀
  have hS₀0 : 0 ≤ S₀ := tsum_nonneg fun _ => (Real.exp_pos _).le
  set Cd : ℝ := C₀ * S₀ + 1 with hCd
  have hCd1 : 1 ≤ Cd := by have := mul_nonneg hC₀.le hS₀0; linarith
  have hdec := jmulti_decay K.params hb1 c₀ C₀ hc₀ hC₀.le Cd (by linarith) hJ
  have hC2 := C2_nonneg K.params.r hC'.le
  refine ⟨c₀ / 2, max Cd (C2 K.params.r C'), by positivity, lt_of_lt_of_le (by linarith) (le_max_left _ _),
    fun m j => ⟨fun B => ?_, fun e f => ?_⟩⟩
  · have hB : Summable fun e => |(⇑B : Field ℤ ℝ) e| :=
      summable_of_hasFiniteSupport ((B.support.finite_toSet).subset fun e he => by simpa using he)
    obtain ⟨A, ψ, h1, h2, h3, h4, h5⟩ := good_all H m j (⇑B) hB
    obtain ⟨hii1, hii2⟩ := body_ii hb1 hr3 hC'.le hT hK hA m j B A h4 h5
    refine ⟨A, ψ, h1, h2, h3, h4, h5, fun e => ?_, fun x i i' => ?_⟩
    · refine (hii1 e).trans ?_
      gcongr
      exact le_max_right _ _
    · refine (hii2 x i i').trans ?_
      gcongr
      exact le_max_right _ _
  · refine ((hdec m j e f).1).trans ?_
    unfold Bd
    gcongr
    exact le_max_left _ _

end YMFlow.M1.Lift

end
