module

public import SigmaModel.Proofs.Exp.MatrixTerms.MatTail
public import SigmaModel.Proofs.Exp.MatrixTerms.TailEnvelope

/-!
# Ordinary matrix exponents as kind bounds (L1604–L1614, L1630–L1634)

The degree envelopes bound both values and rotation derivatives. The derivative
of the order-six tail is its convergent series of derivatives, and the sum of
the envelopes bounds the tail at a common support.
-/

public section

namespace SigmaModel.ExpMatrixTerms

open Classical Filter
open scoped Topology Matrix

variable {𝕜 G G' : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G']
  {n : ℕ} (X : StepOn 𝕜 n G G') (s : StepState n G G')

theorem matExp_jet {P : Finset G'} {K B Z : ℝ} (h : LinkDomain X s P K B Z)
    (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T') (hd : ∀ x y, 0 ≤ X.T.dist x y)
    (hA : ∀ R ⊆ P, Bg.KernelBound (fun x y : X.freeIn s R => X.T.dist x y)
      K⁻¹ (X.walkA s R) K K)
    (hC : ∀ R ⊆ P, Bg.KernelBound (fun x y : X.freeIn s R => X.T.dist x y)
      K⁻¹ (X.walkC s R) K K) (hsmall : K ^ 2 * B ^ 2 ≤ 1 / 8)
    (o : G') (j : Fin 3) (hsum : Summable fun l : ℕ => degreeEnvelope X K B Z (l + 2) o P) :
    JetAt 8 X.u' (fun W => X.matExp {s with V := W} j o P) s.V
      (matEnvelope X K B Z j o P) := by
  by_cases hj : j = 2
  · subst j
    simp only [matEnvelope, ite_true]
    constructor
    · intro m A
      have htail := matTail_series X s h hg hc hd hA hC hsmall o m A
      exact htail.1.smooth.congr_of_eventuallyEq htail.2
    · intro m hm A hA'
      have ht := matTail_series X s h hg hc hd hA hC hsmall o m A
      have hs := ht.1.derivatives m hm (fun i => Pi.single i 1)
      have hb (l : ℕ) : ‖iteratedFDeriv ℝ m (fun v =>
          matDegree X {s with V := rotateSpins A v s.V} (l + 2) o P) 0
          (fun i => Pi.single i 1)‖ ≤ degreeEnvelope X K B Z (l + 2) o P :=
        (matDegree_jet X s h hg hc o (l + 2)).2 m hm A hA'
      have hn := hsum.of_nonneg_of_le (fun _ => norm_nonneg _) hb
      rw [(ht.2.iteratedFDeriv ℝ m).eq_of_nhds, ← hs.tsum_eq]
      exact (norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum hb hsum)
  · have he : (fun W => X.matExp {s with V := W} j o P) =
        fun W => matDegree X {s with V := W} j o P := by
      funext W
      simp [StepOn.matExp, hj, matDegree]
    rw [he]
    simpa [matEnvelope, hj] using matDegree_jet X s h hg hc o (j : ℕ)

private theorem jet_ofReal {G₀ : Type} {r : ℕ} {u B : ℝ} {V : Config G₀ n}
    {f : Config G₀ n → ℝ} (h : JetAt r u f V B) :
    JetAt r u (fun W => (f W : 𝕜)) V B := by
  let L : ℝ →L[ℝ] 𝕜 := RCLike.ofRealCLM
  refine ⟨fun m A => L.contDiff.contDiffAt.comp 0 (h.1 m A), ?_⟩
  intro m hm A hA
  let g := fun v : Fin m → ℝ => f (rotateSpins A v V)
  change ‖iteratedFDeriv ℝ m (L ∘ g) 0 (fun i => Pi.single i 1)‖ ≤ B
  rw [L.iteratedFDeriv_comp_left (h.1 m A) (by exact_mod_cast hm)]
  simpa [L, ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply] using
    h.2 m hm A hA

/-- The common ordinary envelope gives a kind bound at every derivative order up to eight. -/
theorem ordinary_kind_le {K B Z c q t : ℝ} {r : ℕ} (hr : r ≤ 8)
    (hK : 0 ≤ K) (hB : 0 ≤ B) (hZ : 0 ≤ Z) (hc₀ : 0 ≤ c)
    (hq : 0 ≤ q) (hq' : q ≤ 1 / 4) (ht : 0 ≤ t)
    (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T') (hd : ∀ x y, 0 ≤ X.T.dist x y)
    (hM : 100 * (X.g.side : ℝ) ≤ X.M) (hM' : 0 < X.M') (hMM' : (X.M : ℝ) ≤ 2 * X.M')
    (hsmall : K ^ 2 * B ^ 2 ≤ 1 / 8)
    (hA : ∀ s R, Bg.KernelBound (fun x y : X.freeIn s R => X.T.dist x y)
      K⁻¹ (X.walkA s R) K K)
    (hC : ∀ s R, Bg.KernelBound (fun x y : X.freeIn s R => X.T.dist x y)
      K⁻¹ (X.walkC s R) K K)
    (hdom : ∀ (s : StepState n G G') (o : G') (P : Finset G') (j : Fin 3),
      X.supp (.term (.mat j) o P 0) ⊆ s.B →
      X.IsGood s (X.supp (.term (.mat j) o P 0)) →
      X.IsSmall s (wide X.g X.T' X.M 10 (insert o P)) →
      LinkDomain X s P K B Z)
    (hsite : ∀ (j : Fin 3) l, SiteLe X.T' X.M' t
      (fun p : G' × Finset G' => X.supp (.term (.mat j) p.1 p.2 0))
      (fun p => degreeEnvelope X K B Z l p.1 p.2)
      (12 * c * ((l : ℝ) + 2) ^ 2 * q ^ (l + 1))) (j : Fin 3) :
    X.KindLe r (.mat j) t (tailBudgetConstant * c * q ^ ((j : ℕ) + 1)) := by
  have hjel (s : StepState n G G') (o : G') (P : Finset G')
      (hs : X.supp (.term (.mat j) o P 0) ⊆ s.B)
      (hgood : X.IsGood s (X.supp (.term (.mat j) o P 0)))
      (hsm : X.IsSmall s (wide X.g X.T' X.M 10 (insert o P))) :
      JetAt 8 X.u' (fun W => X.expo {s with V := W} (.mat j) o P) s.V
        (matEnvelope X K B Z j o P) := by
    have hj := matExp_jet X s (hdom s o P j hs hgood hsm) hg hc hd
      (fun R _ => hA s R) (fun R _ => hC s R) hsmall o j
      (degreeEnvelope_tail_summable X hK hB hZ hc₀ hq hq' ht j (hsite j) o P)
    exact jet_ofReal hj
  refine ⟨matEnvelope X K B Z j, ?_,
    matEnvelope_site_of_degree X hK hB hZ hc₀ hq hq' ht j (hsite j)⟩
  refine ⟨matEnvelope_nonneg X hK hB hZ j,
    fun o P h => matEnvelope_connected X hg hc hM hM' hMM' K B Z j o P h, ?_, ?_⟩
  · intro s o P hs hgood hsm
    have h := hjel s o P hs hgood hsm
    exact jet_value h
  · intro s o P hs hgood hsm _
    have h := hjel s o P hs hgood hsm
    exact ⟨fun m A => (h.1 m A).of_le (by exact_mod_cast hr),
      fun m hm A hA' => h.2 m (hm.trans hr) A hA'⟩

end SigmaModel.ExpMatrixTerms
