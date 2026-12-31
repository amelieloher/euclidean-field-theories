module

public import YMFlow.M2.Proofs.Polynomials.Meas
public import YMFlow.M2.Proofs.Polynomials.Avg

/-!
# Polynomials, helper: the domain clauses of `PartPoly` and `PartCov`

All the conclusions of the expansion and of the covariance bound but the two estimates: the formal averages and the
covariance are the paper's, the average of `f` on `𝒰` is defined, the argument of the norm is Borel.
-/

public section

namespace YMFlow.M2.Proofs.Polynomials

open MeasureTheory YMFlow

variable {N : ℕ} {ε : ℝ} {K : _root_.YMFlow.Construction N ε}

/-- **The domain clauses of `PartPoly`** (all its conclusions but the estimate), for every `n`. -/
theorem partPoly_domain (hGE : M2.GaussEquation.Stmt N ε K) (hPB : M2.PolyBridge.Stmt N)
    (hNE : M2.NormEquiv.Stmt N) (hV : M2.Vertices.Stmt N ε K) (hR : M2.Remainder.Stmt N ε K)
    {c : ℝ} {Cj : ℕ → ℝ} {q : ℕ} {u CW : ℝ} {CR : ℝ → ℝ → ℝ} (H : HaarChart N) {c₁ : ℝ} (hL : LogRadius N c₁)
    {χ₀ : ℝ → ℝ} (hχ : CutoffSpec χ₀) {D : ℝ}
    {W : (F : Flow K) → (m : ℕ) → F.Def m → Fin (q + 1) → LocalAction N c Cj}
    (hW : M2.OneStepDataWith K q W u CW CR) (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1))
    (S : EventSetting F m hm1 c₁ χ₀ D) (𝒴 : Finset (Pt (Torus (F.side (m + 1))))) (ν : ℝ) (d : ℕ)
    (f : MvPolynomial (LocalVar K.b (F.side (m + 1)) (F.side m) N) ℝ) (hdeg : f.totalDegree ≤ d)
    (hloc : IsLocalAt (F.side_succ hm1) f 𝒴 ν) (n : ℕ) :
    (∀ B, FormalIntegrable (torusGamma K (W F m hm1.prev 0) (F.side (m + 1)) (F.side m))
      (jmapT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel)
      (fun j => torusYj K (W F m hm1.prev) H j) (localEval f) n B) ∧
    (∀ B, M2.GaussCovDomain (torusGamma K (W F m hm1.prev 0) (F.side (m + 1)) (F.side m))
      (fun Z => localEval f (applyJT (jmapT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel) B + Z) B)
      (fun Z => remainderR F m hm1.prev (W F m hm1.prev)
        (applyJT (jmapT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel) B + Z))) ∧
    (∀ V ∈ S.𝒰, M2.AvgIntegrable S (localEval f) V) ∧
    AEMeasurable (fun V => S.avg (localEval f) V -
      ∑ j ∈ Finset.range (n + 1), S.s ^ j * formalAvgT (torusGamma K (W F m hm1.prev 0) (F.side (m + 1)) (F.side m))
        (jmapT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel)
        (fun j => torusYj K (W F m hm1.prev) H j) (localEval f) j (S.Bfld V) +
      M2.gaussCovT (torusGamma K (W F m hm1.prev 0) (F.side (m + 1)) (F.side m))
        (fun Z => localEval f (applyJT (jmapT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel)
          (S.Bfld V) + Z) (S.Bfld V))
        (fun Z => remainderR F m hm1.prev (W F m hm1.prev)
          (applyJT (jmapT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel) (S.Bfld V) + Z)))
      ((F.law (m + 1) hm1).restrict S.𝒰) :=
  ⟨fun B => formalIntegrable_data hGE hPB hNE hV H hW F m hm1 𝒴 ν d f hdeg hloc n B,
    fun B => gaussCovDomain_data hGE hPB hNE hR hW F m hm1 𝒴 ν d f hdeg hloc B,
    fun V _ => avgIntegrable_localEval hL hχ S f V,
    (measurable_Phi hGE hV hR H hL hχ hW F m hm1 S f n).aemeasurable⟩

end YMFlow.M2.Proofs.Polynomials
