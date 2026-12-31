module

public import YMFlow.M2.Statements.OneStep
public import YMFlow.Lib.SUChart.SUChart08

/-!
# Polynomials, helper: the derivatives of `𝓡` at nearly flat fields

l.gaussaverage (torus part) for the Dirac law (`Sg = 0`): at every field `A` with `|A| ≤ (log β_m)^D`,
`Σ_{e_2…} (1+diam)^D |∂_{e_1}⋯𝓡(A)| ≤ C β_m^{-u+ε}` for the derivatives of order `1 ≤ j ≤ 3` ((e.rvertex), 09:265).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace YMFlow.M2.Proofs.Polynomials

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem fieldOfCoord_zero {L : ℕ+} :
    fieldOfCoord (N := N) (L := L) (0 : EuclideanSpace ℝ (Link (Torus L) × LieIdx N)) = 0 := by
  funext e
  simp [fieldOfCoord]

/-- **(e.gaussaverage) at a field**: l.gaussaverage on the torus for the Dirac law. -/
theorem partT_pointwise (hPT : M2.GaussAverage.PartT N ε K) (c : ℝ) (Cj : ℕ → ℝ) (q : ℕ) (u CW : ℝ)
    (CR : ℝ → ℝ → ℝ) (D : ℝ) (hD : 1 ≤ D) (ε₁ : ℝ) (hε₁ : 0 < ε₁) :
    ∃ C : ℝ, ∀ W : (F : Flow K) → (m : ℕ) → F.Def m → Fin (q + 1) → LocalAction N c Cj,
    M2.OneStepDataWith K q W u CW CR →
    ∀ (F : Flow K) (m : ℕ) (hm : F.Def m) (A : Field (Torus (F.side m)) (Lie N)),
      (∀ e, ‖A e‖ ≤ Real.log (F.βs m) ^ D) →
      ∀ j ∈ Finset.range 3, ∀ e₁ : Link (Torus (F.side m)),
        ∑ es : Fin j → Link (Torus (F.side m)),
          ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e₁ es : Fin (j + 1) → Link (Torus (F.side m))) : ℝ)) ^ D) *
            coordDerivMax (fun Xs => dirDeriv (remainderR F m hm (W F m hm)) A
              (Fin.cons e₁ es : Fin (j + 1) → Link (Torus (F.side m))) Xs) ≤
          ENNReal.ofReal (C * F.βs m ^ (-u + ε₁)) := by
  obtain ⟨C, hC⟩ := hPT c Cj q u CW CR D hD ε₁ hε₁
  refine ⟨C, fun W hW F m hm A hA j hj e₁ => ?_⟩
  have h := (hC W hW F m hm A hA 0 Matrix.PosSemidef.zero (fun e => by simp; linarith)).2.2 j hj e₁
  have hg0 : multivariateGaussian (0 : EuclideanSpace ℝ (Link (Torus (F.side m)) × LieIdx N))
      (0 : Matrix (Link (Torus (F.side m)) × LieIdx N) (Link (Torus (F.side m)) × LieIdx N) ℝ) =
      Measure.dirac 0 := by
    unfold multivariateGaussian
    simp [CFC.sqrt_zero, Measure.map_const]
  rw [hg0] at h
  simp only [lintegral_dirac, fieldOfCoord_zero, add_zero] at h
  refine le_of_eq_of_le (Finset.sum_congr rfl fun es _ => ?_) h
  rw [← ENNReal.rpow_mul]
  norm_num

/-- The gradient in a link and the first `dirDeriv` in the directions of the basis. -/
theorem inner_coordGrad_eq_dirDeriv {L : ℕ+} {G : Field (Torus L) (Lie N) → ℝ} (hG : Differentiable ℝ G)
    (A : Field (Torus L) (Lie N)) (e : Link (Torus L)) (a : LieIdx N) :
    inner ℝ (lieBasis N a) (coordGrad G A e) =
      dirDeriv G A (Fin.cons e Fin.elim0 : Fin 1 → Link (Torus L)) (fun _ => lieBasis N a) := by
  rw [real_inner_comm, inner_coordGrad]
  have hlin : HasFDerivAt (fun X : Lie N => A + atLink e X)
      (ContinuousLinearMap.single ℝ (fun _ : Link (Torus L) => Lie N) e) 0 := by
    have : (fun X : Lie N => A + atLink e X) =
        fun X => A + ContinuousLinearMap.single ℝ (fun _ : Link (Torus L) => Lie N) e X := by
      funext X; rfl
    rw [this]
    exact (ContinuousLinearMap.hasFDerivAt _).const_add A
  have hd : HasFDerivAt (fun X : Lie N => G (A + atLink e X))
      ((fderiv ℝ G (A + atLink e 0)).comp (ContinuousLinearMap.single ℝ (fun _ : Link (Torus L) => Lie N) e)) 0 :=
    (hG _).hasFDerivAt.comp 0 hlin
  have h1 : HasDerivAt (fun t : ℝ => G (A + t • atLink e (lieBasis N a)))
      (fderiv ℝ (fun X : Lie N => G (A + atLink e X)) 0 (lieBasis N a)) 0 := by
    rw [hd.fderiv]
    have hs : HasDerivAt (fun t : ℝ => t • lieBasis N a) (lieBasis N a) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (lieBasis N a)
    have := hd.comp_hasDerivAt_of_eq (0 : ℝ) hs (by simp)
    refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    simp only [Function.comp]
    congr 1
    funext e'
    simp [atLink, Pi.single_apply]
  have := dirDeriv_one G A e (lieBasis N a) h1
  rw [← this]
  congr 1
  funext i
  fin_cases i
  rfl

end YMFlow.M2.Proofs.Polynomials
