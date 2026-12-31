module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import YMFlow.Lib.Gaussian.Gaussian01
public import YMFlow.Lib.Gaussian.Gaussian03
public import YMFlow.Lib.OneStep.OneStep04
public import YMFlow.Lib.OneStep.OneStep05
public import YMFlow.Lib.OneStep.OneStep06
public import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.Lib.Taylor.Taylor12
public import YMFlow.Lib.Taylor.Taylor20
public import YMFlow.M1.Defs.Common
public import YMFlow.M1.Defs.Lemmas
public import YMFlow.M1.Defs.Nodes
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Local

/-!
# YMFlow.Lib.Gaussian.PJ1

Shared by several M1/M2 lemmas, moved unchanged except for the namespace, `private` and the names of
library lemmas, from:
- `YMFlow.M1.Proofs.Plaquette.Gauss`: `covX`, `Yhat`, `integrable_cmm`, `moment_eq`, `gaussTerm_eq_int`, `gaussTerm_zero`, `formGaussExp_eq_int`
- `YMFlow.M1.Proofs.Plaquette.Isserlis`: `lf`, `bil`, `integrable_coord2`, `lf_mul_lf`, `integrable_lf2`, `integral_lf2`
- `YMFlow.M1.Proofs.Plaquette.Smooth`: `Tx`, `Tx_apply`, `chart_wil`, `chart_wil_eq`, `contDiff_chart_wil`
- `YMFlow.M1.Proofs.Plaquette.Hess`: `chart_wil_one`, `iFD_line`, `contDiff_chart_one`, `iFD_two_diag`
- `YMFlow.M1.Proofs.Plaquette.Hyp`: `dependsOn_wil`, `isCk_wil`
- `YMFlow.M1.Proofs.Plaquette.Leading`: `piP`, `inner_Sv`, `inner_Sv_self`, `bil_piP`, `lead2`, `formGauss_two`
-/

@[expose] public section

section

noncomputable section

namespace YMFlow.Lib.Gaussian

open YMFlow MeasureTheory ProbabilityTheory

section Mom

variable {ι : Type} [Fintype ι] [DecidableEq ι]

end Mom

variable {N : ℕ}

/-! ## One Gaussian vector on the links of `X` -/

/-- The covariance `δ_ab Γ(e,e')` of the coordinates `(e,a)`, `e ∈ X`. -/
def covX (Γ : Kern) (X : Finset (Link ℤ)) : Matrix (X × LieIdx N) (X × LieIdx N) ℝ :=
  fun q q' => if q.2 = q'.2 then Γ q.1 q'.1 else 0

/-- The field `Ŷ(e) = Σ_a y(e,a) t_a` on the links of `X`. -/
def Yhat (X : Finset (Link ℤ)) (y : EuclideanSpace ℝ (X × LieIdx N)) : X → Lie N :=
  fun e => ∑ a, y (e, a) • lieBasis N a

theorem integrable_cmm (hM : _root_.YMFlow.Facts.Gauss.MomentStmt) {Γ : Kern} {X : Finset (Link ℤ)}
    (hS : (covX (N := N) Γ X).PosSemidef) {l : ℕ} (es : Fin l → X)
    (F : ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ) :
    Integrable (fun y => F (fun i => Yhat X y (es i))) (multivariateGaussian 0 (covX Γ X)) := by
  have e : (fun y : EuclideanSpace ℝ (X × LieIdx N) => F (fun i => Yhat X y (es i))) =
      fun y => ∑ α : Fin l → LieIdx N, (∏ i, y (es i, α i)) * F (fun i => lieBasis N (α i)) := by
    funext y
    exact cmm_expand F (fun q => y (es q.1, q.2))
  rw [e]
  exact integrable_finsetSum _ fun α _ =>
    (integrable_prod_coord hM hS (Finset.univ : Finset (Fin l)) (fun i => (es i, α i))).mul_const _

/-- The moments of order two and four of the coordinates agree. -/
theorem moment_eq (hM : _root_.YMFlow.Facts.Gauss.MomentStmt) {Γ : Kern} {X : Finset (Link ℤ)}
    (hS : (covX (N := N) Γ X).PosSemidef) {l : ℕ} (hl : l = 2 ∨ l = 4) (es : Fin l → X)
    (hpsd : (covMat (N := N) Γ (fun i => (es i : Link ℤ))).PosSemidef) (α : Fin l → LieIdx N) :
    ∫ x : EuclideanSpace ℝ (Fin l × LieIdx N), ∏ i, x (i, α i)
        ∂(multivariateGaussian 0 (covMat Γ (fun i => (es i : Link ℤ)))) =
      ∫ y : EuclideanSpace ℝ (X × LieIdx N), ∏ i, y (es i, α i) ∂(multivariateGaussian 0 (covX Γ X)) := by
  rcases hl with rfl | rfl
  · simp only [Fin.prod_univ_two]
    rw [integral_coord_mul hpsd, integral_coord_mul hS]
    rfl
  · simp only [Fin.prod_univ_four]
    rw [integral_coord_mul4 hM hpsd, integral_coord_mul4 hM hS]
    rfl

theorem gaussTerm_eq_int (hM : _root_.YMFlow.Facts.Gauss.MomentStmt) {Γ : Kern} {X : Finset (Link ℤ)}
    (hS : (covX (N := N) Γ X).PosSemidef) {l : ℕ} (hl : l = 2 ∨ l = 4) (es : Fin l → X)
    (hpsd : (covMat (N := N) Γ (fun i => (es i : Link ℤ))).PosSemidef)
    (F : ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ) :
    gaussTerm Γ 0 (fun i => (es i : Link ℤ)) F =
      ∫ y, F (fun i => Yhat X y (es i)) ∂(multivariateGaussian 0 (covX Γ X)) := by
  rw [gaussTerm_eq_sum hM Γ _ hpsd F]
  have e : (fun y : EuclideanSpace ℝ (X × LieIdx N) => F (fun i => Yhat X y (es i))) =
      fun y => ∑ α : Fin l → LieIdx N, (∏ i, y (es i, α i)) * F (fun i => lieBasis N (α i)) := by
    funext y
    exact cmm_expand F (fun q => y (es q.1, q.2))
  rw [e, integral_finsetSum _ fun α _ =>
    (integrable_prod_coord hM hS (Finset.univ : Finset (Fin l)) (fun i => (es i, α i))).mul_const _]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [integral_mul_const, moment_eq hM hS hl es hpsd α, mul_comm]

theorem gaussTerm_zero (Γ : Kern) {l : ℕ} (es : Fin l → Link ℤ) :
    gaussTerm (N := N) Γ 0 es 0 = 0 := by
  simp [gaussTerm]

/-- `formGaussExp` of a derivative form of order two or four is the expectation of the derivative on
the diagonal `(Ŷ, …, Ŷ)`. -/
theorem formGaussExp_eq_int (hM : _root_.YMFlow.Facts.Gauss.MomentStmt) {Γ : Kern}
    {X : Finset (Link ℤ)} (hS : (covX (N := N) Γ X).PosSemidef)
    (hG : ∀ (l : ℕ) (es : Fin l → Link ℤ), (covMat (N := N) Γ es).PosSemidef)
    (G : Field ℤ (SU N) → ℝ) {l : ℕ} (hl : l = 2 ∨ l = 4) :
    formGaussExp (derivForm G X l) 0 Γ =
      ∫ y, derivX G X 1 l (fun _ => Yhat X y) ∂(multivariateGaussian 0 (covX Γ X)) := by
  classical
  unfold formGaussExp
  set f : (Fin l → Link ℤ) → ℝ := fun es => gaussTerm Γ 0 es (derivForm G X l es) with hf
  have hinj : Function.Injective (fun (r : Fin l → X) (i : Fin l) => (r i : Link ℤ)) := by
    intro r r' h
    funext i
    exact Subtype.ext (congrFun h i)
  have hsupp : Function.support f ⊆ Set.range (fun (r : Fin l → X) (i : Fin l) => (r i : Link ℤ)) := by
    intro es hes
    by_cases h : ∀ i, es i ∈ X
    · exact ⟨fun i => ⟨es i, h i⟩, rfl⟩
    · exfalso
      apply hes
      simp only [hf, YMFlow.Lib.Taylor.derivForm_of_not_mem G X l es h, gaussTerm_zero]
  rw [← hinj.tsum_eq hsupp, tsum_fintype]
  have hterm : ∀ r : Fin l → X, f (fun i => (r i : Link ℤ)) =
      ∫ y, derivX G X 1 l (fun i => Pi.single (r i) (Yhat X y (r i)))
        ∂(multivariateGaussian 0 (covX Γ X)) := by
    intro r
    simp only [hf]
    rw [gaussTerm_eq_int hM hS hl r (hG l _)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    rw [YMFlow.Lib.Taylor.derivForm_apply_mem G X l _ (fun i => (r i).2)]
  simp_rw [hterm]
  rw [← integral_finsetSum _ fun r _ => ?_]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    have e1 : (fun _ : Fin l => Yhat X y) = fun _ : Fin l => ∑ e : X, Pi.single e (Yhat X y e) := by
      funext i
      exact (Finset.univ_sum_single (Yhat X y)).symm
    rw [e1, ContinuousMultilinearMap.map_sum]
  · have := integrable_cmm hM hS r (derivForm G X l (fun i => (r i : Link ℤ)))
    refine this.congr (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    rw [YMFlow.Lib.Taylor.derivForm_apply_mem G X l _ (fun i => (r i).2)]

end YMFlow.Lib.Gaussian
end
end

section

noncomputable section

namespace YMFlow.Lib.Gaussian

open YMFlow MeasureTheory ProbabilityTheory

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J]

/-- The linear form `y ↦ Σ_j c(j) y(π(j))`. -/
def lf (c : J → ℝ) (π : J → ι) (y : EuclideanSpace ℝ ι) : ℝ := ∑ j, c j * y (π j)

/-- The covariance `Σ_{j,j'} c(j) c'(j') S(π j, π' j')` of two linear forms. -/
def bil (S : Matrix ι ι ℝ) (c : J → ℝ) (π : J → ι) (c' : J → ℝ) (π' : J → ι) : ℝ :=
  ∑ j, ∑ j', c j * c' j' * S (π j) (π' j')

theorem integrable_coord2 (hM : _root_.YMFlow.Facts.Gauss.MomentStmt) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (i j : ι) :
    Integrable (fun y : EuclideanSpace ℝ ι => y i * y j) (multivariateGaussian 0 S) := by
  have := integrable_prod_coord hM hS (Finset.univ : Finset (Fin 2)) ![i, j]
  simpa [Fin.prod_univ_two] using this

omit [Fintype ι] [DecidableEq ι] in
theorem lf_mul_lf (c c' : J → ℝ) (π π' : J → ι) (y : EuclideanSpace ℝ ι) :
    lf c π y * lf c' π' y = ∑ a, ∑ b, (c a * c' b) * (y (π a) * y (π' b)) := by
  unfold lf
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

theorem integrable_lf2 (hM : _root_.YMFlow.Facts.Gauss.MomentStmt) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (c c' : J → ℝ) (π π' : J → ι) :
    Integrable (fun y => lf c π y * lf c' π' y) (multivariateGaussian 0 S) := by
  simp_rw [lf_mul_lf]
  exact integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
    (integrable_coord2 hM hS _ _).const_mul _

theorem integral_lf2 (hM : _root_.YMFlow.Facts.Gauss.MomentStmt) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (c c' : J → ℝ) (π π' : J → ι) :
    ∫ y, lf c π y * lf c' π' y ∂(multivariateGaussian 0 S) = bil S c π c' π' := by
  simp_rw [lf_mul_lf]
  have hi1 : ∀ a, Integrable (fun y : EuclideanSpace ℝ ι => ∑ b, (c a * c' b) * (y (π a) * y (π' b)))
      (multivariateGaussian 0 S) := fun a =>
    integrable_finsetSum _ fun b _ => (integrable_coord2 hM hS _ _).const_mul _
  rw [integral_finsetSum _ fun a _ => hi1 a]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => (integrable_coord2 hM hS _ _).const_mul _]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_const_mul, integral_coord_mul hS]

end YMFlow.Lib.Gaussian
end
end

section

noncomputable section

open NormedSpace
open scoped Matrix.Norms.Frobenius

namespace YMFlow.Lib.Gaussian

open YMFlow

variable {N : ℕ}

/-- The values of a field on the links of `X` at the four links of `p` (zero off `X`). -/
def Tx (p : Plaq ℤ) (X : Finset (Link ℤ)) : (X → Lie N) →L[ℝ] (Fin 4 → Lie N) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a k => extendZero X a (p.links k)
      map_add' := fun a b => by
        funext k
        simp only [extendZero, Pi.add_apply]
        split_ifs <;> simp
      map_smul' := fun c a => by
        funext k
        simp only [extendZero, Pi.smul_apply, RingHom.id_apply]
        split_ifs <;> simp }

theorem Tx_apply (p : Plaq ℤ) (X : Finset (Link ℤ)) (a : X → Lie N) (k : Fin 4) :
    Tx p X a k = extendZero X a (p.links k) := rfl

theorem chart_wil (p : Plaq ℤ) (X : Finset (Link ℤ)) (U : Field ℤ (SU N)) (a : X → Lie N) :
    chart (wilsonCoverTerm (N := N) p) X U a = YMFlow.Lib.OneStep.Psi N (Tx p X a, YMFlow.Lib.OneStep.mU p U) := by
  unfold chart wilsonCoverTerm rho YMFlow.Lib.OneStep.Psi
  rw [YMFlow.Lib.Taylor.hol_mat]
  simp only [YMFlow.Lib.OneStep.mU, YMFlow.Lib.SUChart.iota_apply, YMFlow.Lib.OneStep.trRe_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Tx_apply]

theorem chart_wil_eq (p : Plaq ℤ) (X : Finset (Link ℤ)) (U : Field ℤ (SU N)) :
    chart (wilsonCoverTerm (N := N) p) X U =
      (fun z => YMFlow.Lib.OneStep.Psi N (((0 : Fin 4 → Lie N), YMFlow.Lib.OneStep.mU p U) + z)) ∘
        (ContinuousLinearMap.inl ℝ (Fin 4 → Lie N) (Fin 4 → YMFlow.Lib.SUChart.Mat N)).comp (Tx p X) := by
  funext a
  rw [chart_wil]
  simp

theorem contDiff_chart_wil (p : Plaq ℤ) (X : Finset (Link ℤ)) (U : Field ℤ (SU N)) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (chart (wilsonCoverTerm (N := N) p) X U) := by
  rw [chart_wil_eq]
  exact (YMFlow.Lib.OneStep.contDiff_Psi.comp (contDiff_const.add contDiff_id)).comp
    ((ContinuousLinearMap.inl ℝ (Fin 4 → Lie N) (Fin 4 → YMFlow.Lib.SUChart.Mat N)).comp (Tx p X)).contDiff

end YMFlow.Lib.Gaussian
end
end

section

noncomputable section

open NormedSpace
open scoped Matrix.Norms.Frobenius

namespace YMFlow.Lib.Gaussian

open YMFlow

variable {N : ℕ}

theorem chart_wil_one (p : Plaq ℤ) (X : Finset (Link ℤ)) :
    chart (wilsonCoverTerm (N := N) p) X 1 = (YMFlow.Lib.OneStep.GG N) ∘ ⇑(Tx p X) := by
  funext a
  rw [chart_wil, YMFlow.Lib.OneStep.mU_one]
  rfl

/-- The iterated derivative on the diagonal is the derivative along the line. -/
theorem iFD_line {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : E → ℝ)
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (n : ℕ) (v : E) :
    iteratedFDeriv ℝ n g 0 (fun _ => v) = iteratedDeriv n (fun t : ℝ => g (t • v)) 0 := by
  have key := ContinuousLinearMap.iteratedFDeriv_comp_right
    (ContinuousLinearMap.toSpanSingleton ℝ v) hg (0 : ℝ) (i := n)
    (by exact_mod_cast le_top)
  rw [iteratedDeriv_eq_iteratedFDeriv]
  have : (fun t : ℝ => g (t • v)) = g ∘ ⇑(ContinuousLinearMap.toSpanSingleton ℝ v) := by
    funext t; simp [ContinuousLinearMap.toSpanSingleton_apply]
  rw [this, key]
  simp [ContinuousLinearMap.toSpanSingleton_apply]

theorem contDiff_chart_one (p : Plaq ℤ) (X : Finset (Link ℤ)) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (chart (wilsonCoverTerm (N := N) p) X 1) :=
  contDiff_chart_wil p X 1

/-- `D²φ(0)[v,v] = |Sv(Tv)|²`. -/
theorem iFD_two_diag (p : Plaq ℤ) (X : Finset (Link ℤ)) (v : X → Lie N) :
    iteratedFDeriv ℝ 2 (chart (wilsonCoverTerm (N := N) p) X 1) 0 (fun _ => v) =
      inner ℝ (YMFlow.Lib.OneStep.Sv (Tx p X v)) (YMFlow.Lib.OneStep.Sv (Tx p X v)) := by
  rw [iFD_line _ (contDiff_chart_one p X), chart_wil_one]
  have e : (fun t : ℝ => ((YMFlow.Lib.OneStep.GG N) ∘ ⇑(Tx p X)) (t • v)) = fun t : ℝ => YMFlow.Lib.OneStep.Psi N (t • Tx p X v, YMFlow.Lib.OneStep.m1 N) := by
    funext t
    simp only [Function.comp_apply, map_smul]
    rfl
  rw [e]
  exact YMFlow.Lib.OneStep.iteratedDeriv_Psi_line _

end YMFlow.Lib.Gaussian
end
end

section

noncomputable section

namespace YMFlow.Lib.Gaussian

open YMFlow

variable {N : ℕ}

theorem dependsOn_wil (p : Plaq ℤ) (X : Finset (Link ℤ)) (h : ∀ s, p.links s ∈ X) :
    DependsOn (wilsonCoverTerm (N := N) p) (X : Set (Link ℤ)) := by
  intro U U' hU
  have hk : ∀ k, U (p.links k) = U' (p.links k) := fun k => hU _ (Finset.mem_coe.2 (h k))
  unfold wilsonCoverTerm hol
  have h0 := hk 0
  have h1 := hk 1
  have h2 := hk 2
  have h3 := hk 3
  simp only [Plaq.links, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
  rw [h0, h1, h2, h3]

theorem isCk_wil (p : Plaq ℤ) (X : Finset (Link ℤ)) :
    IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) (wilsonCoverTerm (N := N) p) X := fun U =>
  (contDiff_chart_wil p X U).contDiffAt

end YMFlow.Lib.Gaussian
end
end

section

noncomputable section

namespace YMFlow.Lib.Gaussian

open YMFlow MeasureTheory ProbabilityTheory

variable {N : ℕ}

/-- The coordinates `(p_s, a)` of the four links of `p`. -/
def piP (X : Finset (Link ℤ)) (p : Plaq ℤ) (hp : ∀ s, p.links s ∈ X) (a : LieIdx N) :
    Fin 4 → X × LieIdx N := fun s => (⟨p.links s, hp s⟩, a)

theorem inner_Sv (X : Finset (Link ℤ)) (p : Plaq ℤ) (hp : ∀ s, p.links s ∈ X)
    (y : EuclideanSpace ℝ (X × LieIdx N)) (a : LieIdx N) :
    inner ℝ (lieBasis N a) (YMFlow.Lib.OneStep.Sv (Tx p X (Yhat X y))) = lf plaqSign (piP X p hp a) y := by
  have hk : ∀ k, Tx p X (Yhat X y) k = ∑ b, y (⟨p.links k, hp k⟩, b) • lieBasis N b := fun k => by
    rw [Tx_apply]
    simp only [extendZero, dif_pos (hp k), Yhat]
  have hb : ∀ k, inner ℝ (lieBasis N a) (Tx p X (Yhat X y) k) = y (⟨p.links k, hp k⟩, a) := fun k => by
    rw [hk]
    exact (lieBasis N).orthonormal.inner_right_fintype _ a
  unfold YMFlow.Lib.OneStep.Sv lf
  rw [inner_add_right, inner_add_right, inner_add_right, inner_neg_right, inner_neg_right,
    hb, hb, hb, hb, Fin.sum_univ_four]
  simp only [plaqSign, piP, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem inner_Sv_self (X : Finset (Link ℤ)) (p : Plaq ℤ) (hp : ∀ s, p.links s ∈ X)
    (y : EuclideanSpace ℝ (X × LieIdx N)) :
    inner ℝ (YMFlow.Lib.OneStep.Sv (Tx p X (Yhat X y))) (YMFlow.Lib.OneStep.Sv (Tx p X (Yhat X y))) =
      ∑ a, lf plaqSign (piP X p hp a) y * lf plaqSign (piP X p hp a) y := by
  rw [real_inner_self_eq_norm_sq, ← (lieBasis N).sum_sq_inner_right]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [inner_Sv X p hp y a, sq]

theorem bil_piP (Γ : Kern) (X : Finset (Link ℤ)) (p q : Plaq ℤ) (hp : ∀ s, p.links s ∈ X)
    (hq : ∀ s, q.links s ∈ X) (a b : LieIdx N) :
    bil (covX Γ X) plaqSign (piP X p hp a) plaqSign (piP X q hq b) =
      if a = b then curlCov Γ p q else 0 := by
  unfold bil covX piP curlCov
  by_cases h : a = b
  · simp [h]
  · simp [h]

theorem lead2 (hM : _root_.YMFlow.Facts.Gauss.MomentStmt) {Γ : Kern} {X : Finset (Link ℤ)}
    (hS : (covX (N := N) Γ X).PosSemidef) (p : Plaq ℤ) (hp : ∀ s, p.links s ∈ X) :
    ∫ y, inner ℝ (YMFlow.Lib.OneStep.Sv (Tx p X (Yhat (N := N) X y))) (YMFlow.Lib.OneStep.Sv (Tx p X (Yhat (N := N) X y)))
        ∂(multivariateGaussian 0 (covX Γ X)) =
      (Fintype.card (LieIdx N) : ℝ) * curlCov Γ p p := by
  simp_rw [inner_Sv_self X p hp]
  rw [integral_finsetSum _ fun a _ => integrable_lf2 hM hS _ _ _ _]
  simp_rw [integral_lf2 hM hS, bil_piP, if_true]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The leading term of order two of a plaquette function. -/
theorem formGauss_two (hM : _root_.YMFlow.Facts.Gauss.MomentStmt) {Γ : Kern}
    {X : Finset (Link ℤ)} (hS : (covX (N := N) Γ X).PosSemidef)
    (hG : ∀ (l : ℕ) (es : Fin l → Link ℤ), (covMat (N := N) Γ es).PosSemidef)
    (p : Plaq ℤ) (hp : ∀ s, p.links s ∈ X) :
    formGaussExp (derivForm (wilsonCoverTerm (N := N) p) X 2) 0 Γ =
      (Fintype.card (LieIdx N) : ℝ) * curlCov Γ p p := by
  rw [formGaussExp_eq_int hM hS hG _ (Or.inl rfl), ← lead2 hM hS p hp]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  exact iFD_two_diag p X (Yhat X y)

end YMFlow.Lib.Gaussian
end
end
