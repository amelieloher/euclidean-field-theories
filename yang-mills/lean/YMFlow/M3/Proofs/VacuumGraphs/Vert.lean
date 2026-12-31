module

public import YMFlow.M3.Proofs.VacuumGraphs.KProj
public import YMFlow.M3.Proofs.VacuumGraphs.Coords
public import YMFlow.M3.Proofs.VacuumGraphs.LapSetup
public import YMFlow.Lib.Taylor.Taylor03
public import YMFlow.Lib.Poly.PJ3

/-!
# Taylor coefficients along `Π_𝔨 j`

For `F` smooth at `0` and the free coordinates `y`, `(d!)⁻¹ D^d(F ∘ Π_𝔨 j)(0)[y,…,y]` is
`(d!)⁻¹ Σ_{is} ∂^d F(0)[is] Π_t (L y)_{is t}` with `L = Π_𝔨 j` (`lMat`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.VacuumGraphs

open YMFlow.Lib.Haar (crdE)
open YMFlow.Lib.Laplace (lMat lfld)

open YMFlow Filter Topology Set Matrix
open scoped Classical

variable {N : ℕ} {L : ℕ+} {b : ℕ} {TT : Type}

/-- `Π_𝔨 j` on the Euclidean free coordinates. -/
def lE (b : ℕ) (tg : GaugeTarget (Torus L) N TT) (G : GaugeKernels (Torus L) N TT) (U : Field (Torus L) (SU N)) :
    EuclideanSpace ℝ (FreeLinkT b L N) →L[ℝ] Field (Torus L) (Lie N) :=
  (LinearMap.toContinuousLinearMap (lfld b tg G U)).comp
    (EuclideanSpace.equiv (FreeLinkT b L N) ℝ).toContinuousLinearMap

theorem lE_apply (tg : GaugeTarget (Torus L) N TT) (G : GaugeKernels (Torus L) N TT) (U : Field (Torus L) (SU N))
    (y : EuclideanSpace ℝ (FreeLinkT b L N)) : lE b tg G U y = lfld b tg G U y.ofLp := rfl

theorem lfld_eq_sum (tg : GaugeTarget (Torus L) N TT) (G : GaugeKernels (Torus L) N TT)
    (U : Field (Torus L) (SU N)) (y : FreeLinkT b L N → ℝ) :
    lfld b tg G U y = ∑ i, (lMat b tg G U *ᵥ y) i • atLink i.1 (lieBasis N i.2) := by
  conv_lhs => rw [← fB.sum_repr (lfld b tg G U y)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fB_apply]
  congr 1
  have h : fB.repr (lfld b tg G U y) i = crdE (lfld b tg G U y) i := by rw [fB_repr]; rfl
  rw [h]
  simp only [lfld, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, LinearEquiv.apply_symm_apply,
    Matrix.toLin'_apply]

/-- `D^d F(0)` at the basis directions is `dirDeriv`. -/
theorem iteratedFDeriv_atLink {d : ℕ} (F : Field (Torus L) (Lie N) → ℝ) (hF : ContDiffAt ℝ d F 0)
    (es : Fin d → Link (Torus L)) (Xs : Fin d → Lie N) :
    iteratedFDeriv ℝ d F 0 (fun i => atLink (es i) (Xs i)) = dirDeriv F 0 es Xs := by
  have h := YMFlow.Lib.Taylor.dirDeriv_comp_aff F (ContinuousLinearMap.id ℝ _) 0 0 es Xs
    (by simpa using hF)
  simp only [ContinuousLinearMap.id_apply, add_zero, zero_add] at h
  exact h.symm

/-- **The Taylor coefficients of `F ∘ Π_𝔨 j`.** -/
theorem tcoef_comp_lE (tg : GaugeTarget (Torus L) N TT) (G : GaugeKernels (Torus L) N TT)
    (U : Field (Torus L) (SU N)) (F : Field (Torus L) (Lie N) → ℝ) {d : ℕ} (hF : ContDiffAt ℝ d F 0)
    (y : EuclideanSpace ℝ (FreeLinkT b L N)) :
    tcoef (F ∘ lE b tg G U) d y = (d.factorial : ℝ)⁻¹ * ∑ is : Fin d → FLabT L N,
      dirDeriv F 0 (fun r => (is r).1) (fun r => lieBasis N (is r).2) *
        ∏ t, (lMat b tg G U *ᵥ y.ofLp) (is t) := by
  unfold tcoef
  congr 1
  have hF' : ContDiffAt ℝ d F (lE b tg G U 0) := by rw [map_zero]; exact hF
  rw [YMFlow.Lib.Poly.iteratedFDeriv_comp_clm_at (lE b tg G U) hF',
    ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero, lE_apply, lfld_eq_sum]
  rw [ContinuousMultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun is _ => ?_
  rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul, iteratedFDeriv_atLink F hF, mul_comm]

end YMFlow.M3.Proofs.VacuumGraphs
