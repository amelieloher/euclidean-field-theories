module

public import YMFlow.M1.Defs.Common
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import YMFlow.Lib.Misc.Misc11
public import YMFlow.Lib.SUChart.SUChart06
import YMFlow.Lib.Torus.Torus11

/-!
# The chart of a term of a torus sum (Statement 5.6)

For a function `f` of the links of `Y ⊂ ℤ⁴`, the term `U ↦ f(θ_x per U)` of `torusSum`, in the chart of
the torus links `torusImage x Y` at `U`, is the chart of `f` at `θ_x per U` composed with the
coordinate map `Ψ`, which does not increase the maximum norm (`chart_term`). Hence smoothness and the
norms of the derivatives pass from `f` to the term (`norm_iteratedFDeriv_comp_clm_le`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Rows

variable {N : ℕ} {L : ℕ+}

theorem tauL_mem (x : Pt (Torus L)) {Y : Finset (Link ℤ)} {e : Link ℤ} (he : e ∈ Y) :
    Lib.SUChart.tau L x e ∈ torusImage x Y :=
  Finset.mem_image.2 ⟨e, he, by simp [Lib.SUChart.tau, projLink, Lib.Misc.proj_add, Lib.Torus.proj_liftPt]⟩

/-- The coordinates `b ↦ (b_{τ(e)})_{e ∈ Y}`. -/
def Psi (x : Pt (Torus L)) (Y : Finset (Link ℤ)) :
    (torusImage x Y → Lie N) →L[ℝ] (Y → Lie N) :=
  ContinuousLinearMap.pi fun e : Y =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : torusImage x Y => Lie N)
      ⟨Lib.SUChart.tau L x e, tauL_mem x e.2⟩

theorem Psi_apply (x : Pt (Torus L)) (Y : Finset (Link ℤ)) (b : torusImage x Y → Lie N) (e : Y) :
    Psi x Y b e = b ⟨Lib.SUChart.tau L x e, tauL_mem x e.2⟩ := rfl

theorem norm_Psi_le (x : Pt (Torus L)) (Y : Finset (Link ℤ)) :
    ‖(Psi x Y : (torusImage x Y → Lie N) →L[ℝ] (Y → Lie N))‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun b => ?_
  rw [one_mul]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun e => ?_
  rw [Psi_apply]
  exact norm_le_pi_norm b _

theorem chart_term (f : Field ℤ (SU N) → ℝ) (Y : Finset (Link ℤ))
    (hdep : DependsOn f (Y : Set (Link ℤ))) (x : Pt (Torus L)) (U : Field (Torus L) (SU N)) :
    chart (torusTerm f x) (torusImage x Y) U =
      chart f Y (translate (liftPt x) (periodic L U)) ∘ Psi x Y := by
  funext b
  refine hdep _ _ fun e he => ?_
  have he' : e ∈ Y := he
  have hm : projLink L (e.1 + liftPt x, e.2) ∈ torusImage x Y := tauL_mem x he'
  simp only [expMul, extendZero, dif_pos he', translate, periodic, Psi_apply, dif_pos hm]
  rfl

/-- Composition with a linear map of norm at most one does not increase the norm of the derivative. -/
theorem norm_iteratedFDeriv_comp_clm_le {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (g : G →L[ℝ] E) (hg : ‖g‖ ≤ 1) (f : E → ℝ)
    (x : G) (n : ℕ) (hf : ContDiffAt ℝ n f (g x)) :
    ‖iteratedFDeriv ℝ n (f ∘ g) x‖ ≤ ‖iteratedFDeriv ℝ n f (g x)‖ := by
  obtain ⟨u, hu, hou, hxu⟩ := eventually_nhds_iff.1 (hf.eventually (by simp))
  have hon : ContDiffOn ℝ n f u := fun y hy => (hu y hy).contDiffWithinAt
  have hopen : IsOpen (g ⁻¹' u) := hou.preimage g.continuous
  have h1 := g.iteratedFDerivWithin_comp_right hon hou.uniqueDiffOn hopen.uniqueDiffOn
    (x := x) hxu le_rfl
  rw [iteratedFDerivWithin_of_isOpen n hou hxu,
    iteratedFDerivWithin_of_isOpen n hopen (show x ∈ g ⁻¹' u from hxu)] at h1
  · rw [h1]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    have : (∏ _i : Fin n, ‖g‖) ≤ 1 :=
      Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => hg)
    calc _ ≤ ‖iteratedFDeriv ℝ n f (g x)‖ * 1 :=
          mul_le_mul_of_nonneg_left this (norm_nonneg _)
      _ = _ := mul_one _

end YMFlow.M1.Rows
