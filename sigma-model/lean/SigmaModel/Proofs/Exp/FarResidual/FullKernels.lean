module

public import SigmaModel.Proofs.Exp.FarResidual.Cancellation
public import SigmaModel.Defs.Exp.Regular
import SigmaModel.Proofs.Obs.TorusStep.TorusStep
import SigmaModel.Proofs.Obs.TorusStep.Ingredients
import SigmaModel.Proofs.Obs.Energy.PrecisionKernel
import SigmaModel.Proofs.Obs.Fold.NormalEquations

/-!
# The full periodized row identities for FarResidual (L1386–L1393)
-/

public section

namespace SigmaModel.FarResidual

open ObsFold ObsTorus
open scoped Matrix

private theorem abs_scale {I J : Type} {A : I → J → ℝ} (h : AbsBound A) (t : ℝ) :
    AbsBound (fun i j => t * A i j) := by
  obtain ⟨r,c,hr,hc,h⟩ := h
  simp only [Bg.KernelBound, zero_mul, Real.exp_zero, one_mul] at h
  refine ⟨‖t‖ * r, ‖t‖ * c, by positivity, by positivity, ?_, ?_⟩
  · intro i
    simp only [zero_mul, Real.exp_zero, one_mul, norm_mul]
    exact ⟨(h.1 i).1.mul_left _, by
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (h.1 i).2 (norm_nonneg _)⟩
  · intro j
    simp only [zero_mul, Real.exp_zero, one_mul, norm_mul]
    exact ⟨(h.2 j).1.mul_left _, by
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (h.2 j).2 (norm_nonneg _)⟩

private theorem abs_tag {I J K : Type} [Fintype I] {A : I × J → K → ℝ}
    (h : ∀ i, AbsBound (fun j k => A (i,j) k)) : AbsBound A := by
  classical
  choose r c hr hc hB using h
  refine ⟨∑ i, r i, ∑ i, c i, Finset.sum_nonneg (fun i _ => hr i),
    Finset.sum_nonneg (fun i _ => hc i), ?_, ?_⟩
  · rintro ⟨i,j⟩
    exact ⟨((hB i).1 j).1, (((hB i).1 j).2).trans
      (Finset.single_le_sum (fun l _ => hr l) (Finset.mem_univ i))⟩
  · intro k
    let f (p : I × J) := Real.exp (0 * 0) * ‖A p k‖
    have hf : Summable f := (summable_prod_of_nonneg (fun p => by dsimp [f]; positivity)).mpr
      ⟨fun i => ((hB i).2 k).1, Summable.of_finite⟩
    refine ⟨hf, ?_⟩
    change (∑' p, f p) ≤ ∑ i, c i
    rw [hf.tsum_prod, tsum_fintype]
    exact Finset.sum_le_sum fun i _ => ((hB i).2 k).2

theorem grad_abs_on {G : Type} [AddCommGroup G] (T : Periods G) :
    AbsBound (gradKer T.step) :=
  AbsBound.of_weighted (a := 0) le_rfl
    (fun _ _ => ObsEnergy.dist_nonneg T _ _) (ObsEnergy.grad_bound T le_rfl)

theorem row_abs_on {G : Type} [AddCommGroup G] (T : Periods G) (c₀ : ℝ)
    {E : EdgeOf G → EdgeOf G → ℝ} (h : AbsBound E) :
    AbsBound (rowKer T.step c₀ E) := by
  apply abs_tag
  intro i
  by_cases hi : i = 0
  · simpa only [rowKer, hi, ite_true] using abs_scale (grad_abs_on T) (√c₀)
  · simpa only [rowKer, hi, ite_false] using (h.mul (grad_abs_on T)).2

private theorem avg_abs_on {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    {g : StepGrid} {T : Periods G} {T' : Periods G'} (hg : g.IsLawful)
    (hc : T.IsCoarse g T') : AbsBound (foldKernel T'.lift T.proj g.avg) := by
  let P := fineSites T T' hg hc
  let Q := coarseSites T'
  obtain ⟨r,c,hr,hc',hb⟩ := avg_abs_lawful hg
  refine ⟨r,c,hr,hc', Q.fold_bound P (d' := fun _ _ => 0) le_rfl ?_ (fun _ _ => le_rfl) hb⟩
  intro γ Y x
  change g.avg (γ.val + Y) (g.mat *ᵥ γ.val + x) = g.avg Y x
  rw [add_comm γ.val Y, add_comm (g.mat *ᵥ γ.val) x]
  exact avg_translate g γ Y x

structure FullKernelFacts {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (T : Periods G) (T' : Periods G') (O : StepOps G G') (c₀ : ℝ) : Prop where
  exact : O.IsExact T.step T'.step c₀
  root : AbsBound O.root
  root' : AbsBound O.root'
  avg : AbsBound O.avg
  row : AbsBound (Sum.elim (rowKer T.step c₀ O.root) (fun Y x => -O.avg Y x))
  row' : AbsBound (rowKer T'.step c₀ O.root')
  isoM : AbsBound O.isoM
  pred : AbsBound O.pred

theorem full_kernel_facts {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (T : Periods G) (T' : Periods G') {O : StepOps Lattice Lattice} {g : StepGrid}
    {Cl : StepClass} {κ : Lattice → ℝ} {C : Lattice → Lattice → ℝ} {ε ε' : EdgeCoef}
    (hCl : Cl.IsValid) (hO : O.IsRegularStep g Cl.A Cl.F Cl.c₀ Cl.c Cl.B κ C ε ε')
    (hc : T.IsCoarse g T') :
    FullKernelFacts T T' (O.fold T T') Cl.c₀ := by
  obtain ⟨a,K,ha,hCov⟩ := hO.cov.decay
  have hCi (x y Z : Lattice) :
      C (x + g.mat *ᵥ Z) (y + g.mat *ᵥ Z) = C x y :=
    cov_translate hO.grid hO.form hO.cov Z x y
  obtain ⟨hex, hcov, hroot, hroot', hM, hM', _⟩ := TorusStep.proof O g Cl.c₀ Cl.c Cl.B a K
    G G' T T' hCl.c_pos ha hO.grid.lawful hO.step.2.2.1 hO.exact hO.bounded hO.covariant
    ⟨C, ε, ε', hO.step, hCov, hCi⟩ hc
  let U := O.fold T T'
  have hrootA : AbsBound U.root := AbsBound.of_weighted hCl.c_pos.le
    (fun _ _ => ObsEnergy.dist_nonneg T _ _) hroot
  have hrootA' : AbsBound U.root' := AbsBound.of_weighted hCl.c_pos.le
    (fun _ _ => ObsEnergy.dist_nonneg T' _ _) hroot'
  have hAvg : AbsBound U.avg := by
    change AbsBound (foldKernel T'.lift T.proj O.avg)
    rw [hO.step.2.2.1]
    exact avg_abs_on hO.grid.lawful hc
  have hCovA : AbsBound U.cov := AbsBound.of_weighted ha.le
    (fun _ _ => ObsEnergy.dist_nonneg T _ _) hcov
  have hMA : AbsBound U.isoM := abs_sum_rows
    (AbsBound.of_weighted hCl.c_pos.le
      (fun _ _ => div_nonneg (ObsEnergy.dist_nonneg T _ _) (Nat.cast_nonneg _)) hM)
    (AbsBound.of_weighted hCl.c_pos.le (fun _ _ => ObsEnergy.dist_nonneg T' _ _) hM')
  refine ⟨hex, hrootA, hrootA', hAvg, ?_, row_abs_on T' Cl.c₀ hrootA', hMA, ?_⟩
  · apply abs_sum_rows
    · exact row_abs_on T Cl.c₀ hrootA
    · simpa using abs_scale hAvg (-1)
  · rw [show U.pred = kerMul U.cov (kerT U.avg) from hex.pred_eq]
    exact (hCovA.mul hAvg.transpose).2

end SigmaModel.FarResidual
