module

public import SigmaModel.Proofs.Exp.FarPrediction.FullRows
public import SigmaModel.Statements.Exp.Prediction
import SigmaModel.Proofs.Obs.TorusStep.TorusStep
import SigmaModel.Proofs.Obs.Energy.PrecisionSupport
import SigmaModel.Proofs.Drift.Schur.CovarianceStructure
import SigmaModel.Proofs.Lift.FlatScore.BlockMean
import SigmaModel.Proofs.Exp.CentreMean.Kernels

/-! Absolute convergence and the exact folded isometry for `FarPrediction` (L1386–L1393). -/

public section

namespace SigmaModel.FarPrediction

open ObsFold ObsTorus
open scoped Matrix

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (T : Periods G) (T' : Periods G') (g : StepGrid)

theorem avg_abs_torus {A : ℕ → ℝ} (hg : g.IsRegular A) (hc : T.IsCoarse g T') :
    AbsBound (foldKernel T'.lift T.proj g.avg) := by
  let N := max 1 (Fintype.card g.block : ℝ)
  exact AbsBound.of_weighted (a := 0) le_rfl (fun _ _ => ObsEnergy.dist_nonneg T _ _)
    (ObsEnergy.avg_bound hg hc (a := 0) (N := N) le_rfl (le_max_left _ _) (le_max_right _ _))

theorem avg_parent_act {A : ℕ → ℝ} (hg : g.IsRegular A) (hc : T.IsCoarse g T')
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : G' → E) :
    act (foldKernel T'.lift T.proj g.avg) (fun x => v (T.blockOf g T' x)) = v := by
  classical
  funext Y
  let e := ObsEnergy.blockSiteEquiv hg.lawful hc
  let S := Finset.univ.image (fun k : g.block => e (Y, k))
  simp only [act]
  rw [tsum_eq_sum (s := S)]
  · have hinj : Function.Injective (fun k : g.block => e (Y,k)) :=
      fun i j h => (Prod.mk.inj (e.injective h)).2
    rw [Finset.sum_image hinj.injOn]
    have he (k : g.block) :
        T.blockOf g T' (e (Y, k)) = Y := by
      rw [ObsEnergy.blockSiteEquiv_apply]
      exact LiftFlatScore.blockOf_siteOf hg.lawful T T' hc Y k.property
    have hweight (k : g.block) : foldKernel T'.lift T.proj g.avg Y (e (Y,k)) =
        g.weight k := by
      dsimp only [e]
      rw [ObsEnergy.avg_at_site hg.lawful hc, ite_eq_left rfl]
    simp only [hweight, he, ← Finset.sum_smul, ObsEnergy.grid_weight_sum hg, one_smul]
  · intro x hx
    obtain ⟨⟨Z, k⟩, rfl⟩ := e.surjective x
    rw [ObsEnergy.avg_at_site hg.lawful hc]
    have hn : Z ≠ Y := by
      rintro rfl
      exact hx (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
    simp [hn]

structure FoldedAlgebra (O : StepOps G G') (c₀ : ℝ) (T : Periods G) (T' : Periods G') : Prop where
  exactStep : O.IsExact T.step T'.step c₀
  root : AbsBound O.root
  root' : AbsBound O.root'
  M : AbsBound (fun ρ r => O.isoM (Sum.inl ρ) r)
  M' : AbsBound (fun Y r => O.isoM (Sum.inr Y) r)
  pred : AbsBound O.pred
  avg : AbsBound O.avg

theorem folded_algebra {Cl : StepClass} (hCl : Cl.IsValid)
    {O : StepOps Lattice Lattice} {κ : Lattice → ℝ} {C : Lattice → Lattice → ℝ}
    {ε ε' : EdgeCoef} (hO : O.IsRegularStep g Cl.A Cl.F Cl.c₀ Cl.c Cl.B κ C ε ε')
    (hc : T.IsCoarse g T') : FoldedAlgebra (O.fold T T') Cl.c₀ T T' := by
  obtain ⟨a, K, ha, hcov⟩ := hO.cov.decay
  have htrans := DriftSchur.covariance_translate hO.grid.lawful
    (precision_abs hO.grid hO.form) hO.cov
  obtain ⟨hex, hc', hroot, hroot', hM, hM', _⟩ :=
    TorusStep.proof O g Cl.c₀ Cl.c Cl.B a K G G' T T' hCl.c_pos ha
      hO.grid.lawful hO.step.2.2.1 hO.exact hO.bounded hO.covariant
      ⟨C, ε, ε', hO.step, hcov, fun x y Z => htrans Z x y⟩ hc
  have hQ : AbsBound (O.fold T T').avg := by
    change AbsBound (foldKernel T'.lift T.proj O.avg)
    rw [hO.step.2.2.1]
    exact avg_abs_torus T T' g hO.grid hc
  have hC := AbsBound.of_weighted ha.le (fun _ _ => ObsEnergy.dist_nonneg T _ _) hc'
  have hP : AbsBound (O.fold T T').pred := by
    rw [hex.pred_eq]
    exact (hC.mul hQ.transpose).2
  refine ⟨hex, AbsBound.of_weighted hCl.c_pos.le (fun _ _ => ObsEnergy.dist_nonneg T _ _) hroot,
    AbsBound.of_weighted hCl.c_pos.le (fun _ _ => ObsEnergy.dist_nonneg T' _ _) hroot',
    ?_, AbsBound.of_weighted hCl.c_pos.le (fun _ _ => ObsEnergy.dist_nonneg T' _ _) hM',
    hP, hQ⟩
  apply AbsBound.of_weighted hCl.c_pos.le _ hM
  intro x y
  exact div_nonneg (ObsEnergy.dist_nonneg T _ _) (Nat.cast_nonneg _)

private theorem fold_edge_abs {A : EdgeOf Lattice → EdgeOf Lattice → ℝ}
    (hA : AbsBound A)
    (hInv : ∀ (a : Lattice) e f, A (a + e.1,e.2) (a + f.1,f.2) = A e f) :
    AbsBound (foldKernel (fun e : EdgeOf G => (T.lift e.1,e.2))
      (fun e : EdgeOf Lattice => (T.proj e.1,e.2)) A) := by
  let P := (coarseSites T).rightTag (Fin 2)
  obtain ⟨r,c,hr,hc,h⟩ := hA
  refine ⟨r,c,hr,hc, ?_⟩
  change KernelLe (fun _ _ => 0) 0 (P.fold P A) r c
  apply P.fold_bound P (d' := fun _ _ => 0) (by norm_num : (0 : ℝ) ≤ 0) _ (fun _ _ => le_rfl) h
  intro a e f
  change A (a.val + e.1,e.2) (a.val + f.1,f.2) = A e f
  exact hInv a.val e f

private theorem abs_cut {I J : Type} {A : I → J → ℝ} (hA : AbsBound A)
    (keep : I → J → Prop) [DecidableRel keep] :
    AbsBound (fun i j => if keep i j then A i j else 0) := by
  obtain ⟨r,c,hr,hc,h⟩ := hA
  have he (i : I) (j : J) : ‖if keep i j then A i j else 0‖ ≤ ‖A i j‖ := by
    split_ifs <;> simp
  simp only [Bg.KernelBound, zero_mul, Real.exp_zero, one_mul] at h
  refine ⟨r,c,hr,hc, ?_⟩
  simp only [Bg.KernelBound, zero_mul, Real.exp_zero, one_mul]
  exact ⟨fun i => ⟨(h.1 i).1.of_nonneg_of_le (fun _ => norm_nonneg _) (he i),
    ((h.1 i).1.of_nonneg_of_le (fun _ => norm_nonneg _) (he i)).tsum_le_tsum
      (he i) (h.1 i).1 |>.trans (h.1 i).2⟩,
    fun j => ⟨(h.2 j).1.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => he i j),
      ((h.2 j).1.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => he i j)).tsum_le_tsum
        (fun i => he i j) (h.2 j).1 |>.trans (h.2 j).2⟩⟩

theorem cut_root_abs {O : StepOps Lattice Lattice} {ε : EdgeCoef}
    (he : O.root = edgeKer ε) (hA : AbsBound O.root) (s : ℝ) :
    AbsBound ((O.cut g s).fold T T').root := by
  classical
  have h := abs_cut hA (fun e f => placeDist (edgePlace e) (edgePlace f) ≤ s)
  apply fold_edge_abs T h
  intro a e f
  have hp (e : EdgeOf Lattice) : edgePlace (a + e.1,e.2) = 2 • a + edgePlace e := by
    ext i
    simp [edgePlace, two_mul]
    ring
  simp only [hp, placeDist, add_sub_add_left_eq_sub, he, edgeKer,
    add_sub_add_left_eq_sub]

end SigmaModel.FarPrediction
