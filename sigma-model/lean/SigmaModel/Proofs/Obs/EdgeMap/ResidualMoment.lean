module

public import SigmaModel.Proofs.Obs.EdgeMap.LiftMoments
public import SigmaModel.Proofs.Obs.EdgeMap.PathMoments
public import SigmaModel.Proofs.Obs.EdgeMap.Translations
public import SigmaModel.Proofs.Obs.EdgeMap.ResidualEstimates

/-! The first moment of the residual vanishes, L965–L973, L6715–L6727. -/

public section

open scoped Matrix

namespace SigmaModel.ObsEdgeMap

variable {A : ℕ → ℝ} {F : FormClass} {c B : ℝ}

theorem liftGradProfile_translate (β : EdgeCoef) (x y : Lattice) (i : Fin 2) :
    kerMul (edgeKer β) (gradKer unitStep) (x,i) y = liftGradProfile β i (x-y) := by
  have h := kerMul_covariant (edgeKer β) (gradKer unitStep)
    (edgeShift y) (edgeShift y) (Equiv.addRight y)
    (edgeKer_translate β y) (fun e z => grad_translate y e z) (x-y,i) 0
  change kerMul (edgeKer β) (gradKer unitStep) (x-y+y,i) (0+y) = _ at h
  simpa only [sub_add_cancel,zero_add,liftGradProfile] using h

theorem Input.fine_moment (H : Input A F c B) (hc : 0 < c)
    (hP : Summable (fun y => |H.g.pred H.C y 0|))
    (hPm : Summable (fun y : Lattice => |(y 0 : ℝ)*H.g.pred H.C y 0|)) :
    (∑' x : Lattice, (x 0 : ℝ)*H.fine (x,1) 0) = 0 := by
  have hm := liftGradProfile_moments hc H.lift 1
  have he (x : Lattice) : H.fine (x,1) 0 =
      ∑' y, liftGradProfile H.β 1 (x-y)*H.g.pred H.C y 0 := by
    rw [H.fine_assoc hc.le]
    change (∑' y, kerMul (edgeKer H.β) (gradKer unitStep) (x,1) y * _) = _
    simp_rw [liftGradProfile_translate]
  simp_rw [he]
  have h := shifted_moment_product (fun _ : Lattice => liftGradProfile H.β 1)
    (fun y => H.g.pred H.C y 0) id 0
    (fun _ => ⟨hm.1,le_rfl⟩) (fun _ => ⟨(hm.2.2 0).1,le_rfl⟩) hP hPm
  simp only [id_eq] at h
  rw [h]
  simp [hm.2.1, (hm.2.2 0).2]

/-- Each output profile has zero mass; its moment in the first fine
coordinate is the negative of the corresponding matrix entry. -/
theorem Input.coarse_moments (H : Input A F c B) (hc : 0 < c) (i : Fin 2) :
    Summable (fun y => |H.coarse (y,i) 0|) ∧
    (∑' y, H.coarse (y,i) 0) = 0 ∧
    Summable (fun y : Lattice => |((H.g.mat *ᵥ y) 0 : ℝ)*H.coarse (y,i) 0|) ∧
    (∑' y : Lattice, ((H.g.mat *ᵥ y) 0 : ℝ)*H.coarse (y,i) 0) =
      -(H.g.mat 0 i : ℝ) := by
  have h := liftGradProfile_moments hc H.lift' i
  let f := liftGradProfile H.β' i
  change Summable (fun y => |f y|) ∧ (∑' y, f y) = 0 ∧
    Summable (fun y : Lattice => |((H.g.mat *ᵥ y) 0 : ℝ)*f y|) ∧
    (∑' y : Lattice, ((H.g.mat *ᵥ y) 0 : ℝ)*f y) = _
  have he (y : Lattice) : ((H.g.mat *ᵥ y) 0 : ℝ)*f y =
      (H.g.mat 0 0 : ℝ)*((y 0 : ℝ)*f y) +
      (H.g.mat 0 1 : ℝ)*((y 1 : ℝ)*f y) := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Int.cast_add, Int.cast_mul]
    ring
  have hs (j : Fin 2) : Summable (fun y => (H.g.mat 0 j : ℝ)*((y j : ℝ)*f y)) := by
    have hs' : Summable (fun y : Lattice => (y j : ℝ)*f y) := by
      apply Summable.of_norm
      exact (h.2.2 j).1
    exact hs'.mul_left _
  refine ⟨h.1,h.2.1,?_,?_⟩
  · simp_rw [he, ← Real.norm_eq_abs]
    exact ((hs 0).add (hs 1)).norm
  · simp_rw [he]
    rw [(hs 0).tsum_add (hs 1), tsum_mul_left, tsum_mul_left]
    have h0 : (∑' y : Lattice, (y 0 : ℝ)*f y) = -(if i=0 then 1 else 0) :=
      (h.2.2 0).2
    have h1 : (∑' y : Lattice, (y 1 : ℝ)*f y) = -(if i=1 then 1 else 0) :=
      (h.2.2 1).2
    rw [h0,h1]
    fin_cases i <;> norm_num

theorem Input.pre_coarse_moment (H : Input A F c B) (hc : 0 < c) :
    (∑' x : Lattice, (x 0 : ℝ)*kerMul (preMap H.g) H.coarse (x,1) 0) = 0 := by
  let k (i : Fin 2) (x : Lattice) := preMap H.g (x,1) (0,i)
  let v (e : EdgeOf Lattice) := H.coarse e 0
  have hk (i : Fin 2) := coarse_column_moments H.grid.lawful
    (a := 1) (M := Real.exp 13 * max 1 (A 2) / H.g.side) zero_lt_one (by positivity)
    (k i) 0 (fun x => by
      simpa [k, latticeDiff] using preMap_exp_bound H.grid (a := 1)
        zero_le_one [] (by simp) x 1 (0,i))
  have hv (i : Fin 2) := H.coarse_moments hc i
  let e := Equiv.prodComm (Fin 2) Lattice
  have hvs : Summable (fun f => |v f|) :=
    e.summable_iff.mp (summable_finite_sections _ (fun i => (hv i).1))
  have hvm : Summable (fun f : EdgeOf Lattice => |((H.g.mat *ᵥ f.1) 0 : ℝ)*v f|) :=
    e.summable_iff.mp (summable_finite_sections _ (fun i => (hv i).2.2.1))
  have he (x : Lattice) (f : EdgeOf Lattice) :
      preMap H.g (x,1) f = k f.2 (x-H.g.mat *ᵥ f.1) := by
    have h := preMap_translate H.g (x-H.g.mat *ᵥ f.1,1) (0,f.2) f.1
    simpa only [sub_add_cancel, zero_add, k, Prod.eta] using h
  simp only [kerMul, he]
  rw [tagged_shifted_moment k v (fun y => H.g.mat *ᵥ y) 0
    (fun i => (hk i).1) (fun i => (hk i).2 0) hvs hvm]
  have hm (i : Fin 2) : (∑' x, k i x) = (H.g.mat 1 i : ℝ) :=
    preMap_vertical_mass H.grid i
  have hz (i : Fin 2) : (∑' y, v (y,i)) = 0 := (hv i).2.1
  have hw (i : Fin 2) : (∑' y : Lattice, ((H.g.mat *ᵥ y) 0 : ℝ)*v (y,i)) =
      -(H.g.mat 0 i : ℝ) := (hv i).2.2.2
  simp only [hm,hz,mul_zero,zero_add]
  change (∑ i : Fin 2, (H.g.mat 1 i : ℝ)*
    (∑' Y : Lattice, ((H.g.mat *ᵥ Y) 0 : ℝ)*v (Y,i))) = 0
  rw [Fin.sum_univ_two, hw 0, hw 1]
  change (H.g.im : ℝ) * -(H.g.re : ℝ) + (H.g.re : ℝ) * -((-H.g.im : ℤ) : ℝ) = 0
  push_cast
  ring

end SigmaModel.ObsEdgeMap
