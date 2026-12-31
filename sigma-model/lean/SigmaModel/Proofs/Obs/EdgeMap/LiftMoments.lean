module

public import SigmaModel.Proofs.Obs.EdgeMap.Moments
public import SigmaModel.Proofs.Obs.EdgeMap.MomentSummable
public import SigmaModel.Proofs.Obs.EdgeMap.GradientMoments

/-! Mass and first moments of a lifted gradient column, L965–L970. -/

@[expose] public section

namespace SigmaModel.ObsEdgeMap

/-- The profile of a component of a lift, with the column held at zero. -/
def liftComponent (β : EdgeCoef) (i j : Fin 2) (x : Lattice) : ℝ := β (-x) i j

/-- Lift component profiles have absolute coordinate moments. -/
theorem component_moments {β : EdgeCoef} {c B : ℝ} (hc : 0 < c)
    (h : β.DistLe 0 c B) (i j : Fin 2) :
    Summable (fun x => |liftComponent β i j x|) ∧
      ∀ m : Fin 2, Summable (fun x => |(x m : ℝ)*liftComponent β i j x|) := by
  have hk := lift_kernel_bound h
  let e (x : Lattice) : EdgeOf Lattice := (-x,j)
  have hi : Function.Injective e := by
    intro x y hxy
    exact neg_injective (congrArg Prod.fst hxy)
  have hs := (hk.1 ((0 : Lattice),i)).1.comp_injective hi
  have hw : Summable (fun x =>
      Real.exp (c*euclNorm x)*|liftComponent β i j x|) := by
    simpa only [Function.comp_def, e, Prod.fst, Prod.snd, zero_sub, neg_neg,
      edgeKer, sub_zero, Real.norm_eq_abs, liftComponent] using hs
  refine ⟨hw.of_nonneg_of_le (fun _ => abs_nonneg _) (fun x => ?_), fun m => ?_⟩
  · exact le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp (by
      exact mul_nonneg hc.le (Real.sqrt_nonneg _)))
  · exact summable_moment_of_weight (liftComponent β i j) euclNorm
      (fun x => (x m : ℝ)) hc zero_le_one (fun _ => Real.sqrt_nonneg _) hw
      (fun x => by simpa only [one_mul] using
        (ObsTorus.coord_abs_le x m).trans (le_add_of_nonneg_left zero_le_one))

/-- The zero-mode normalization controls the mass of each lift component. -/
theorem component_mass {β : EdgeCoef} {κ : Lattice → ℝ} {c B : ℝ}
    (h : β.IsLift κ c B) (i j : Fin 2) :
    (∑' x, liftComponent β i j x) = if i=j then 1 else 0 := by
  unfold liftComponent
  calc
    _ = ∑' x, β x i j := (Equiv.neg Lattice).tsum_eq (fun x => β x i j)
    _ = _ := (h.zero_mode i j).tsum_eq

/-- The lifted gradient column at the origin. -/
noncomputable def liftGradProfile (β : EdgeCoef) (i : Fin 2) (x : Lattice) : ℝ :=
  kerMul (edgeKer β) (gradKer unitStep) (x,i) 0

theorem liftGradProfile_eq (β : EdgeCoef) (i : Fin 2) (x : Lattice) :
    liftGradProfile β i x =
      ∑ j, (liftComponent β i j (x+unitStep j)-liftComponent β i j x) := by
  rw [liftGradProfile, kerMul_grad_right]
  simp only [edgeKer, liftComponent, zero_sub, neg_add]
  apply Finset.sum_congr rfl
  intro j _
  have h : -unitStep j - x = -x + -unitStep j := by abel
  rw [h]

private theorem gradient_summable {f : Lattice → ℝ} (hf : Summable f) (i : Fin 2) :
    Summable (fun x => f (x+unitStep i)-f x) :=
  (hf.comp_injective (Equiv.addRight (unitStep i)).injective).sub hf

private theorem gradient_moment_summable {f : Lattice → ℝ} (hf : Summable f)
    (i j : Fin 2) (hm : Summable (fun x => (x j : ℝ)*f x)) :
    Summable (fun x => (x j : ℝ)*(f (x+unitStep i)-f x)) := by
  let e := Equiv.subRight (unitStep i)
  have he (x : Lattice) : ((e x) j : ℝ)*f (e x+unitStep i) =
      (x j : ℝ)*f x - (unitStep i j : ℝ)*f x := by
    change (((x-unitStep i) j : ℤ) : ℝ)*f (x-unitStep i+unitStep i) = _
    rw [sub_add_cancel, Pi.sub_apply, Int.cast_sub, sub_mul]
  have hs : Summable (fun x => (x j : ℝ)*f (x+unitStep i)) := e.summable_iff.mp (by
    change Summable (fun x => ((e x) j : ℝ)*f (e x+unitStep i))
    simp_rw [he]
    exact hm.sub (hf.mul_left _))
  simpa only [mul_sub] using hs.sub hm

/-- Lifted gradient profiles have zero mass and their first moments are those
of the elementary gradient. -/
theorem liftGradProfile_moments {β : EdgeCoef} {κ : Lattice → ℝ} {c B : ℝ}
    (hc : 0 < c) (h : β.IsLift κ c B) (i : Fin 2) :
    Summable (fun x => |liftGradProfile β i x|) ∧
    (∑' x, liftGradProfile β i x) = 0 ∧
    ∀ j : Fin 2, Summable (fun x => |(x j : ℝ)*liftGradProfile β i x|) ∧
      (∑' x : Lattice, (x j : ℝ)*liftGradProfile β i x) =
        -(if i=j then (1:ℝ) else 0) := by
  let f (ν : Fin 2) := liftComponent β i ν
  have hf (ν : Fin 2) : Summable (f ν) := by
    apply Summable.of_norm
    simpa only [f, Real.norm_eq_abs] using (component_moments hc h.bound i ν).1
  have hm (ν j : Fin 2) : Summable (fun x => (x j : ℝ)*f ν x) := by
    apply Summable.of_norm
    simpa only [f, Real.norm_eq_abs] using (component_moments hc h.bound i ν).2 j
  have hs (ν : Fin 2) := gradient_summable (hf ν) ν
  have hsm (ν j : Fin 2) := gradient_moment_summable (hf ν) ν j (hm ν j)
  have hsum : Summable (liftGradProfile β i) := by
    change Summable (fun x => liftGradProfile β i x)
    simp_rw [liftGradProfile_eq]
    exact summable_sum (fun ν (_ : ν ∈ Finset.univ) => hs ν)
  refine ⟨by simpa only [Real.norm_eq_abs] using hsum.norm, ?_, fun j => ?_⟩
  · simp_rw [liftGradProfile_eq]
    rw [Summable.tsum_finsetSum (fun ν _ => hs ν)]
    have hz (ν : Fin 2) : (∑' x : Lattice,
        (liftComponent β i ν (x+unitStep ν)-liftComponent β i ν x)) = 0 :=
      gradient_mass (hf ν) ν
    change (∑ ν : Fin 2, ∑' x : Lattice,
      (liftComponent β i ν (x+unitStep ν)-liftComponent β i ν x)) = 0
    simp only [hz, Finset.sum_const_zero]
  · have hm' : Summable (fun x => (x j : ℝ)*liftGradProfile β i x) := by
      simp_rw [liftGradProfile_eq, Finset.mul_sum]
      exact summable_sum (fun ν (_ : ν ∈ Finset.univ) => hsm ν j)
    refine ⟨by simpa only [Real.norm_eq_abs] using hm'.norm, ?_⟩
    simp_rw [liftGradProfile_eq, Finset.mul_sum]
    rw [Summable.tsum_finsetSum (fun ν _ => hsm ν j)]
    simp_rw [gradient_first_moment (hf _) _ j (hm _ j), show ∀ ν, (∑' x, f ν x) =
      (if i=ν then 1 else 0) from component_mass h i]
    fin_cases i <;> fin_cases j <;> norm_num [Fin.sum_univ_two, unitStep]
    all_goals decide

end SigmaModel.ObsEdgeMap
