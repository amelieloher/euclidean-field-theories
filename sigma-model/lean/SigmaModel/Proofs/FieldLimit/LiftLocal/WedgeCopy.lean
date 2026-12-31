module

public import SigmaModel.Proofs.FieldLimit.LiftLocal.Observation
public import SigmaModel.Proofs.FieldLimit.LiftLocal.Rotation
public import SigmaModel.Proofs.FieldLimit.LiftLocal.CellFinish
public import SigmaModel.Proofs.FieldLimit.LiftLocal.Weights
public import SigmaModel.Proofs.FormCalc.Labels.LabelBasis
public import SigmaModel.Proofs.FormCalc.Cost.PlaneNorm

/-! FieldLiftLocal, L8012–L8018: the rotation one-form of the neighboring copy. -/

public section

open MeasureTheory
open scoped Matrix InnerProductSpace

namespace SigmaModel.FieldLiftLocalAux

open Bg FormCalc CostLiftOne FieldCellResidual

/-- The plane coefficients in Point use the positive quarter-turn convention. -/
theorem rotationSite_action {n : ℕ} (u v e : Amb n) :
    (∑ τ : RotPlane n, rotationSite u v τ • planeGenerator τ e) =
      inner ℝ v e • u - inner ℝ u e • v := by
  let A := Matrix.vecMulVec u v - Matrix.vecMulVec v u
  have hA : A.transpose = -A := by
    simp [A, Matrix.transpose_sub, Matrix.transpose_vecMulVec, neg_sub]
  have h := ((LabelBasis.proof Unit n).1 (fun _ => A) (fun _ => hA)).1 ()
  rw [Fintype.sum_prod_type] at h
  simp only [Fintype.sum_unique, unitRot, labelCoeff, ite_true] at h
  rw [← wedge_apply]
  change _ = Matrix.toEuclideanLin A e
  rw [h, map_sum, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro τ _
  rw [map_smul, LinearMap.smul_apply, Cost.planeGen_eq_neg, smul_neg, ← neg_smul]
  congr 1
  simp [A,rotationSite, Matrix.vecMulVec_apply]
  ring

variable {n J : ℕ} {T : ℕ → ℕ} [∀ i, NeZero (T i)]

local notation "X" => rectChain T T
local notation "Hist" => TorusChain.LocHistory (rectChain T T) J n
local notation "Ω" => Config (Site (T 0) (T 0)) n

/-- A wedge applied to a fixed bottom spin and read at one coordinate is a linear test. -/
noncomputable def wedgeRead (u e : Amb n) (i : Fin n) : Amb n →L[ℝ] ℝ :=
  (EuclideanSpace.proj i).comp
    (((innerSL ℝ e).smulRight u) - inner ℝ u e • ContinuousLinearMap.id ℝ (Amb n))

theorem wedgeRead_apply (u e v : Amb n) (i : Fin n) :
    wedgeRead u e i v = (inner ℝ v e • u - inner ℝ u e • v) i := by
  simp [wedgeRead, real_inner_comm e v]

/-- The copied one-form is obtained by applying the forward averaged wedge to the
bottom spin. -/
theorem copyHat_wedge (g : ℕ → StepGrid) (b Ag : ℕ → ℝ) (hn : 2 ≤ n)
    (hr : ∀ j < J, (g j).IsRegular Ag ∧ 0 < b j)
    (k : Fin (J+1)) (w : (X).Grp k.val → ℝ) (u : Amb n)
    (v : (X).Grp k.val → Hist → Amb n)
    (hv : ∀ x, Measurable (v x)) (hb : ∀ x h, ‖v x h‖ ≤ 1)
    (q : Ω) (I : Idx (Site (T 0) (T 0)) n 1) :
    let F := fun (a : LiftLabel ((X).Grp k.val) n) h =>
      w a.1 * rotationSite u (v a.1 h) a.2
    let x := cast (congrArg (X).Grp (Nat.zero_add k.val))
      ((X).liftAncestor g 0 k.val (I 0).1)
    copyHat g b k.val F q I =
      w x * wedgeRead u (q (I 0).1) (I 0).2 (forwardMean g b (v x) q) := by
  intro F x
  let ν := (X).liftFutureLaw (J := J) g b q
  let : IsProbabilityMeasure ν := Tools.liftFutureLaw_probability X g b Ag hn hr q
  let P := wedgeRead u (q (I 0).1) (I 0).2
  have hme : Measurable (fun V => v x (Fin.cases q V)) := by
    apply (hv x).comp
    apply Measurable.of_eval
    intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · exact measurable_const
    · exact measurable_pi_apply j
  have hi : Integrable (fun V => v x (Fin.cases q V)) ν :=
    Integrable.of_bound hme.aestronglyMeasurable 1 (.of_forall fun V => hb x _)
  unfold copyHat TorusChain.liftHat
  change (∫ V, copyForm g k.val F (Fin.cases q V) I ∂ν) = _
  have he (V : ∀ j : Fin J, Config ((X).Grp (j.val+1)) n) :
      copyForm g k.val F (Fin.cases q V) I = w x * P (v x (Fin.cases q V)) := by
    unfold copyForm pinOne oneArr liftGenerator readCopy F
    simp only [sum_apply, smul_apply]
    change (∑ τ : RotPlane n,
      (w x * rotationSite u (v x (Fin.cases q V)) τ) •
        planeGenerator τ (q (I 0).1)) (I 0).2 = _
    simp_rw [mul_smul, ← Finset.smul_sum]
    rw [rotationSite_action, wedgeRead_apply]
    simp
  simp_rw [he, integral_const_mul]
  rw [P.integral_comp_comm hi]
  rfl

/-- The forward-averaged neighbor copy is the sum of exterior cell rotations. -/
theorem neighbor_copy_cells {L : ℕ} {φ : ℝ → ℝ} (hL : 0 < L) (b Ag : ℕ → ℝ)
    (β : ℝ) (hn : 3 ≤ n) (hc : (X).IsCompatible (fun _ => ordinaryGrid φ L) J)
    (hr : ∀ j < J, (ordinaryGrid φ L).IsRegular Ag ∧ 0 < b j)
    (k : Fin (J+1)) (o : Lattice) (D : Finset Lattice) (w : Lattice → ℝ)
    (hw : ∀ z ∉ D, w z = 0)
    (hinj : Set.InjOn (fun z => ((X).per k.val).proj (o+z)) D)
    (u : Amb n) (hx : ∀ x : (X).Grp k.val, x+((X).per k.val).step 0 ≠ x) :
    let g := fun _ : ℕ => ordinaryGrid φ L
    let Z := fun z => square (fieldCorner (T 0) (T 0) (L^k.val) (o+z)) (L^k.val)
    let v := fun x (h : Hist) => (h k (x+((X).per k.val).step 0) : Amb n)
    let V := fun z => exteriorMean β (Z z)
      (forwardMean g b (v (((X).per k.val).proj (o+z))))
    let F := fun (a : LiftLabel ((X).Grp k.val) n) h =>
      (X).fieldCoarseWeight k.val o w a.1 * rotationSite u (v a.1 h) a.2
    copyHat g b k.val F =ᵐ[torusLaw β (T 0) (T 0) n]
      fun q I => ∑ z : D, w z.val * cellRotation (Z z.val) u (V z.val) q I := by
  classical
  intro g Z v V F
  have hk : k.val ≤ J := by omega
  have hv (x : (X).Grp k.val) : Measurable (v x) :=
    continuous_subtype_val.measurable.comp ((measurable_pi_apply _).comp (measurable_pi_apply k))
  have hb (x : (X).Grp k.val) (h : Hist) : ‖v x h‖ ≤ 1 :=
    (mem_sphere_zero_iff_norm.mp (h k (x+((X).per k.val).step 0)).property).le
  have he (z : D) : forwardMean g b (v (((X).per k.val).proj (o+z.val))) =ᵐ[
      torusLaw β (T 0) (T 0) n] V z.val :=
    observed_cell_exterior hL b Ag β hn hc hr k (o+z.val) _ (hx _)
  filter_upwards [ae_all_iff.mpr he] with q hq
  funext I
  let y := (I 0).1
  let x := owner (φ := φ) (L := L) k.val y
  let P := wedgeRead u (q y) (I 0).2
  rw [copyHat_wedge g b Ag (by omega) hr k _ u v hv hb q I]
  change (X).fieldCoarseWeight k.val o w x * P (forwardMean g b (v x) q) = _
  have mem (z : D) : y ∈ Z z.val ↔ x = ((X).per k.val).proj (o+z.val) :=
    (owner_cell hL hc k.val hk (o+z.val) y).symm
  have hrot (z : D) : cellRotation (Z z.val) u (V z.val) q I =
      if y ∈ Z z.val then P (V z.val q) else 0 := by
    simp only [cellRotation,rotArr,oneArr,wedge_apply]
    change (if y ∈ Z z.val then (1 : ℝ) else 0) * _ = _
    rw [show P (V z.val q) = _ from wedgeRead_apply u (q y) _ _]
    split <;> simp [y]
  simp_rw [hrot]
  by_cases h : x ∈ D.image (fun z => ((X).per k.val).proj (o+z))
  · obtain ⟨z,hz,hzx⟩ := Finset.mem_image.mp h
    have hxz : x = ((X).per k.val).proj (o+z) := hzx.symm
    have hW : (X).fieldCoarseWeight k.val o w x = w z := by
      rw [hxz]
      exact fibre_weight_eq _ D w hw hinj z hz
    rw [hW, hxz, hq ⟨z,hz⟩, Finset.sum_eq_single (⟨z,hz⟩ : D)]
    · rw [ite_eq_left ((mem ⟨z,hz⟩).2 hxz)]
    · intro z' _ hne
      rw [ite_eq_right, mul_zero]
      intro hz'
      apply hne
      exact Subtype.ext (hinj z'.property hz ((mem z').1 hz' |>.symm.trans hxz))
    · simp
  · have hW : (X).fieldCoarseWeight k.val o w x = 0 :=
      fibre_weight_zero _ D w hw x h
    rw [hW, zero_mul]
    symm
    apply Finset.sum_eq_zero
    intro z _
    rw [ite_eq_right, mul_zero]
    intro hz
    exact h (Finset.mem_image.mpr ⟨z.val,z.property,((mem z).1 hz).symm⟩)

end SigmaModel.FieldLiftLocalAux
