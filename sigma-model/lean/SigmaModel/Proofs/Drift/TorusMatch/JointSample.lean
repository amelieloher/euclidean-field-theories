module

public import SigmaModel.Proofs.Step.LowExpansion.JointPath
import SigmaModel.Proofs.Step.LowExpansion.StencilBudgets
import SigmaModel.Proofs.Step.LowExpansion.PlaneInputs
import SigmaModel.Proofs.Drift.TorusMatch.CutSample

/-!
# Joint smoothness of the finite-stencil numerator at alignment, L2236

The existing joint jet estimates apply to arbitrary smooth moving
readouts. At a fixed finite step all their row budgets are finite.
-/

public section

namespace SigmaModel.DriftTorusMatch

open Classical LowExpansionAux LiftFlatScore PolynomialSums

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y]

private theorem finite_value_bound (S : Finset ℝ) :
    ∃ R : ℝ, 2 ≤ R ∧ ∀ x ∈ S, x ≤ R := by
  let R := 2+∑ x ∈ S, |x|
  refine ⟨R,le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _),?_⟩
  intro x hx
  exact (le_abs_self x).trans ((Finset.single_le_sum (fun _ _ => abs_nonneg _) hx).trans
    (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2)))

private theorem stencil_mass_exists (I : FormalInput X Y) :
    ∃ R : ℝ, 2 ≤ R ∧ StencilMass I R := by
  let S : Fin 12 → Finset ℝ := fun i => match i.val with
    | 0 => Finset.univ.image (fun r : RowOf X =>
        ∑' x, |I.rows r x|)
    | 1 => Finset.univ.image (fun r : RowOf Y =>
        ∑' y, |I.rows' r y|)
    | 2 => Finset.univ.image (fun h : RowOf X ⊕ Y =>
        ∑' x, |I.full h x|)
    | 3 => Finset.univ.image (fun x : X =>
        ∑' h, |I.full h x|)
    | 4 => Finset.univ.image (fun x : X =>
        ∑' y, |I.ops.cov x y|)
    | 5 => Finset.univ.image (fun h : RowOf X ⊕ Y =>
        ∑' r, |I.ops.isoM h r|)
    | 6 => Finset.univ.image (fun r : RowOf Y =>
        ∑' h, |I.ops.isoM h r|)
    | 7 => Finset.univ.image (fun h : RowOf Y ⊕ Y =>
        ∑' r, |I.ops.isoN h r|)
    | 8 => Finset.univ.image (fun r : RowOf Y =>
        ∑' h, |I.ops.isoN h r|)
    | 9 => Finset.univ.image (fun y : Y =>
        ∑' x, |I.ops.avg y x|)
    | 10 => Finset.univ.image (fun x : X =>
        ∑' y, |I.prec x y|)
    | _ => Finset.univ.image (fun y : X =>
        ∑' x, |I.prec x y|)
  obtain ⟨R,hR,h⟩ := finite_value_bound (Finset.univ.biUnion S)
  refine ⟨R,hR,?_⟩
  constructor
  · intro x
    apply h
    exact Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_image.mpr
      ⟨x,Finset.mem_univ _,rfl⟩⟩
  · intro x
    apply h
    exact Finset.mem_biUnion.mpr ⟨1,Finset.mem_univ _,Finset.mem_image.mpr
      ⟨x,Finset.mem_univ _,rfl⟩⟩
  · intro x
    apply h
    exact Finset.mem_biUnion.mpr ⟨2,Finset.mem_univ _,Finset.mem_image.mpr
      ⟨x,Finset.mem_univ _,rfl⟩⟩
  · intro x
    apply h
    exact Finset.mem_biUnion.mpr ⟨3,Finset.mem_univ _,Finset.mem_image.mpr
      ⟨x,Finset.mem_univ _,rfl⟩⟩
  · intro x
    apply h
    exact Finset.mem_biUnion.mpr ⟨4,Finset.mem_univ _,Finset.mem_image.mpr
      ⟨x,Finset.mem_univ _,rfl⟩⟩
  · intro x
    apply h
    exact Finset.mem_biUnion.mpr ⟨5,Finset.mem_univ _,Finset.mem_image.mpr
      ⟨x,Finset.mem_univ _,rfl⟩⟩
  · intro x
    apply h
    exact Finset.mem_biUnion.mpr ⟨6,Finset.mem_univ _,Finset.mem_image.mpr
      ⟨x,Finset.mem_univ _,rfl⟩⟩
  · intro x
    apply h
    exact Finset.mem_biUnion.mpr ⟨7,Finset.mem_univ _,Finset.mem_image.mpr
      ⟨x,Finset.mem_univ _,rfl⟩⟩
  · intro x
    apply h
    exact Finset.mem_biUnion.mpr ⟨8,Finset.mem_univ _,Finset.mem_image.mpr
      ⟨x,Finset.mem_univ _,rfl⟩⟩
  · intro x
    apply h
    exact Finset.mem_biUnion.mpr ⟨9,Finset.mem_univ _,Finset.mem_image.mpr
      ⟨x,Finset.mem_univ _,rfl⟩⟩
  · intro x
    apply h
    exact Finset.mem_biUnion.mpr ⟨10,Finset.mem_univ _,Finset.mem_image.mpr
      ⟨x,Finset.mem_univ _,rfl⟩⟩
  · intro x
    apply h
    exact Finset.mem_biUnion.mpr ⟨11,Finset.mem_univ _,Finset.mem_image.mpr
      ⟨x,Finset.mem_univ _,rfl⟩⟩

omit [Fintype X] in
private theorem origin_mass_exists (I : FormalInput X Y) :
    ∃ R : ℝ, 2 ≤ R ∧ OriginMass I R := by
  let S : Fin 5 → Finset ℝ := fun i => match i.val with
    | 0 => Finset.univ.image (fun y : Y =>
        ∑' x, |I.siteWeight y x|)
    | 1 => Finset.univ.image (fun y : Y =>
        ∑' h, |I.rowWeight y h|)
    | 2 => Finset.univ.image (fun y : Y =>
        ∑' r, |I.bondWeight y r|)
    | 3 => Finset.univ.image (fun y : Y =>
        ∑' h, |I.normalWeight y h|)
    | _ => polyOrders.image (fun p : ℕ × ℕ =>
        ∑' r : Fin p.2 → Site 0 0 × Site 0 0, |I.poly p.1 p.2 r| * (1+|compensation r|))
  obtain ⟨R,hR,h⟩ := finite_value_bound (Finset.univ.biUnion S)
  refine ⟨R,hR,?_⟩
  constructor
  · intro x
    apply h
    exact Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_image.mpr
      ⟨x,Finset.mem_univ _,rfl⟩⟩
  · intro x
    apply h
    exact Finset.mem_biUnion.mpr ⟨1,Finset.mem_univ _,Finset.mem_image.mpr
      ⟨x,Finset.mem_univ _,rfl⟩⟩
  · intro x
    apply h
    exact Finset.mem_biUnion.mpr ⟨2,Finset.mem_univ _,Finset.mem_image.mpr
      ⟨x,Finset.mem_univ _,rfl⟩⟩
  · intro x
    apply h
    exact Finset.mem_biUnion.mpr ⟨3,Finset.mem_univ _,Finset.mem_image.mpr
      ⟨x,Finset.mem_univ _,rfl⟩⟩
  · intro x hx
    apply h
    exact Finset.mem_biUnion.mpr ⟨4,Finset.mem_univ _,Finset.mem_image.mpr
      ⟨x,hx,rfl⟩⟩

private theorem parameter_jet_exists {n : ℕ}
    (φ : ℝ → Leg X Y → Amb n) (hφ : ∀ a, ContDiffAt ℝ 16 (fun z => φ z a) 0) :
    ∃ R : ℝ, 2 ≤ R ∧ ∀ a, LiftFlatScore.JetAt 16 (fun z => φ z a) 0 R := by
  let W : Finset (Leg X Y) := {Leg.pole} ∪ Finset.univ.image Leg.out ∪
    Finset.univ.image Leg.noise
  have hW (a : Leg X Y) : a ∈ W := by cases a <;> simp [W]
  let S := W.biUnion fun a => (Finset.range 17).image
    (fun k => ‖iteratedFDeriv ℝ k (fun z => φ z a) 0‖)
  obtain ⟨R,hR,h⟩ := finite_value_bound S
  refine ⟨R,hR,fun a => ⟨hφ a,fun k hk => ?_⟩⟩
  apply h
  exact Finset.mem_biUnion.mpr ⟨a,hW a,Finset.mem_image.mpr
    ⟨k,Finset.mem_range.mpr (by omega),rfl⟩⟩

omit [Fintype X] [Fintype Y] in
private theorem path_values_zero {n : ℕ} (I : FormalInput X Y)
    (φ : Leg X Y → Amb n) (hS : FiniteFieldStencils I)
    (hM : FormalInput.FieldMass I) (he : ‖φ Leg.pole‖ = 1) :
    FormalInput.PathValues I φ 0 := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro y
    rw [FormalInput.pathOut_zero,he]
  · intro x
    rw [FormalInput.pathRef,FormalInput.pathOut_zero,he]
  · intro y
    simp
    norm_num
  · intro x
    rw [FormalInput.pathChart_zero I φ hS hM x]
    simp
    norm_num
  · intro y
    have hB : FormalInput.pathBlockMean I φ y 0 = φ Leg.pole := by
      unfold FormalInput.pathBlockMean
      rw [pathApply_const I.ops.avg hS.avg _ y 0 _ (FormalInput.pathFineSpin_zero I φ hS hM),
        (hM.avg y).tsum_eq, one_smul]
    rw [hB,he]
    norm_num

/-- The numerator is jointly smooth through order sixteen for a smooth
one-parameter family of leg readouts at alignment. -/
theorem joint_numerator_smooth {n : ℕ} (I : FormalInput X Y)
    (hM : FormalInput.FieldMass I) (hO : OriginStencils I)
    (φ : ℝ → Leg X Y → Amb n) (hφ : ∀ a, ContDiffAt ℝ 16 (fun z => φ z a) 0)
    (he : ‖φ 0 Leg.pole‖ = 1) (y : Y) :
    ContDiffAt ℝ 16 (fun z : ℝ × ℝ => FormalInput.pathNumerator I (φ z.2) y z.1) (0,0) := by
  obtain ⟨S,hS,hSm⟩ := stencil_mass_exists I
  obtain ⟨O,hO₀,hOm⟩ := origin_mass_exists I
  obtain ⟨V,hV,hVm⟩ := parameter_jet_exists φ hφ
  obtain ⟨C,hC,hCm⟩ := parameter_compositions (E := ℝ × ℝ) n 16
  let R := max C (max S (max O V))
  have hR : 2 ≤ R := hC.trans (le_max_left _ _)
  have hSR : S ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hOR : O ≤ R := (le_max_left _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))
  have hVR : V ≤ R := (le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))
  have hSt := finite_field_stencils I
  have hval := path_values_zero I (φ 0) hSt hM he
  have hD := joint_parameter_data I φ 0 R hSt (hSm.mono hSR)
    (hCm R (le_max_left _ _)) (fun a => (hVm a).mono hVR) 0 (by rw [abs_zero]; linarith) hval
  exact (FormalInput.numerator_jet I _ Prod.fst _ R hD hO (hOm.mono hOR) y).smooth

end SigmaModel.DriftTorusMatch

