module

public import SigmaModel.Proofs.Step.LowExpansion.PlaneKernel
public import SigmaModel.Proofs.Step.LowExpansion.PathValues
public import SigmaModel.Proofs.Step.WindowRetained.CommonPole

/-! Graph and affine readout of the common pole (L2040–L2048). -/

@[expose] public section

namespace SigmaModel.LowExpansionAux

open Classical ExpCentreMean FarPrediction ObsFold

variable {n : ℕ} (X₀ : StepData)
local notation "X" => X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩
local notation "I" => X₀.shortIn n

/-- The evaluation legs obey the unit-pole and tangent-letter normalization. -/
theorem actual_leg_conditions (Y : Lattice) (V : Config Lattice n) (Z : Lattice → Amb n) :
    ‖X₀.legs Y V Z Leg.pole‖ = 1 ∧
    ∀ z, inner ℝ (X₀.legs Y V Z Leg.pole) (X₀.legs Y V Z (Leg.out z)) = 0 := by
  refine ⟨by simp [StepData.legs,legValue],?_⟩
  intro z
  by_cases hz : z ∈ Periods.plane.ball X₀.M' Y
  · have he : inner ℝ (V Y : Amb n) (V Y : Amb n) = 1 := by
      rw [real_inner_self_eq_norm_sq]; simp
    simp only [StepData.legs,legValue,hz,ite_true,real_inner_smul_right,tang,
      inner_sub_right,he,mul_one,sub_self,mul_zero]
  · simp [StepData.legs,legValue,hz]

/-- The common-pole alphabet in a given noise window. -/
noncomputable def readLegs (Y : Lattice) (V : Config Lattice n) {B : Finset Lattice}
    (Z : (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩).free B ∅ × Fin n → ℝ) :=
  X₀.legs Y V ((X).noiseField B Z)

variable {X₀} {Y : Lattice} {V : Config Lattice n} {B : Finset Lattice}
  (Z : (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩).free B ∅ × Fin n → ℝ)

/-- The graph path can be read as a sphere-valued field at the physical scale. -/
noncomputable def endpointOut (h : FormalInput.PathValues I
    (readLegs X₀ Y V (B := B) Z) X₀.eps) : Config Lattice n :=
  fun z => ⟨pathOut (readLegs X₀ Y V (B := B) Z) z X₀.eps, mem_sphere_zero_iff_norm.mpr
      (h.out_unit z)⟩

noncomputable def endpointFine (h : FormalInput.PathValues I
    (readLegs X₀ Y V (B := B) Z) X₀.eps) : Config Lattice n :=
  fun z => ⟨FormalInput.pathFineSpin I (readLegs X₀ Y V (B := B) Z) z X₀.eps,
    mem_sphere_zero_iff_norm.mpr (FormalInput.pathFineSpin_unit_at I
        (readLegs X₀ Y V (B := B) Z) h z)⟩

theorem endpointOut_agree (h : FormalInput.PathValues I (readLegs X₀ Y V (B := B) Z) X₀.eps)
    (heps : X₀.eps ≠ 0) (hch : ∀ z ∈ Periods.plane.ball X₀.M' Y,
      ‖(V z : Amb n) - V Y‖ ≤ 1) (z : Lattice) (hz : z ∈ Periods.plane.ball X₀.M' Y) :
    endpointOut (X₀ := X₀) (B := B) Z h z = V z := by
  have hinner : 0 ≤ inner ℝ (V Y : Amb n) (V z : Amb n) := by
    have hh := norm_sub_sq_real (V z : Amb n) (V Y : Amb n)
    have h₁ : ‖(V z : Amb n)‖ = 1 := by simp
    have h₂ : ‖(V Y : Amb n)‖ = 1 := by simp
    rw [h₁,h₂] at hh
    have hc : inner ℝ (V z : Amb n) (V Y : Amb n) =
        inner ℝ (V Y : Amb n) (V z : Amb n) := real_inner_comm _ _
    rw [hc] at hh
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) (hch z hz) 2]
  apply Subtype.ext
  change pathOut (readLegs X₀ Y V (B := B) Z) z X₀.eps = (V z : Amb n)
  rw [pathOut,real_inner_self_eq_norm_sq]
  exact (WindowRetained.common_graph_read X₀ Y z V ((X).noiseField B Z) heps hz hinner).symm

theorem endpoint_affine (h : FormalInput.PathValues I (readLegs X₀ Y V (B := B) Z) X₀.eps)
    (r : RowOf Lattice ⊕ Lattice) :
    FormalInput.pathOffset I (readLegs X₀ Y V (B := B) Z) r X₀.eps = fullAffine X (endpointOut
        (X₀ := X₀) (B := B) Z h) r := by
  have hk : (I).ops.root = (X).ker.root := by
    rw [short_ops_eq,plane_ker_eq]
    rfl
  have hk' : (I).ops.root' = (X).ker.root' := by
    rw [short_ops_eq,plane_ker_eq]
    rfl
  have hm : (I).ops.isoM = (X).ker.isoM := by
    rw [short_ops_eq,plane_ker_eq]
    rfl
  have he : ∀ x, FormalInput.pathRef I (readLegs X₀ Y V (B := B) Z) x X₀.eps = ((X).parent
      (endpointOut (X₀ := X₀) (B := B) Z h) x : Amb n) :=
    fun _ => rfl
  have hd : ∀ f, FormalInput.pathDual I (readLegs X₀ Y V (B := B) Z) f X₀.eps =
      act (rowKer (X).T'.step (X).S.c₀ (X).ker.root') (fun y => (endpointOut (X₀ := X₀)
          (B := B) Z h y : Amb n)) f := by
    intro f
    unfold FormalInput.pathDual pathApply act SigmaModel.FormalInput.rows'
    rw [hk']
    rfl
  have hc : FormalInput.pathCarry I (readLegs X₀ Y V (B := B) Z) r X₀.eps =
      act (X).ker.isoM (act (rowKer (X).T'.step (X).S.c₀ (X).ker.root')
        (fun y => (endpointOut (X₀ := X₀) (B := B) Z h y : Amb n))) r := by
    unfold FormalInput.pathCarry pathApply act
    rw [hm]
    exact tsum_congr fun f => by rw [hd]; rfl
  cases r with
  | inl r =>
    unfold FormalInput.pathOffset FormalInput.pathPhysicalAt fullAffine
    rw [Pi.sub_apply, Sum.elim_inl, Sum.elim_inl,hc]
    unfold pathApply SigmaModel.FormalInput.rows act
    rw [hk]
    exact congrArg (fun w => w - _) (tsum_congr fun x => by rw [he]; rfl)
  | inr z =>
    simp [FormalInput.pathOffset,FormalInput.pathPhysicalAt,fullAffine,hc]


end SigmaModel.LowExpansionAux
