module

public import SigmaModel.Proofs.Step.MaskChangeDisk.TestData
public import SigmaModel.Proofs.Step.MaskChangeDisk.Energy
public import SigmaModel.Proofs.Exp.ReferenceWindows.Scales
public import SigmaModel.Proofs.Exp.LogSmooth.Structural

/-! RestoredMaskChangeDiskSums (L2075–L2080, L2130–L2137, L7023–L7033). -/

public section

namespace SigmaModel

open Classical

namespace MaskChangeDisk

local notation "Key" => Finset Lattice × Finset (EdgeOf Lattice)

@[expose] def RawSmoothAt (n : ℕ) (X₀ : StepData) : Prop :=
  ∀ (D : BulkPart ℂ n) (r : ℕ) (δ κ : ℝ), X₀.Admits r δ κ D true →
    (X₀.onPlane D).smoothOut.IsRegular Periods.plane r X₀.M' X₀.u' 0
      (X₀.eps ^ (1 / 4 : ℝ))

theorem raw_smooth_uniform (hL : ExpLogDisk.Stmt)
    {n : ℕ} {Cl : StepClass} (hn : 3 ≤ n) (hCl : Cl.IsValid) :
    Uniformly n Cl (fun _ _ X₀ => RawSmoothAt n X₀) := by
  apply Uniformly.mono (by omega : 2 ≤ n) (hL n Cl 0 hn hCl le_rfl)
  intro m K X₀ hK hN H D r δ κ hadm
  have ho : (X₀.onPlane D).IsOver X₀ D r K δ κ (K * X₀.M') true :=
    StepData.isOver_plane hadm le_rfl
  exact (H ℂ Lattice Lattice (X₀.onPlane D) r δ κ rfl ho.regular).1

@[expose] def EnergySlopesAt (n : ℕ) (X₀ : StepData) : Prop :=
  ∀ (e v : Amb n) (h : IsFrame e v) (Y : Lattice) (μ : Fin 2),
    let R := X₀.restoration (⟨0, 0, 0⟩ : BulkPart ℂ n) h
    Summable fun p : Key => ‖R.testSlope μ Y (R.energyRaw Y p.1 p.2)‖

theorem energy_slopes_uniform (hE : EnergyTerms.Stmt)
    {n : ℕ} {Cl : StepClass} (hn : 3 ≤ n) (hCl : Cl.IsValid) :
    Uniformly n Cl (fun _ _ X₀ => EnergySlopesAt n X₀) := by
  obtain ⟨C, hC, hE⟩ := hE n Cl 0 hn hCl le_rfl
  apply Uniformly.mono (by omega : 2 ≤ n) hE
  intro _ _ X₀ _ _ H e v h Y μ
  let R := X₀.restoration (⟨0, 0, 0⟩ : BulkPart ℂ n) h
  have hb := ((H ℂ e v h).2.2 μ Y).2
  apply summable_of_sum_le (fun p : Key => norm_nonneg (R.testSlope μ Y (R.energyRaw Y p.1 p.2)))
    (c := C)
  intro S
  simpa only [zero_mul, Real.exp_zero, one_mul] using hb S

@[expose] def GeometryAt (Cl : StepClass) (X₀ : StepData) : Prop :=
  0 < X₀.u' ∧ ∀ e : EdgeOf Lattice,
    Summable (fun f : EdgeOf Lattice =>
      ‖X₀.S.edge (X₀.lvl + 1) (toPlane (f.1 - e.1)) e.2 f.2‖) ∧
    (∑' f : EdgeOf Lattice,
      ‖X₀.S.edge (X₀.lvl + 1) (toPlane (f.1 - e.1)) e.2 f.2‖) ≤ Cl.B

theorem geometry_uniform {n : ℕ} {Cl : StepClass} (hn : 3 ≤ n) (hCl : Cl.IsValid) :
    Uniformly n Cl (fun _ _ X₀ => GeometryAt Cl X₀) := by
  refine ⟨0, 1, 0, fun L hL σ a => ⟨1, le_rfl, fun W hW =>
    ⟨1, le_rfl, fun Kc hKc => ⟨1, le_rfl, fun P hP =>
      ⟨2, fun H hH k hk X₀ hX => ?_⟩⟩⟩⟩⟩
  refine ⟨?_, energy_rows hCl hX⟩
  have hheight : H ≤ stepH n L H (k - 1) := by
    unfold stepH
    exact le_add_of_nonneg_right (mul_nonneg
      (ExpReferenceWindows.gamma_nonneg hn hL) (Nat.cast_nonneg _))
  have hpos : 1 < stepH n L H (k - 1) := by linarith
  rw [hX.scaleU.2, stepU, stepP]
  exact div_pos (Real.rpow_pos_of_pos (Real.log_pos hpos) _) (Real.sqrt_pos.2 (by linarith))

end MaskChangeDisk
end SigmaModel

