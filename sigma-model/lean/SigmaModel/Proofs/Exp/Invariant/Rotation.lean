module

public import SigmaModel.Statements.Exp.Local

/-!
# WeightInvariant: equivariance of the physical fields (L1749–L1750)
-/

public section

open scoped Matrix
namespace SigmaModel.ExpInvariant

variable {n : ℕ} (h : Amb n ≃ₗᵢ[ℝ] Amb n)

@[simp] theorem spin_rot {I : Type*} (q : Config I n) (x : I) :
    (rotConfig h q x : Amb n) = h (q x) := rfl

theorem tang_rot (v w : Amb n) : tang (h v) (h w) = h (tang v w) := by
  simp [tang, h.inner_map_map, map_sub, map_smul]

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']
variable {𝕜 : Type} [RCLike 𝕜] (X : StepOn 𝕜 n G G')

theorem diff_rot (T : Periods G) (q : Config G n) (e : EdgeOf G) :
    T.diff (rotConfig h q) e = h (T.diff q e) := by
  simp [Periods.diff, map_sub]

theorem extend_rot (T : Periods G) (q : Config G n) :
    T.extend (rotConfig h q) = rotConfig h (T.extend q) := rfl

theorem bondDiff_rot {t : ℕ} (q : Config (Site t t) n) (e : Bond t) :
    bondDiff (rotConfig h q) e = h (bondDiff q e) := by
  simp [bondDiff, map_sub]

theorem mask_rot (T : Periods G) (R u : ℝ) (q : Config G n) (e : EdgeOf G) :
    T.mask R u (rotConfig h q) e = T.mask R u q e := by
  unfold Periods.mask
  rw [show (∀ f : Bond 0, ‖bondDiff (T.extend (rotConfig h q)) f‖ ≤
      u * Real.exp (bondDist (T.liftBond e) f / R)) ↔
      (∀ f : Bond 0, ‖bondDiff (T.extend q) f‖ ≤
      u * Real.exp (bondDist (T.liftBond e) f / R)) by
    apply forall_congr'
    intro f
    rw [extend_rot, bondDiff_rot, h.norm_map]]

theorem chosen_rot (A : G' → Option Lattice) (q : Config G n) (Y : G') :
    X.chosen A (rotConfig h q) Y = h (X.chosen A q Y) := by
  unfold StepOn.chosen
  split
  · simp only [StepGrid.mean, spin_rot, ← map_smul, ← map_sum, LinearIsometryEquiv.norm_map]
  · rfl

/-- Rotation of the two spin fields in a state. -/
abbrev rotateState (s : StepState n G G') : StepState n G G' :=
  ⟨s.B, s.m, rotConfig h s.V, rotConfig h s.q⟩

theorem turnSq_rot (V : Config G' n) (q : Config G n) (x : G) :
    X.turnSq (rotConfig h V) (rotConfig h q) x = X.turnSq V q x := by
  simp [StepOn.turnSq, StepOn.parent, ← map_sub]

theorem coord_rot (V : Config G' n) (q : Config G n) (x : G) :
    X.coord (rotConfig h V) (rotConfig h q) x = h (X.coord V q x) := by
  simp [StepOn.coord, StepOn.parent, tang_rot]

section Energy

variable (B : Finset G') (clip : Bool) (q : Config G n) (V : Config G' n)
    (a : G' → Amb n)

local notation "D" => X.energyIn B clip q V a
local notation "Drot" => X.energyIn B clip (rotConfig h q) (rotConfig h V) (fun y => h (a y))

theorem energy_X_rot (r : Fin 2 × X.edges B) : (Drot).X r = h ((D).X r) := by
  simp only [EnergyData.X, StepOn.energyIn, diff_rot, ← map_smul, ← map_sum]
  split <;> rfl

theorem energy_X'_rot (r : Fin 2 × X.T'.bondsIn B) : (Drot).X' r = h ((D).X' r) := by
  simp only [EnergyData.X', StepOn.energyIn, diff_rot, ← map_smul, ← map_sum]
  split <;> rfl

theorem energy_obs_rot (Y : B) : (Drot).obs Y = h ((D).obs Y) := by
  simp [StepOn.energyIn, map_sub]

theorem energy_long_rot (f : X.T'.bondsIn B) : (Drot).Long f ↔ (D).Long f := by
  simp [EnergyData.Long, StepOn.energyIn, diff_rot]

theorem energy_zeta_rot (r : Fin 2 × X.T'.bondsIn B) : (Drot).ζ r = h ((D).ζ r) := by
  classical
  unfold EnergyData.ζ
  rw [energy_long_rot, energy_X'_rot]
  by_cases hr : r.1 = 0
  · rw [ite_eq_left hr, ite_eq_left hr]
    by_cases hl : (D).Long r.2
    · rw [ite_eq_left hl, ite_eq_left hl]
      simp [StepOn.energyIn, diff_rot, map_smul]
    · rw [ite_eq_right hl, ite_eq_right hl]
      simp [StepOn.energyIn, diff_rot, map_smul]
  · rw [ite_eq_right hr, ite_eq_right hr]
    cases clip <;> simp only [StepOn.energyIn, mask_rot, Bool.false_eq_true,
      ite_false, ite_true, map_smul]

theorem energy_zw_rot (r : (Fin 2 × X.edges B) ⊕ B) : (Drot).zw r = h ((D).zw r) := by
  unfold EnergyData.zw
  simp only [energy_zeta_rot, ← map_smul, ← map_sum]
  rfl

theorem energy_Nz_rot (r : (Fin 2 × X.T'.bondsIn B) ⊕ X.T'.plaquettesIn B) :
    (Drot).Nζ r = h ((D).Nζ r) := by
  unfold EnergyData.Nζ
  simp only [energy_zeta_rot, ← map_smul, ← map_sum]
  rfl

theorem energy_F_rot (e : X.edges B) : (Drot).F e = (D).F e := by
  unfold EnergyData.F
  simp only [energy_X_rot, energy_zw_rot, LinearIsometryEquiv.norm_map,
    LinearIsometryEquiv.inner_map_map]
  simp [StepOn.energyIn, diff_rot, mask_rot]

theorem energy_B_rot (Y : B) : (Drot).B Y = (D).B Y := by
  simp [EnergyData.B, energy_obs_rot, energy_zw_rot, ← map_sub]

theorem energy_C_rot (f : X.T'.bondsIn B) : (Drot).C f = (D).C f := by
  unfold EnergyData.C
  rw [energy_long_rot]
  simp [StepOn.energyIn, diff_rot]

theorem energy_N_rot (r : (Fin 2 × X.T'.bondsIn B) ⊕ X.T'.plaquettesIn B) :
    (Drot).N r = (D).N r := by
  simp [EnergyData.N, energy_Nz_rot]

theorem energy_U_rot (f : X.T'.bondsIn B) : (Drot).U f = (D).U f := by
  unfold EnergyData.U
  simp only [energy_zeta_rot, energy_X_rot, energy_obs_rot, energy_X'_rot,
    ← map_smul, ← map_sum, ← map_add, ← map_sub, h.inner_map_map]
  rfl

theorem energy_Z_rot (f : X.T'.bondsIn B) : (Drot).Z f = (D).Z f := by
  unfold EnergyData.Z
  simp only [energy_zeta_rot, energy_zw_rot, energy_Nz_rot,
    ← map_smul, ← map_sum, ← map_sub, h.inner_map_map]
  rfl

end Energy

theorem phys_rot (B : Finset G') (q : Config G n) (V : Config G' n) (r : RowOf G ⊕ G') :
    X.phys B (rotConfig h q) (rotConfig h V) r = h (X.phys B q V r) := by
  classical
  rcases r with ⟨i,e⟩ | Y
  · by_cases he : e ∈ X.edges B
    · simp only [StepOn.phys, he, dite_true, StepOn.quad,
        show X.chosen (fun _ => none) (rotConfig h q) =
          (fun Y => h (X.chosen (fun _ => none) q Y)) from funext (chosen_rot h X _ q),
        energy_X_rot, energy_zw_rot, map_sub]
    · simp [StepOn.phys, he]
  · by_cases he : Y ∈ B
    · simp only [StepOn.phys, he, dite_true, StepOn.quad,
        show X.chosen (fun _ => none) (rotConfig h q) =
          (fun Y => h (X.chosen (fun _ => none) q Y)) from funext (chosen_rot h X _ q),
        energy_obs_rot, energy_zw_rot, map_sub]
    · simp [StepOn.phys, he]

theorem affine_rot (s : StepState n G G') (r : RowOf G ⊕ G') :
    X.affine (rotateState h s) r = h (X.affine s r) := by
  simp only [StepOn.affine, show X.parent (rotConfig h s.V) =
    rotConfig h (X.parent s.V) from rfl, phys_rot, turnSq_rot, coord_rot, ← map_smul,
    ← map_sum, ← map_add]

theorem mu_rot (s : StepState n G G') (x : G) :
    X.mu (rotateState h s) x = h (X.mu s x) := by
  classical
  by_cases hx : x ∈ X.free s.B s.m
  · have ha (r : RowOf G ⊕ G') :
        X.affine ⟨s.B, s.m, rotConfig h s.V, rotConfig h s.q⟩ r = h (X.affine s r) :=
      affine_rot h X s r
    simp only [StepOn.mu, rotateState, hx, dite_true, tangentMean, StepOn.parent,
      spin_rot, ha, ← map_smul, ← map_sum, tang_rot, ← map_neg]
  · simp [StepOn.mu, hx]

theorem affineAt_rot (s : StepState n G G') (z : G → Amb n) (r : RowOf G ⊕ G') :
    X.affineAt (rotateState h s) (fun x => h (z x)) r = h (X.affineAt s z r) := by
  simp only [StepOn.affineAt, ← map_smul, ← map_sum, affine_rot, ← map_add]

theorem resid_rot (s : StepState n G G') (r : RowOf G ⊕ G') :
    X.resid (rotateState h s) r = h (X.resid s r) := by
  unfold StepOn.resid
  rw [show X.mu (rotateState h s) = fun x => h (X.mu s x) from funext (mu_rot h X s)]
  exact affineAt_rot h X s _ r

end SigmaModel.ExpInvariant




