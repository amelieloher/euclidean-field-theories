module

public import SigmaModel.Proofs.Step.LowExpansion.RotationScales
public import SigmaModel.Proofs.Step.LowExpansion.NoiseBounds
public import SigmaModel.Proofs.Step.LowExpansion.EndpointOut

/-! Ordinary parameter jets of the finite evaluation alphabet (L2036–L2038). -/

public section

namespace SigmaModel.LowExpansionAux

open Classical StepEvaluation

variable {n : ℕ} {X₀ : StepData} {K : ℝ} {Y : Lattice} {B : Finset Lattice}
  (V : Config Lattice n)
local notation "X" => X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩
variable (Z : (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩).free B ∅ × Fin n → ℝ)
  (hK : 1 ≤ K) (hp : 0 ≤ X₀.p) (hZ : Z ∈ (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩).calm B K)
  (m : ℕ) (A : Fin m → Lattice → Skew n)

local notation "φ" => (fun z a => StepData.legs X₀ Y (rotateSpins A z V)
  (StepOn.noiseField (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩) B Z) a)

include hK hp hZ in
/-- A finite family of unscaled rotation directions has some uniform ordinary derivative
bound on its finitely many nonzero legs. -/
theorem finite_leg_jets : ∃ R : ℝ, 1 ≤ R ∧ ∀ a,
    LiftFlatScore.JetAt 16 (fun z : Fin m → ℝ => φ z a) 0 R := by
  obtain ⟨C,hC,hleg⟩ := leg_jet_of_chords n 16
  let S : Finset (Leg Lattice Lattice) := insert Leg.pole
    ((Periods.plane.ball X₀.M' Y).image Leg.out ∪ ((X).free B ∅).image Leg.noise)
  let R₀ := max 1 (max (X₀.eps⁻¹*2) X₀.p)
  have hnoise : ∀ x, ‖(X).noiseField B Z x‖ ≤ R₀ :=
    fun x => (calm_noise_norm X B hK hp Z hZ x).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  have hch (x : Lattice) (_hx : x ∈ Periods.plane.ball X₀.M' Y) :
      ‖(V x : Amb n)-V Y‖ ≤ 2 := (norm_sub_le _ _).trans (by simp; norm_num)
  have hs (a : Leg Lattice Lattice) := (hleg X₀ Y V ((X).noiseField B Z) 0 2 R₀
    le_rfl zero_le_one (by norm_num) (le_max_left _ _)
    ((le_max_left _ _).trans (le_max_right _ _)) hch hnoise a).1 m A
  let b := fun a : Leg Lattice Lattice => ∑ k ∈ Finset.range 17,
    ‖iteratedFDeriv ℝ k (fun z : Fin m → ℝ => φ z a) 0‖
  let R := 1 + ∑ a ∈ S, b a
  have hb (a : Leg Lattice Lattice) : 0 ≤ b a := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hR : 1 ≤ R := by dsimp [R]; linarith [Finset.sum_nonneg fun a (_ : a ∈ S) => hb a]
  refine ⟨R,hR,fun a => ⟨hs a,?_⟩⟩
  intro k hk
  by_cases ha : a ∈ S
  · have hj := Finset.single_le_sum
      (f := fun k => ‖iteratedFDeriv ℝ k (fun z : Fin m → ℝ => φ z a) 0‖)
      (fun k _ => norm_nonneg _) (Finset.mem_range.mpr (by omega : k < 17))
    exact hj.trans ((Finset.single_le_sum (f := b) (fun a _ => hb a) ha).trans
      (by dsimp [R]; linarith))
  · have hz : (fun z : Fin m → ℝ => φ z a) = fun _ => (0 : Amb n) := by
      funext z
      cases a with
      | pole => exact (ha (Finset.mem_insert_self _ _)).elim
      | out y =>
        have hy : y ∉ Periods.plane.ball X₀.M' Y := fun hy =>
          ha (Finset.mem_insert_of_mem (Finset.mem_union_left _
            (Finset.mem_image_of_mem _ hy)))
        simp [StepData.legs,legValue,hy]
      | noise y =>
        have hy : y ∉ (X).free B ∅ := fun hy =>
          ha (Finset.mem_insert_of_mem (Finset.mem_union_right _
            (Finset.mem_image_of_mem _ hy)))
        simp [StepData.legs,legValue,StepOn.noiseField,hy]
    rw [hz]
    exact ((LiftFlatScore.JetAt.const 16 (0 : Amb n) (0 : Fin m → ℝ)).norm_le k hk).trans
      (by simpa using zero_le_one.trans hR)

end SigmaModel.LowExpansionAux


