module

public import SigmaModel.Proofs.Step.LowExpansion.LegOrdinary
public import SigmaModel.Proofs.Step.LowExpansion.ReadSetup

/-! The compact chart domains for every short external configuration (L2036–L2038). -/

public section

namespace SigmaModel.LowExpansionAux

open Classical

variable {n : ℕ} {X₀ : StepData} {K J : ℝ} {k : ℕ} {Y : Lattice} {B : Finset Lattice}
  (P : PlaneInputs n X₀ K) (hK : 1 ≤ K) (hX : X₀.IsLarge k J)

local notation "X" => X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩
local notation "I" => X₀.shortIn n
local notation "Icut" => cutFormal (X₀.shortIn n) (X₀.M/1000)

theorem norm_tang_chord {n : ℕ} (p q : Sph n) :
    ‖tang (p : Amb n) (q : Amb n)‖ ≤ ‖(q : Amb n)-p‖ := by
  have hp : inner ℝ (p : Amb n) (p : Amb n) = 1 := by rw [real_inner_self_eq_norm_sq]; simp
  have he : tang (p : Amb n) (q : Amb n) =
      tang (p : Amb n) ((q : Amb n)-p) := by
    simp only [tang,inner_sub_right,hp,sub_smul,one_smul]
    abel
  rw [he]
  exact ExpSquareTangent.norm_tang_le p _

variable (Z : (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩).free B ∅ × Fin n → ℝ) (V : Config Lattice n)
  (hZ : Z ∈ (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩).calm B K)
  (hV : ∀ e ∈ Periods.plane.bondsIn (Periods.plane.ball X₀.M' Y),
    ‖Periods.plane.diff V e‖ < 4*X₀.u')

local notation "φ" => readLegs X₀ Y V (B := B) Z

include hK hX hZ hV in
theorem leg_value_bound (R : ℝ)
    (hR : (4*((3:ℝ)^8+8)+1)*X₀.big^9 ≤ R) :
    ∀ a, ‖φ a‖ ≤ R := by
  have hbig := hX.normal.big
  have heps : 0 ≤ X₀.eps⁻¹ := inv_nonneg.mpr (large_eps_pos hX).le
  have hR' : 1 ≤ R := (one_le_mul_of_one_le_of_one_le (by norm_num)
    (one_le_pow₀ hbig)).trans hR
  intro a
  cases a with
  | pole => simpa [readLegs,StepData.legs,legValue] using hR'
  | noise x =>
    have hp := calm_noise_norm X B hK (zero_le_one.trans hX.one_le_p) Z hZ x
    have hp' : X₀.p ≤ X₀.big := by unfold StepData.big; linarith [Nat.cast_nonneg (α := ℝ) X₀.M]
    have hb : X₀.big ≤ X₀.big^9 := by
      simpa using pow_le_pow_right₀ hbig (by decide : 1 ≤ 9)
    have hh : X₀.big^9 ≤ R := (le_mul_of_one_le_left (by positivity) (by norm_num)).trans hR
    exact hp.trans (hp'.trans (hb.trans hh))
  | out x =>
    by_cases hx : x ∈ Periods.plane.ball X₀.M' Y
    · simp only [readLegs,StepData.legs,legValue,hx,ite_true,norm_smul,Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (large_eps_pos hX).le)]
      calc
        _ ≤ X₀.eps⁻¹ * ‖(V x : Amb n)-V Y‖ :=
          mul_le_mul_of_nonneg_left (norm_tang_chord (V Y) (V x)) heps
        _ ≤ X₀.eps⁻¹ * (8*X₀.u'*X₀.M') :=
          mul_le_mul_of_nonneg_left (common_chord_read X₀ hX Y V hV x hx) heps
        _ ≤ X₀.eps⁻¹ * commonChordBudget X₀ := by
          apply mul_le_mul_of_nonneg_left _ heps
          unfold commonChordBudget rotationScale
          exact le_add_of_nonneg_left (by positivity [hX.ratioU.1.le.trans hX.ratioU.2.1])
        _ ≤ _ := (common_chord_scale X₀ hX).trans
          ((mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans hR)
    · simp [readLegs,StepData.legs,legValue,hx,zero_le_one.trans hR']

include P hK hX hZ hV in
theorem setup_values (R : ℝ) (hRK : K ≤ R)
    (hR : (4*((3:ℝ)^8+8)+1)*X₀.big^9 ≤ R)
    (hs : X₀.eps*R^6 ≤ 1/100) :
    ∀ t ∈ Set.Icc 0 X₀.eps, FormalInput.PathValues I φ t := by
  intro t ht
  obtain ⟨he,htan⟩ := actual_leg_conditions X₀ Y V ((X).noiseField B Z)
  have hsv : t*R^6 ≤ 1/100 := (mul_le_mul_of_nonneg_right ht.2 (by positivity)).trans hs
  exact FormalInput.path_values I φ P.stencil P.fieldMass (P.mass.mono hRK)
    (hK.trans hRK) ht.1 hsv he
    (fun y => leg_value_bound hK hX Z V hZ hV R hR (.out y))
    (fun x => leg_value_bound hK hX Z V hZ hV R hR (.noise x)) htan

end SigmaModel.LowExpansionAux




