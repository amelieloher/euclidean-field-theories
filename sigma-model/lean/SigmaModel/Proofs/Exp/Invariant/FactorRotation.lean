module

public import SigmaModel.Proofs.Exp.Invariant.TermsRotation

/-!
# WeightInvariant: rotation of the selected product (L1749–L1750)
-/

public section

open scoped Matrix

namespace SigmaModel.ExpInvariant

variable {n : ℕ} (h : Amb n ≃ₗᵢ[ℝ] Amb n)
variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']
variable {𝕜 : Type} [RCLike 𝕜] (X : StepOn 𝕜 n G G')
variable (s : StepState n G G')

local notation "sr" => rotateState h s

theorem profile_rot (q : Config G n) (V : Config G' n) (a : G' → Amb n)
    (e : EdgeOf G ⊕ G') :
    X.profile (rotConfig h q) (rotConfig h V) (fun Y => h (a Y)) e = X.profile q V a e := by
  cases e <;> simp [StepOn.profile, diff_rot, ← map_sub]

theorem att_rot (P : Finset G') : X.att sr P = X.att s P := by
  simp only [StepOn.att, turnSq_rot]

theorem choiceWeight_rot (A : G' → Option Lattice) (q : Config G n) (Y : G') :
    X.choiceWeight A (rotConfig h q) Y = X.choiceWeight A q Y := by
  unfold StepOn.choiceWeight
  have hm : X.g.mean (fun k => (rotConfig h q (X.T.siteOf X.g X.T' Y k) : Amb n)) =
      h (X.g.mean fun k => (q (X.T.siteOf X.g X.T' Y k) : Amb n)) := by
    simp only [StepGrid.mean, spin_rot, ← map_smul, ← map_sum]
  rw [hm, h.norm_map]

theorem markTests_rot (act : Finset (EdgeOf G)) (A : G' → Option Lattice) :
    X.markTests sr act A = X.markTests s act A := by
  classical
  have hc : X.chosen A (rotConfig h s.q) = fun Y => h (X.chosen A s.q Y) :=
    funext (chosen_rot h X A s.q)
  simp only [StepOn.markTests, hc, profile_rot, choiceWeight_rot, diff_rot,
    LinearIsometryEquiv.norm_map]

theorem assigned_rot (A : G' → Option Lattice) : X.assigned sr A = X.assigned s A := by
  classical
  have hc : X.chosen A (rotConfig h s.q) = fun Y => h (X.chosen A s.q Y) :=
    funext (chosen_rot h X A s.q)
  have hz : X.coord (rotConfig h s.V) (rotConfig h s.q) = fun x => h (X.coord s.V s.q x) :=
    funext (coord_rot h X s.V s.q)
  simp only [StepOn.assigned, hc, hz, energy_F_rot, energy_B_rot, energy_C_rot,
    energy_U_rot, energy_Z_rot, energy_N_rot, affineAt_rot, rowStat_rot,
    LinearIsometryEquiv.norm_map]

theorem marked_rot (act : Finset (EdgeOf G)) (A : G' → Option Lattice) :
    X.marked sr act A = X.marked s act A := by
  simp only [StepOn.marked, assigned_rot, markTests_rot, turnSq_rot, StepOn.parent,
    spin_rot, LinearIsometryEquiv.inner_map_map]

theorem factor_rot {r : ℕ} {δ κ : ℝ}
    (hf : X.F.IsRegular X.T r X.M X.u 32 δ)
    (hk : X.K.IsRegular X.T X.M X.u 32 κ) (l : StepLabel G G') :
    X.factor sr l = X.factor s l := by
  have hc : X.chosen (fun _ => none) (rotConfig h s.q) =
      fun Y => h (X.chosen (fun _ => none) s.q Y) :=
    funext (chosen_rot h X _ s.q)
  cases l <;> simp only [StepOn.factor, att_rot, hk.invariant, hc, profile_rot,
    turnSq_rot, expo_rot h X s hf]

theorem integrand_rot {r : ℕ} {δ κ : ℝ}
    (hf : X.F.IsRegular X.T r X.M X.u 32 δ)
    (hk : X.K.IsRegular X.T X.M X.u 32 κ) (B : Finset G')
    (C : Finset (StepLabel G G')) (V : Config G' n) (A : G' → Option Lattice) (q : Config G n) :
    X.integrand B C (rotConfig h V) A (rotConfig h q) = X.integrand B C V A q := by
  classical
  let s : StepState n G G' := ⟨B, StepOn.patternOf C, V, q⟩
  change ((X.marked (rotateState h s) _ A : ℝ) : 𝕜) *
    ∏ l ∈ C, X.factor (rotateState h s) l = _
  simp only [marked_rot, factor_rot h X s hf hk]
  rfl

theorem goodOutput_rot (C : Finset (StepLabel G G')) (V : Config G' n) :
    X.GoodOutput C (rotConfig h V) ↔ X.GoodOutput C V := by
  unfold StepOn.GoodOutput
  constructor <;> intro H l hl e he hm
  · specialize H l hl e he hm
    rwa [diff_rot, h.norm_map] at H
  · rw [diff_rot, h.norm_map]
    exact H l hl e he hm

end SigmaModel.ExpInvariant
