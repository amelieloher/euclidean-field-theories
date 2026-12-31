module

public import SigmaModel.Defs.Stiff.Input
public import SigmaModel.Proofs.Compact.LocalCentres.Pullback
public import SigmaModel.Proofs.Compact.Quartic.Geometry
public import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# ConditionalInverse: coarse variation of a local centre field
P2:L1009–1015 and P2:L2559–2562.
-/

public section

namespace SigmaModel.ConditionalInverse

open Compact Stiff Filter
open scoped Topology

noncomputable section

variable {g : Grid} {d : ℕ}

private theorem single_direction_local_zero {S : Config g.Y (d+1) → Config g.X (d+1)}
    {τ : ℝ} {j : ℕ} (hS : g.LocalCentres τ j S) (V : Config g.Y (d+1))
    (x : g.X) (Y : g.Y) (hY : Y ∉ ball (g.index x) j) (u : Amb (d+1))
    (hd : DifferentiableAt ℝ (normalizedExtension (fun V' => (S V' x : Amb (d+1))))
      (fun Z => (V Z : Amb (d+1)))) :
    fderiv ℝ (normalizedExtension (fun V' => (S V' x : Amb (d+1)))) (fun Z => (V Z : Amb (d+1)))
      (Pi.single Y u) = 0 := by
  let F := normalizedExtension (fun V' => (S V' x : Amb (d+1)))
  let w : g.Y → Amb (d+1) := fun Z => V Z
  let e : g.Y → Amb (d+1) := Pi.single Y u
  have hf : HasDerivAt (fun t : ℝ => F (w + t • e)) (fderiv ℝ F w e) 0 :=
    hd.hasFDerivAt.hasLineDerivAt e
  have he : (fun t : ℝ => F (w + t • e)) =ᶠ[𝓝 0] fun _ => (S V x : Amb (d+1)) := by
    have hn (Z : g.Y) : ∀ᶠ t : ℝ in 𝓝 0, (w+t • e) Z ≠ 0 := by
      have hc : Continuous (fun t : ℝ => (w+t • e) Z) :=
        (continuous_apply Z).comp (by fun_prop)
      apply (isOpen_ne_fun hc continuous_const).mem_nhds
      change (w + (0 : ℝ) • e) Z ≠ 0
      rw [zero_smul, add_zero]
      exact norm_ne_zero_iff.mp (by change ‖(V Z : Amb (d+1))‖ ≠ 0; simp)
    filter_upwards [eventually_all.mpr hn] with t ht
    unfold F normalizedExtension
    rw [dite_eq_left ht]
    apply congrArg Subtype.val
    apply hS.2.1
    intro Z hZ
    have hne : Z ≠ Y := fun h => hY (h ▸ hZ)
    apply Subtype.ext
    change hat ((w+t • e) Z) = (V Z : Amb (d+1))
    rw [Pi.add_apply, Pi.smul_apply]
    have heZ : e Z = 0 := by
      change (Pi.single Y u : g.Y → Amb (d+1)) Z = 0
      exact Pi.single_eq_of_ne (M := fun _ : g.Y => Amb (d+1)) hne u
    rw [heZ, smul_zero, add_zero]
    simp [w, hat]
  have hz := he.deriv_eq
  rw [hf.deriv, deriv_const] at hz
  exact hz

/-- Finite-range locality allows the centre rate to be chosen before the radius of
the centre rule. Only the prefactor pays for the radius of the rule. -/
theorem centre_velocity {S : Config g.Y (d+1) → Config g.X (d+1)}
    {τ C a r : ℝ} {j : ℕ} (hS : g.LocalCentres τ j S) (hjet : g.CentreJetBound (4*τ) C a S 3)
    (hC : 0 ≤ C) (ha : 0 ≤ a) (hr : 0 ≤ r)
    (D : ConditionalData g d) (V : Config g.Y (d+1)) (w : g.Y → Amb (d+1))
    (hV : V ∈ chart (4*τ)) (x : g.X) :
    ∃ s : Amb (d+1), ‖s‖ ≤ C*Real.exp (2*r*j)*D.H r w x ∧
      HasDerivAt
        (fun t : ℝ => normalizedExtension (fun V' => (S V' x : Amb (d+1)))
          (fun Y => (V Y : Amb (d+1)) + t • w Y)) s 0 := by
  let F := normalizedExtension (fun V' => (S V' x : Amb (d+1)))
  let W := fun Y => (V Y : Amb (d+1))
  have hd : DifferentiableAt ℝ F W :=
    ((hS.2.2 x).contDiffAt ((CompactLocalCentres.isOpen_ambientChart _
      (CompactLocalCentres.isOpen_chart _)).mem_nhds
      (CompactLocalCentres.ambientChart_coe _ V hV))).differentiableAt (by simp)
  let A := fderiv ℝ F W
  refine ⟨A w, ?_, hd.hasFDerivAt.hasLineDerivAt w⟩
  have hsingle (Y : g.Y) (z : Amb (d+1)) (hz : ‖z‖ ≤ 1) :
      ‖A (Pi.single Y z)‖ ≤ C := by
    have h := hjet V hV x 1 (by decide) (by decide) ![Y] ![z] (fun i => by
      fin_cases i
      exact hz)
    have hdec : Real.exp (-a * diameter (Fin.cons (g.index x) ![Y])) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (by positivity))
    refine le_trans ?_ (mul_le_of_le_one_right hC hdec)
    convert h using 2
    rw [jet, iteratedFDeriv_one_apply]
    rfl
  have hbd (Y : g.Y) : ‖A (Pi.single Y (w Y))‖ ≤ C*‖w Y‖ := by
    by_cases hs : w Y = 0
    · simp [hs, Pi.single_zero]
    · let v := ‖w Y‖⁻¹ • w Y
      have hn := norm_ne_zero_iff.mpr hs
      have he : w Y = ‖w Y‖ • v := by rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
      have hunit : ‖v‖ = 1 := by
        simp [v, norm_smul, inv_mul_cancel₀ hn]
      rw [show (Pi.single Y (w Y) : g.Y → Amb (d+1)) = ‖w Y‖ • Pi.single Y v by
        rw [← Pi.single_smul, ← he], map_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg _),
        mul_comm C]
      exact mul_le_mul_of_nonneg_left (hsingle Y v hunit.le) (norm_nonneg _)
  have hsum : w = ∑ Y, Pi.single Y (w Y) := by
    funext x
    simp [Pi.single_apply]
  conv_lhs => rw [hsum, map_sum]
  refine (norm_sum_le ..).trans ?_
  unfold ConditionalData.H
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro Y _
  by_cases hY : Y ∈ ball (g.index x) j
  · have hdY : (siteDist (g.index x) Y : ℝ) ≤ 2*j := by
      exact_mod_cast CompactQuartic.ball_dist_le (g.index x) Y j hY
    refine (hbd Y).trans ?_
    have hrate : (1 : ℝ) ≤ Real.exp (2*r*j) * Real.exp (-r * siteDist (g.index x) Y) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      nlinarith [mul_le_mul_of_nonneg_left hdY hr]
    calc
      _ ≤ C*‖w Y‖ * (Real.exp (2*r*j) * Real.exp (-r * siteDist (g.index x) Y)) :=
        le_mul_of_one_le_right (mul_nonneg hC (norm_nonneg _)) hrate
      _ = _ := by ring
  · rw [show A (Pi.single Y (w Y)) = 0 from single_direction_local_zero hS V x Y hY _ hd]
    exact (norm_zero : ‖(0 : Amb (d+1))‖ = 0).trans_le (by positivity)

end

end SigmaModel.ConditionalInverse
