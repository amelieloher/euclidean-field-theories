module

public import SigmaModel.Statements.Moves.Transport
public import SigmaModel.Proofs.Moves.NoiseFlow.SphereArc
public import SigmaModel.Proofs.Compact.LocalCentres.Pullback
public import SigmaModel.Proofs.Join.PathCalculus.SphereArc
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.MeanValue

/-! # CompactMoveLipschitz
P2:L1760, L5668. Compose the normalized extension with simultaneous site arcs.
-/

public section

open Set SigmaModel.Compact SigmaModel.CompactLocalCentres
open InnerProductGeometry

namespace SigmaModel
namespace CompactMoveLipschitz

private theorem extension_deriv {X E : Type*} [Fintype X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {F : Config X n → E} {C : ℝ}
    (hF : smoothBound F 1 C) {p : ℝ → X → Amb n}
    {v : X → Amb n} {t : ℝ} (hp : HasDerivAt p v t)
    (q : Config X n) (hq : p t = fun x => (q x : Amb n)) :
    ∃ d : E, HasDerivAt (fun r => normalizedExtension F (p r)) d t ∧
      ‖d‖ ≤ C * ‖v‖ := by
  have hchart : p t ∈ ambientChart (Set.univ : Set (Config X n)) := by
    rw [hq]
    exact ambientChart_coe _ q (mem_univ _)
  have hopen : IsOpen (ambientChart (Set.univ : Set (Config X n))) :=
    isOpen_ambientChart _ isOpen_univ
  have hd : DifferentiableAt ℝ (normalizedExtension F) (p t) :=
    (hF.1.contDiffAt (hopen.mem_nhds hchart)).differentiableAt (by simp)
  let L := fderiv ℝ (normalizedExtension F) (p t)
  have hL : ‖L‖ ≤ C := by
    change ‖fderiv ℝ (normalizedExtension F) (p t)‖ ≤ C
    rw [hq, ← norm_iteratedFDeriv_one]
    exact hF.2 q 1 le_rfl
  exact ⟨L v, hd.hasFDerivAt.comp_hasDerivAt t hp,
    (L.le_opNorm v).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg v))⟩

end CompactMoveLipschitz

open CompactMoveLipschitz in
theorem CompactMoveLipschitz.proof : CompactMoveLipschitz.Stmt := by
  classical
  intro X _ n hn E _ _ F C hC hF q q'
  have hdim : 1 < Module.finrank ℝ (Amb n) := by
    rw [finrank_euclideanSpace, Fintype.card_fin]
    omega
  have harc (x : X) :=
    exists_smooth_unit_arc (u := (q x : Amb n)) (v := (q' x : Amb n)) (by simp) (by simp)
      (fun _ => JoinPathCalculus.exists_unit_perpendicular hdim (by simp))
  choose g g' h₀ h₁ hg using harc
  let p (t : ℝ) (x : X) := g x t
  let v (t : ℝ) (x : X) := g' x t
  let r (t : ℝ) : Config X n :=
    fun x => ⟨g x t, Metric.mem_sphere.mpr (by rw [dist_zero_right, (hg x t).1])⟩
  have hr₀ : r 0 = q := funext fun x => Subtype.ext (h₀ x)
  have hr₁ : r 1 = q' := funext fun x => Subtype.ext (h₁ x)
  have hp (t : ℝ) : HasDerivAt p (v t) t := hasDerivAt_pi.mpr fun x => (hg x t).2.1
  have hext (t : ℝ) : normalizedExtension F (p t) = F (r t) :=
    normalizedExtension_coe F (r t)
  let chord (x : X) := ‖(q x : Amb n) - (q' x : Amb n)‖
  let D : ℝ := ⨆ x, chord x
  have hD : 0 ≤ D := Real.iSup_nonneg fun x => norm_nonneg _
  have hspeed (t : ℝ) : ‖v t‖ ≤ 2 * D := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun x => ?_
    calc
      ‖v t x‖ = angle (q x : Amb n) (q' x : Amb n) := (hg x t).2.2
      _ ≤ (Real.pi / 2) * chord x := angle_le_pi_div_two_mul_chord (by simp) (by simp)
      _ ≤ 2 * chord x :=
        mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (norm_nonneg _)
      _ ≤ 2 * D :=
        mul_le_mul_of_nonneg_left (le_ciSup (Finite.bddAbove_range chord) x) (by norm_num)
  have hd (t : ℝ) := extension_deriv hF (hp t) (r t) rfl
  choose d hderiv hnorm using hd
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ => (hderiv t).hasDerivWithinAt)
    (fun t _ => (hnorm t).trans (mul_le_mul_of_nonneg_left (hspeed t) hC))
  simpa only [hext, hr₀, hr₁, norm_sub_rev (F q') (F q),
    mul_left_comm C (2 : ℝ) D, ← mul_assoc] using h

end SigmaModel
