module

public import Phi44.Defs.S8a.Symbols
public import Phi44.Defs.P1.LatticeOps
import Phi44.Proofs.S8b.Coef.ScaledMoments
import Phi44.Proofs.S7.RefZ4Limit.Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparing displacement moments through shortest representatives

A pointwise comparison of the lifted kernels gives the comparison of their
displacement moments after summation. The missing lattice displacements
give an exponentially small tail (paper lines 2146–2150 and 2168).
-/

open Finset Real

namespace Phi44.Proofs

private theorem coef_torusLift_injective (N : ℕ) [NeZero N] :
    Function.Injective (torusLift (N := N)) := by
  intro x y he
  funext i
  exact ZMod.injective_valMinAbs (congrFun he i)

private theorem coef_torusLift_close_mem {N : ℕ} [NeZero N] (z : Site)
    (hz : siteNorm z < (N : ℝ) / 2) : z ∈ (univ : Finset (TorusSite N)).image torusLift := by
  classical
  refine mem_image.mpr ⟨refZ4Reduce N z, mem_univ _, refZ4_torusLift_reduce z ?_⟩
  intro i
  have hh := (refZ4_abs_le_siteNorm z i).trans_lt hz
  rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm, ← Int.cast_abs] at hh
  exact_mod_cast hh

/-- If the torus kernel and the lattice kernel agree up to a localized error
on shortest representatives, their weighted sums differ by that error and
an exponentially small tail. The scale may vary with the level. -/
public theorem coef_shortest_moment_comparison {a : ℝ} (ha : 0 < a) (p : ℕ) :
    ∃ C > (0 : ℝ), ∀ (N : ℕ) [NeZero N] (L A E : ℝ), 1 ≤ L → 0 ≤ A → 0 ≤ E →
      ∀ (F : TorusSite N → ℝ) (K : Site → ℝ),
      (∀ z, |K z| ≤ A * exp (-a * (siteNorm z / L))) →
      (∀ y, |F y - K (torusLift y)| ≤ E * exp (-a * (siteNorm (torusLift y) / L))) →
      |(∑ y, ((torusLift y) 0 : ℝ) ^ p * F y) - ∑' z : Site, (z 0 : ℝ) ^ p * K z| ≤
        C * L ^ (p + 4) * (E + A * exp (-(a / 8) * (N / L))) := by
  classical
  obtain ⟨C, hC, hCmom⟩ := coef_scaled_lattice_moment ha p
  refine ⟨C, hC, ?_⟩
  intro N _ L A E hL hA hE F K hK hdiff
  let R : Finset Site := univ.image (torusLift (N := N))
  let g (z : Site) := (z 0 : ℝ) ^ p * K z
  obtain ⟨hg, _, htail⟩ := hCmom L A ((N : ℝ) / 2) hL hA (by positivity) K hK
  have hR : ∑ y : TorusSite N, g (torusLift y) = ∑ z ∈ R, g z := by
    exact (sum_image (fun _ _ _ _ h => coef_torusLift_injective N h)).symm
  have hT : |(∑ z ∈ R, g z) - ∑' z, g z| ≤ C * A * L ^ (p + 4) * exp (-(a / 8) * (N / L)) := by
    rw [← hg.sum_add_tsum_subtype_compl (s := R), sub_add_cancel_left, abs_neg]
    let T (z : Site) := if (N : ℝ) / 2 ≤ siteNorm z then |g z| else 0
    have hTs : Summable T := hg.abs.of_nonneg_of_le
      (fun z => by dsimp [T]; split_ifs <;> positivity)
      (fun z => by dsimp [T]; split_ifs <;> first | exact le_rfl | exact abs_nonneg _)
    have hEq (z : {z : Site // z ∉ R}) : |g z.1| = T z.1 := by
      have hh : (N : ℝ) / 2 ≤ siteNorm z.1 :=
        le_of_not_gt fun h => z.2 (coef_torusLift_close_mem z.1 h)
      simp [T, hh]
    have hgs : Summable (fun z : {z : Site // z ∉ R} => g z.1) :=
      hg.comp_injective Subtype.val_injective
    calc
      _ ≤ ∑' z : {z : Site // z ∉ R}, |g z.1| := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f := fun z : {z : Site // z ∉ R} => g z.1) hgs.norm
      _ = ∑' z : {z : Site // z ∉ R}, T z.1 := tsum_congr hEq
      _ ≤ ∑' z : Site, T z := tsum_comp_le_tsum_of_inj hTs
        (fun z => by dsimp [T]; split_ifs <;> positivity) Subtype.val_injective
      _ ≤ _ := by
        change ∑' z, T z ≤ _ at htail
        rw [show -(a / 4) * ((N : ℝ) / 2 / L) = -(a / 8) * (N / L) by ring] at htail
        exact htail
  let H (z : Site) := E * exp (-a * (siteNorm z / L))
  have hH z : |H z| ≤ E * exp (-a * (siteNorm z / L)) := by
    rw [abs_of_nonneg (by dsimp [H]; positivity)]
  obtain ⟨hHs, hHtot, _⟩ := hCmom L E 0 hL hE le_rfl H hH
  have hlocal :
      |(∑ y, ((torusLift y) 0 : ℝ) ^ p * F y) - ∑ y : TorusSite N, g (torusLift y)| ≤
        C * E * L ^ (p + 4) := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hh (y : TorusSite N) :
        |((torusLift y) 0 : ℝ) ^ p * F y - g (torusLift y)| ≤
          |((torusLift y) 0 : ℝ) ^ p * H (torusLift y)| := by
      dsimp only [g]
      rw [← mul_sub, abs_mul, abs_mul, abs_of_nonneg (by dsimp [H]; positivity : 0 ≤ H (torusLift y))]
      exact mul_le_mul_of_nonneg_left (hdiff y) (abs_nonneg _)
    refine (sum_le_sum fun y _ => hh y).trans ?_
    have hw := (tsum_comp_le_tsum_of_inj hHs.abs (fun _ => abs_nonneg _) (coef_torusLift_injective N)).trans hHtot
    simpa only [tsum_fintype, Function.comp_apply] using hw
  have hh := abs_sub_le (∑ y, ((torusLift y) 0 : ℝ) ^ p * F y)
    (∑ y : TorusSite N, g (torusLift y)) (∑' z, g z)
  refine hh.trans ((add_le_add hlocal (hR ▸ hT)).trans_eq ?_)
  ring

end Phi44.Proofs
