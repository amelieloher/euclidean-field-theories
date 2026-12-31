module

public import Phi44.Defs.S7.ReferenceZ4
import Phi44.Proofs.S7.RefZ4Limit.Geometry
import Phi44.Proofs.S7.RefZ4Limit.Periodize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Summing exponentials on the coarse mesh

A shortest torus lift puts the center within one mesh width of a lattice
point. This gives uniform bounds for the row and site sums used at paper
lines 1748 and 1758.
-/

namespace Phi44.Proofs.Z4Totals

private theorem shortest_norm_le_side (s : ℕ) [NeZero s] (r : TorusSite s) :
    siteNorm (torusLift r) ≤ s := by
  apply (Real.sqrt_le_left (Nat.cast_nonneg _)).mpr
  calc
    _ ≤ ∑ _ : Fin 4, ((s : ℝ) / 2) ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← sq_abs]
      apply pow_le_pow_left₀ (abs_nonneg _)
      have hh := ZMod.valMinAbs_mem_Ioc (r i)
      have h₁' : -(s : ℝ) ≤ ((r i).valMinAbs : ℝ) * 2 := by exact_mod_cast hh.1.le
      have h₂' : ((r i).valMinAbs : ℝ) * 2 ≤ s := by exact_mod_cast hh.2
      have h₁ : -((s : ℝ) / 2) ≤ (torusLift r i : ℝ) := by
        dsimp only [torusLift]
        linarith only [h₁']
      have h₂ : (torusLift r i : ℝ) ≤ (s : ℝ) / 2 := by
        dsimp only [torusLift]
        linarith only [h₂']
      exact abs_le.mpr ⟨h₁, h₂⟩
    _ = _ := by norm_num; ring

/-- An exponential on the coarse mesh has uniformly bounded row sums. -/
public theorem mesh_exp_sum {a : ℝ} (ha : 0 < a) :
    ∃ B > (0 : ℝ), ∀ (s : ℕ) [NeZero s] (x : Site),
      Summable (fun y : Site => Real.exp (-a * (siteNorm (x - (s : ℤ) • y) / (s : ℝ)))) ∧
      ∑' y : Site, Real.exp (-a * (siteNorm (x - (s : ℤ) • y) / (s : ℝ))) ≤ B := by
  let G (y : Site) := Real.exp (-a * siteNorm y)
  have hG : Summable G := by simpa only [G, sub_zero] using refZ4_exp_summable ha 0
  let B := Real.exp a * ∑' y, G y
  have hG₀ : 0 < ∑' y, G y := hG.tsum_pos (fun _ => Real.exp_nonneg _) 0 (Real.exp_pos _)
  refine ⟨B, by dsimp [B]; positivity, ?_⟩
  intro s _ x
  have hs : (0 : ℝ) < s := Nat.cast_pos.mpr (NeZero.pos s)
  let r : TorusSite s := fun i => (x i : ZMod s)
  have hdvd (i : Fin 4) : (s : ℤ) ∣ x i - torusLift r i := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub]
    change r i - (torusLift r i : ZMod s) = 0
    simp [torusLift]
  let u : Site := fun i => (x i - torusLift r i) / (s : ℤ)
  have hu : (s : ℤ) • u = x - torusLift r := by
    funext i
    exact Int.mul_ediv_cancel' (hdvd i)
  let E (y : Site) := Real.exp (-a * (siteNorm (x - (s : ℤ) • y) / (s : ℝ)))
  let F (y : Site) := Real.exp a * G (y - u)
  have hF : Summable F := (hG.comp_injective (sub_left_injective (b := u))).mul_left _
  have hdom y : E y ≤ F y := by
    have hh := refZ4_siteNorm_sub_le ((s : ℤ) • y) x ((s : ℤ) • u)
    rw [← smul_sub, refZ4_siteNorm_smul, refZ4_siteNorm_sub_comm ((s : ℤ) • y) x, hu, sub_sub_cancel] at hh
    have hr := shortest_norm_le_side s r
    have h := (le_div_iff₀ hs).mpr (show siteNorm (y - u) * (s : ℝ) ≤
        siteNorm (x - (s : ℤ) • y) + s from by nlinarith only [hh, hr])
    have h' : siteNorm (y - u) ≤ siteNorm (x - (s : ℤ) • y) / (s : ℝ) + 1 := by
      simpa only [add_div, div_self hs.ne'] using h
    dsimp only [E, F, G]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left h' ha.le]
  have hE : Summable E := hF.of_nonneg_of_le (fun _ => Real.exp_nonneg _) hdom
  refine ⟨hE, (hE.tsum_le_tsum hdom hF).trans_eq ?_⟩
  rw [tsum_mul_left]
  congr 1
  exact (Equiv.subRight u).tsum_eq G

/-- The site sum of the same exponential is bounded by the mesh sum times
the number of sites in a mesh cell. -/
public theorem scaled_exp_sum {a : ℝ} (ha : 0 < a) :
    ∃ B > (0 : ℝ), ∀ (s : ℕ) [NeZero s],
      Summable (fun z : Site => Real.exp (-a * (siteNorm z / (s : ℝ)))) ∧
      ∑' z : Site, Real.exp (-a * (siteNorm z / (s : ℝ))) ≤ (s : ℝ) ^ 4 * B := by
  obtain ⟨B, hB, hmesh⟩ := mesh_exp_sum ha
  refine ⟨B, hB, fun s _ => ?_⟩
  let G (z : Site) := Real.exp (-a * (siteNorm z / (s : ℝ)))
  have hs : (0 : ℝ) < s := Nat.cast_pos.mpr (NeZero.pos s)
  have hG : Summable G := by
    refine (refZ4_exp_summable (div_pos ha hs) 0).congr fun z => ?_
    rw [sub_zero]
    unfold G
    congr 1
    ring
  refine ⟨hG, ?_⟩
  change (∑' z, G z) ≤ _
  rw [← refZ4_tsum_tile (M := s) G hG]
  calc
    _ ≤ ∑ _ : TorusSite s, B := Finset.sum_le_sum fun r _ => by
      have hh := (hmesh s (torusLift r)).2
      rw [← (Equiv.neg Site).tsum_eq (fun z => G (torusLift r + (s : ℤ) • z))]
      simpa only [Equiv.neg_apply, smul_neg, ← sub_eq_add_neg, G] using hh
    _ = _ := by simp [TorusSite, ZMod.card]

end Phi44.Proofs.Z4Totals
