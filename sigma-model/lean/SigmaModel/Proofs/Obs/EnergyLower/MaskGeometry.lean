module

public import SigmaModel.Proofs.Exp.Energy.Masks
public import SigmaModel.Proofs.Obs.Energy.PrecisionKernel

/-! Comparison of a mask test with base-site distances (L1034–L1039, L1262). -/

public section

namespace SigmaModel.ObsEnergyLower

open EnergyLowerAt ObsEnergy

theorem place_le_base_add_one {H : Type} [AddCommGroup H] (T : Periods H)
    (e f : EdgeOf H) :
    T.placeDist (T.bondPlace e) (T.bondPlace f) ≤ T.dist e.1 f.1 + 1 := by
  have he := near_bond_base T e (T.bondPlace e)
  rw [place_self] at he
  have hf := near_bond_base T f (T.bondPlace f)
  rw [place_self] at hf
  have ht := place_triangle T (T.bondPlace e) (T.sitePlace e.1) (T.bondPlace f)
  rw [place_symm T (T.bondPlace e) (T.sitePlace e.1)] at ht
  have ht' := place_triangle T (T.sitePlace e.1) (T.sitePlace f.1) (T.bondPlace f)
  rw [sitePlace_dist] at ht'
  linarith

theorem mask_chord_growth {H : Type} [AddCommGroup H] {n : ℕ} (T : Periods H)
    (q : Config H n) {R u c : ℝ} (hR : 0 < R) (hu : 0 ≤ u) (hc : 2 / R ≤ c)
    (e : EdgeOf H) (hm : T.mask R u q e = 1) (f : EdgeOf H) :
    ‖T.diff q f‖ ≤ Real.exp (c * T.dist e.1 f.1) * (Real.exp (2 / R) * u) := by
  refine (mask_enabled_chord T q hu hR hm f).trans ?_
  have hd := place_le_base_add_one T e f
  have h₁ : 2 * T.placeDist (T.bondPlace e) (T.bondPlace f) / R ≤
      (2 / R) * T.dist e.1 f.1 + 2 / R := by
    have hh := mul_le_mul_of_nonneg_left hd (show 0 ≤ 2 / R by positivity)
    convert hh using 1 <;> ring
  have h₂ := mul_le_mul_of_nonneg_right hc (dist_nonneg T e.1 f.1)
  calc
    _ ≤ u * Real.exp (c * T.dist e.1 f.1 + 2 / R) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hu
    _ = _ := by rw [Real.exp_add]; ring

end SigmaModel.ObsEnergyLower
