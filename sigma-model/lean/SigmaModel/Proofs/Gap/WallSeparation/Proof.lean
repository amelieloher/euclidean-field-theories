module

public import SigmaModel.Statements.Gap.OpeningParts
public import SigmaModel.Proofs.Gap.Annulus.Vertex
public import SigmaModel.Proofs.Gap.RatioUpgrade.Variation
public import SigmaModel.Proofs.Gap.WallSeparation.Union
public import SigmaModel.Proofs.Gap.WallSeparation.Geometry
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# GapWallSeparation: separation of `D` from the walls (P2:L5912–5921)

Three uses of the parallel separation (l.gap.parallel, a field of `Family.regular`): `D ∪ W₁`
from `W₂` and `W₁` from `W₂` horizontally, `D` from `W₁` vertically, all at distance
`g = ⌈A₁ log r⌉` with `A₁ = (2α+M)/c` and `c` the decay rate. The radius is large enough that
`g ≤ r/4`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

open Gap

namespace GapWallSeparation

/-- For large `r` the wall width is positive and at most `r/4`. -/
private theorem width_bounds {A₁ : ℝ} (hA₁ : 0 < A₁) {r : ℕ} (hr4 : 4 ≤ r)
    (hr : (8*A₁+4)^2 ≤ (r : ℝ)) : 1 ≤ ⌈A₁ * Real.log r⌉₊ ∧ ⌈A₁ * Real.log r⌉₊ ≤ r/4 := by
  have hr1 : (1 : ℝ) < r := by exact_mod_cast (show 1 < r by omega)
  have hr0 : (0 : ℝ) ≤ r := by positivity
  have hlog : 0 < Real.log r := Real.log_pos hr1
  refine ⟨Nat.one_le_iff_ne_zero.mpr
    (Nat.ceil_pos.mpr (mul_pos hA₁ hlog)).ne', ?_⟩
  set s := Real.sqrt r with hs
  have hss : s * s = r := Real.mul_self_sqrt hr0
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsbig : 8*A₁+4 ≤ s := Real.le_sqrt_of_sq_le hr
  have hlogs : Real.log r ≤ 2 * s := by
    have h := Real.log_le_rpow_div hr0 (show (0 : ℝ) < 1/2 by norm_num)
    rw [← Real.sqrt_eq_rpow] at h
    linarith
  have h4 : (4 : ℝ) * ⌈A₁ * Real.log r⌉₊ < r := by
    have h1 := Nat.ceil_lt_add_one (mul_nonneg hA₁.le hlog.le)
    have h2 : A₁ * Real.log r ≤ A₁ * (2*s) := mul_le_mul_of_nonneg_left hlogs hA₁.le
    have h3 : (8*A₁+4) * s ≤ s * s := mul_le_mul_of_nonneg_right hsbig hs0
    linarith
  have h5 : 4 * ⌈A₁ * Real.log r⌉₊ < r := by exact_mod_cast h4
  omega

/-- The bound of one parallel separation at distance `⌈A₁ log r⌉` in a square of side `l`,
P2:L5919–5920. -/
private theorem scalar_bound {C c A α M : ℝ} (hC : 0 < C) (hc : 0 < c) (hA : 1 ≤ A) (hα : 1 ≤ α)
    (hM : 1 ≤ M) {r l : ℕ} (hr : 1 ≤ r) (hl : (l : ℝ) ≤ A*(r:ℝ)^α + 2*r) :
    C * (2+(l:ℝ))^2 * Real.exp (-c * ⌈(2*α+M)/c * Real.log r⌉₊) ≤
      C * (A+4)^2 * (r:ℝ)^(-M) := by
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < r := by linarith
  have hrα : (r : ℝ) ≤ (r:ℝ)^α := by
    simpa using Real.rpow_le_rpow_of_exponent_le hr1 hα
  have hl' : 2 + (l:ℝ) ≤ (A+4) * (r:ℝ)^α := by linarith
  have hsq : (2+(l:ℝ))^2 ≤ (A+4)^2 * (r:ℝ)^(2*α) := by
    have h := pow_le_pow_left₀ (by positivity) hl' 2
    rwa [mul_pow, ← Real.rpow_mul_natCast hr0.le, Nat.cast_two, mul_comm α] at h
  have hexp : Real.exp (-c * ⌈(2*α+M)/c * Real.log r⌉₊) ≤ (r:ℝ)^(-(2*α+M)) := by
    rw [Real.rpow_def_of_pos hr0]
    refine Real.exp_le_exp.mpr ?_
    have h := mul_le_mul_of_nonneg_left (Nat.le_ceil ((2*α+M)/c * Real.log r)) hc.le
    have he : c * ((2*α+M)/c * Real.log r) = (2*α+M) * Real.log r := by field_simp
    linarith
  calc _ ≤ C * ((A+4)^2 * (r:ℝ)^(2*α)) * (r:ℝ)^(-(2*α+M)) := by gcongr
    _ = C * (A+4)^2 * ((r:ℝ)^(2*α) * (r:ℝ)^(-(2*α+M))) := by ring
    _ = _ := by
        rw [← Real.rpow_add hr0]
        congr 2
        ring

end GapWallSeparation

/-- P2:L5912–5921. -/
theorem GapWallSeparation.proof : GapWallSeparation.Stmt := by
  intro X _ _ F hF A α M hA hα hM
  obtain ⟨C, c, hC, hc, hreg⟩ := hF
  have hA₁ : 0 < (2*α+M)/c := div_pos (by linarith) hc
  refine ⟨(2*α+M)/c, 3 * (C * (A+4)^2), hA₁, by positivity,
    max 4 ⌈(8*((2*α+M)/c)+4)^2⌉₊, le_max_left _ _, ?_⟩
  intro j r hr D hD hw hlong
  have hr4 : 4 ≤ r := (le_max_left _ _).trans hr
  have hrbig : (8*((2*α+M)/c)+4)^2 ≤ (r : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hr)
  obtain ⟨hg1, hgu⟩ := GapWallSeparation.width_bounds hA₁ hr4 hrbig
  set g := ⌈(2*α+M)/c * Real.log r⌉₊ with hg
  have huv : r/4 ≤ 3*r/4 := by omega
  have hlongw : 1 ≤ D.longest := le_trans hD.1 (le_max_left _ _)
  have hlw : D.longest + 2*(3*r/4) ≤ (F j).w := by omega
  have hinc := (hreg j).2.1
  have hpar := (hreg j).2.2
  have : IsProbabilityMeasure (F j).law :=
    GapAnnulus.Bounded.isProbability_law ⟨C, hinc.1⟩
  -- one parallel separation
  have hsep : ∀ S T : (F j).Sites,
      S ∪ T ⊆ D.sites ∪ (GapWallSeparation.lower D (r/4) (3*r/4) ∪
        GapWallSeparation.upper D (r/4) (3*r/4) g) →
      CountBandsSeparated g S T →
      jointTV (F j).law S T ≤ ENNReal.ofReal (C * (A+4)^2 * (r:ℝ)^(-M)) := by
    intro S T hsub hbands
    have h := hpar S T (GapPairsFail.disjoint_of_bands hg1 hbands)
      (D.origin - (((3*r/4 : ℕ) : ZMod (F j).w), ((3*r/4 : ℕ) : ZMod (F j).w)))
      (D.longest + 2*(3*r/4)) g (by omega) hlw hg1
      (hsub.trans (GapWallSeparation.subset_square D _ _ g huv)) hbands
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    refine GapWallSeparation.scalar_bound hC hc hA hα hM (by omega) ?_
    have hv : 2 * ((3*r/4 : ℕ) : ℝ) ≤ 2 * r := by
      exact_mod_cast (show 2 * (3*r/4) ≤ 2 * r by omega)
    push_cast
    linarith
  have h₁ := hsep (D.sites ∪ GapWallSeparation.lower D (r/4) (3*r/4))
    (GapWallSeparation.upper D (r/4) (3*r/4) g)
    (Finset.union_assoc _ _ _).subset
    (GapWallSeparation.bands_upper D hD _ _ g g le_rfl (by omega) (by omega))
  have h₂ := hsep D.sites (GapWallSeparation.lower D (r/4) (3*r/4))
    (Finset.union_subset_union_right Finset.subset_union_left)
    (GapWallSeparation.bands_lower D hD _ _ g hgu (by omega) (by omega))
  have h₃ := (GapRatioUpgrade.jointTV_mono (F j).law
    (Finset.subset_union_right (s₁ := D.sites)
      (s₂ := GapWallSeparation.lower D (r/4) (3*r/4)))
    (subset_refl (GapWallSeparation.upper D (r/4) (3*r/4) g))).trans h₁
  rw [GapWallSeparation.openingWalls_eq]
  refine (GapWallSeparation.jointTV_union_le _ _ _ _).trans
    ((add_le_add (add_le_add h₁ h₂) h₃).trans_eq ?_)
  have h0 : 0 ≤ C * (A+4)^2 * (r:ℝ)^(-M) := by positivity
  rw [← ENNReal.ofReal_add h0 h0, ← ENNReal.ofReal_add (add_nonneg h0 h0) h0]
  congr 1
  ring

end SigmaModel
