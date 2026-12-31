module

public import SigmaModel.Proofs.FieldLimit.Sobolev.SpinTests
public import SigmaModel.Proofs.FieldLimit.Sobolev.Pairing

/-! Identification of the dyadic spin path with its given cutoff version (L8297). -/

public section

open MeasureTheory Filter Set
open scoped SchwartzMap ENNReal NNReal Topology

namespace SigmaModel.FieldSobolev

open Bg Bg.DyadicNegativeSobolev FieldPaths

private theorem cell_average_eq {n : ℕ} {u : E2 → Amb n} {a : E2} {L : ℝ}
    {χ : E2 → ℝ} (hχu : Integrable fun x => χ x • u x)
    (l : ℕ) (i : CellIndex l) :
    toC (∫ x, cellTest a L χ l i x • u x) =
      (cellSide L l ^ 2)⁻¹ • ∫ x in dyadicCell a L l i, complexify n (χ x • u x) := by
  have he (x : E2) : cellTest a L χ l i x • u x =
      (dyadicCell a L l i).indicator (fun y =>
        (cellSide L l ^ 2)⁻¹ • (χ y • u y)) x := by
    by_cases hx : x ∈ dyadicCell a L l i
    · simp only [cellTest, indicator_of_mem hx, mul_smul]
    · simp [cellTest, hx]
  simp_rw [he]
  rw [integral_indicator (cell_measurable a L l i), integral_smul,
    ← complexify_apply, map_smul, (complexify n).integral_comp_comm hχu.integrableOn]

private theorem spin_pairing_eq {n : ℕ} {u : E2 → Amb n}
    {χ : E2 → ℝ} (g : 𝓢(E2, ℂ)) :
    (∫ x, g x • complexify n (χ x • u x)) = ∫ x, (g x * (χ x : ℂ)) • toC (u x) := by
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  change g x • complexify n (χ x • u x) = (g x * (χ x : ℂ)) • toC (u x)
  rw [map_smul, complexify_apply]
  apply PiLp.ext
  intro j
  simp only [PiLp.smul_apply, smul_eq_mul, RCLike.real_smul_eq_coe_mul]
  ac_rfl

/-- A path determined by all cutoff test pairings agrees almost surely with the
limit of the actual spin cell averages. -/
theorem identify_spin_cutoff {n R : ℕ} {β r B T α : ℝ} {h : E2 → ℝ}
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (q : ℝ≥0 → Ω → Config (Site R R) n)
    {a : E2} {L : ℝ} (hL : 0 < L) {χ : E2 → ℝ}
    (hχ : Integrable χ) (hs : ∀ x ∉ fourierSquare a L, χ x = 0)
    (X Y : Ω → PathSpace n α T)
    (hX : ∀ o, IsCutoffPath χ (anchoredField β r B h fun t => q t o) (X o))
    (U : ∀ l, CellIndex l → Ω → C(Icc 0 T, Amb n))
    (hU : ∀ l i o t, U l i o t =
      fieldAnchoredValue β r B h (cellTest a L χ l i) (fun u => q u o) t)
    (hlim : ∀ᵐ o ∂P, ∀ t (g : 𝓢(E2, ℂ)),
      Tendsto (fun l : ℕ => ∫ x, g x •
        spatialStep a L (l + 3) (fun i => toC (U (l + 3) i o t)) x)
        atTop (𝓝 ((Y o t).toDistr g))) :
    X =ᵐ[P] Y := by
  filter_upwards [hlim] with o ho
  apply ContinuousMap.ext
  intro t
  apply BesselPotentialSpace.ext
  apply DFunLike.ext
  intro g
  let u := anchoredField β r B h (fun s => q s o) t
  let f := fun x => complexify n (χ x • u x)
  have hχu : Integrable fun x => χ x • u x :=
    integrable_anchored_test β r B h (fun s => q s o) t hχ
  have hf : Integrable f := (complexify n).integrable_comp hχu
  have hfs : ∀ x ∉ fourierSquare a L, f x = 0 := by
    intro x hx
    simp [f, hs x hx]
  have h := tendsto_cell_pairing hL hf hfs g
  have hshift : Tendsto (fun l : ℕ => l + 3) atTop atTop :=
    tendsto_atTop_mono (fun l => Nat.le_add_right l 3) tendsto_id
  have h' := h.comp hshift
  have he (l : ℕ) (i : CellIndex l) : toC (U l i o t) =
      (cellSide L l ^ 2)⁻¹ • ∫ x in dyadicCell a L l i, f x := by
    rw [hU]
    exact cell_average_eq hχu l i
  have ht : Tendsto (fun l : ℕ => ∫ x, g x •
      spatialStep a L (l + 3) (fun i => toC (U (l + 3) i o t)) x)
      atTop (𝓝 (∫ x, g x • f x)) := by
    simpa only [he, Function.comp_def] using h'
  rw [hX o t g, ← spin_pairing_eq (u := u) (χ := χ) g]
  exact tendsto_nhds_unique ht (ho t g)

end SigmaModel.FieldSobolev
