module

public import SigmaModel.Proofs.Step.Orbit.RelativeExpansion
public import SigmaModel.Proofs.Step.Orbit.SampleLinearization
public import SigmaModel.Proofs.Step.Orbit.ChartBudget
public import SigmaModel.Proofs.Step.Long.Chart

/-! The relative-coordinate expansion as a single weighted field jet, with exact
readout of the old term (L1831–L1835 and L1842). -/

public section

namespace SigmaModel.Orbit

open LiftFlatScore Filter MovedLongAux DensityTransferBound
open scoped Topology

theorem sample_array_expansion (n r : ℕ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ {D G 𝕜 : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [AddCommGroup G]
        [RCLike 𝕜] (T : Periods G) (x : G) (Q : Finset G) (E : Finset (EdgeOf G))
        (f : Config G n → 𝕜) (q p e : D → Config G n) (e₀ : Sph n)
        (noise : G → Amb n) (u N A : ℝ),
      0 < u → u ≤ 1 → A ≤ δ → T.IsTermAt r u x Q E f N →
      let I := T.sites E
      let w := fun y => min 1 (u * (1 + (T.graphDist y x : ℝ)) ^ 8)
      (∀ y ∈ I,
        LiftFlatScore.JetAt r (fun t => (p t y : Amb n) - e₀) 0 A ∧
        LiftFlatScore.JetAt r (fun t => (e t y : Amb n) - e₀) 0 A ∧ ‖noise y‖ ≤ A ∧
        (fun t => (q t y : Amb n)) =ᶠ[𝓝 0] fun t =>
          (chartSpin (e t y) (tang (e t y : Amb n) ((p t y : Amb n) + noise y)) : Amb n)) →
      let z := fun t (i : I) => (w i)⁻¹ • tang (e₀ : Amb n)
        (poleRotation (q t x) e₀ (q t i : Amb n))
      let v := fun t (i : I) => (w i)⁻¹ • tang (e₀ : Amb n) ((p t i : Amb n) - p t x)
      let g := fun i : I => (w i)⁻¹ • tang (e₀ : Amb n) (noise i - noise x)
      LiftFlatScore.JetAt r (fun t => z t - v t - g) 0 (C * A ^ 2 / u) ∧
      (fun t => f (q t)) =ᶠ[𝓝 0] fun t => f (anchoredChart I e₀ w (z t)) := by
  classical
  obtain ⟨δ, J, hδ, hJ, hlin⟩ := sample_linearization r
  obtain ⟨R, hR, hrel⟩ := relative_coordinate_expansion n r
  let B := 2 + J
  have hB : 0 < B := by dsimp [B]; positivity
  have hδ' : 0 < (4 * B)⁻¹ := by positivity
  let C := R * B ^ 2 + 2 * J
  refine ⟨min δ (4 * B)⁻¹, C, lt_min hδ hδ', by dsimp [C]; positivity, ?_⟩
  intro D G 𝕜 _ _ _ _ T x Q E f q p e e₀ noise u N A hu hu1 hA hf I w hfield z v g
  have hx : x ∈ I := hf.supp.1
  have hA0 : 0 ≤ A := (hfield x hx).1.nonneg
  have hAb : B * A ≤ 1 / 4 := by
    have hA' : A ≤ 1 / (4 * B) := by
      simpa only [one_div] using hA.trans (min_le_right δ ((4 * B)⁻¹))
    have h := (le_div_iff₀ (show 0 < 4 * B by positivity)).mp hA'
    linarith
  have hA1 : A ≤ 1 := by dsimp [B] at hAb; nlinarith
  let err (y : G) (t : D) := (q t y : Amb n) - p t y - tang (e₀ : Amb n) (noise y)
  have herr (y : G) (hy : y ∈ I) : LiftFlatScore.JetAt r (err y) 0 (J * A ^ 2) := by
    obtain ⟨hp, he, hn, hq⟩ := hfield y hy
    exact (hlin (fun t => e t y) (fun t => p t y) e₀ (noise y) 0 A
      (hA.trans (min_le_left _ _)) he hp hn).congr (by
      filter_upwards [hq] with t ht
      dsimp [err]
      rw [ht])
  have hq (y : G) (hy : y ∈ I) :
      LiftFlatScore.JetAt r (fun t => (q t y : Amb n) - e₀) 0 (B * A) := by
    have hn := (tang_norm_le e₀ (noise y)).trans (hfield y hy).2.2.1
    change ‖tang (e₀ : Amb n) (noise y)‖ ≤ A at hn
    have heq : (fun t => (q t y : Amb n) - e₀) = fun t =>
        ((p t y : Amb n) - e₀) + tang (e₀ : Amb n) (noise y) + err y t := by
      funext t
      dsimp [err]
      abel
    rw [heq]
    refine (((hfield y hy).1.add (LiftFlatScore.JetAt.const _ _ _)).add
      (herr y hy)).mono ?_
    dsimp [B]
    nlinarith [mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hA0 hA1) hJ.le]
  have hw (i : I) : u ≤ w i := le_min hu1
    (le_mul_of_one_le_right hu.le (one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _))))
  have hw0 (i : I) : 0 < w i := hu.trans_le (hw i)
  have hrel' (i : I) := hrel e₀ (fun t => q t x) (fun t => q t i)
    (fun t => (p t x : Amb n)) (fun t => (p t i : Amb n))
    (tang (e₀ : Amb n) (noise x)) (tang (e₀ : Amb n) (noise i))
    0 (B * A) (J * A ^ 2) hAb (hq x hx) (hq i i.property) (herr x hx) (herr i i.property)
  have hnoise (i : I) : tang (e₀ : Amb n) (tang (e₀ : Amb n) (noise i) -
      tang (e₀ : Amb n) (noise x)) = tang (e₀ : Amb n) (noise i - noise x) := by
    change tangL (e₀ : Amb n) (tangL (e₀ : Amb n) (noise i) -
      tangL (e₀ : Amb n) (noise x)) = _
    rw [← map_sub, tangL_idem]
    rfl
  constructor
  · apply pi_budget (by dsimp [C]; positivity)
    intro i
    have h := (hrel' i).1.smul ((w i)⁻¹)
    rw [hnoise i] at h
    have hEq : (fun t => (z t - v t - g) i) = fun t =>
        (w i)⁻¹ • (tang (e₀ : Amb n) (poleRotation (q t x) e₀ (q t i : Amb n)) -
          tang (e₀ : Amb n) ((p t i : Amb n) - p t x) -
            tang (e₀ : Amb n) (noise i - noise x)) := by
      funext t
      simp only [z, v, g, Pi.sub_apply, smul_sub]
    rw [hEq]
    refine h.mono ?_
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hw0 i))]
    calc
      _ = (w i)⁻¹ * (C * A ^ 2) := by dsimp [C]; ring
      _ ≤ u⁻¹ * (C * A ^ 2) :=
        mul_le_mul_of_nonneg_right (inv_anti₀ hu (hw i)) (by dsimp [C]; positivity)
      _ = _ := by rw [div_eq_mul_inv]; ring
  · have hE (i : I) : ∀ᶠ t in 𝓝 0,
        anchoredChart I e₀ w (z t) i = rotSpin (poleRotation (q t x) e₀) (q t i) := by
      filter_upwards [(hrel' i).2] with t ht
      unfold anchoredChart
      rw [dite_eq_left i.property]
      have heq : w i • tang (e₀ : Amb n) (z t i) =
          tang (e₀ : Amb n) (poleRotation (q t x) e₀ (q t i : Amb n)) := by
        change w i • tangL (e₀ : Amb n) ((w i)⁻¹ •
          tangL (e₀ : Amb n) (poleRotation (q t x) e₀ (q t i : Amb n))) = _
        rw [map_smul, tangL_idem, smul_smul, mul_inv_cancel₀ (hw0 i).ne', one_smul]
        rfl
      rw [heq]
      exact ht
    filter_upwards [eventually_all.mpr hE] with t ht
    rw [← hf.invariant (poleRotation (q t x) e₀) (q t)]
    apply hf.isLocal
    intro y hy
    exact (ht ⟨y, hy⟩).symm

end SigmaModel.Orbit
