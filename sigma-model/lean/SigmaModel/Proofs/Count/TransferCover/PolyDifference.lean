module

public import SigmaModel.Defs.Step.Restore
public import SigmaModel.Proofs.Count.TransferCover.PolyMagnitude
public import SigmaModel.Proofs.Count.TransferCover.FiberDifference

/-! Absolute polynomial counterterm differences after grouping by the
literal support and graph keys (L7017–L7019, L7071). -/

public section

namespace SigmaModel.CountTransferCover

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

private noncomputable def polyKey (R : Restoration 𝕜 n) (Y : Lattice)
    {h : ℕ} (r : Fin h → Site 0 0 × Site 0 0) :
    Finset Lattice × Finset (EdgeOf Lattice) :=
  (Periods.plane.sites (R.graph Y r), R.graph Y r)

private theorem poly_order_grouped (R : Restoration 𝕜 n) (B : 𝕜) (Y : Lattice)
    (p : ℕ × ℕ) (k : Finset Lattice × Finset (EdgeOf Lattice)) (V : Config Lattice n) :
    B ^ ((p.2 : ℤ) - p.1) * ((∑' r : Fin p.2 → Site 0 0 × Site 0 0,
      if Periods.plane.sites k.2 = k.1 ∧ R.graph Y r = k.2 then
        R.poly p.1 p.2 r * polyTermOn R.sym r (toPlane Y) (Periods.plane.extend V)
      else 0 : ℝ) : 𝕜) =
      ∑' r, if polyKey R Y r = k then B ^ ((p.2 : ℤ) - p.1) *
        ((R.poly p.1 p.2 r * polyTermOn R.sym r (toPlane Y)
          (Periods.plane.extend V) : ℝ) : 𝕜) else 0 := by
  classical
  rw [RCLike.ofReal_tsum, ← tsum_mul_left]
  apply tsum_congr
  intro r
  have he : (Periods.plane.sites k.2 = k.1 ∧ R.graph Y r = k.2) ↔
      polyKey R Y r = k := by
    constructor
    · rintro ⟨h₁, h₂⟩
      exact Prod.ext (by simp only [polyKey, h₂]; exact h₁) h₂
    · intro h
      have h₁ : Periods.plane.sites (R.graph Y r) = k.1 := congrArg Prod.fst h
      have h₂ : R.graph Y r = k.2 := congrArg Prod.snd h
      rw [h₂] at h₁
      exact ⟨h₁, h₂⟩
  by_cases hk : polyKey R Y r = k
  · simp [hk, he.mpr hk]
  · have hh : ¬ (Periods.plane.sites k.2 = k.1 ∧ R.graph Y r = k.2) :=
      fun h => hk (he.mp h)
    rw [ite_eq_right hh, ite_eq_right hk]
    simp

/-- The sum of absolute differences of the polynomial counterterms is
controlled by the difference in the polynomial coefficients and the
integer strength prefactors. -/
theorem polyRaw_sub_sum_le (R S : Restoration 𝕜 n) (hs : R.sym = S.sym)
    {σ : ℕ → ℕ → ℝ} {C t : ℝ}
    (hR : CoefBound R.poly σ C) (hS : CoefBound S.poly σ C)
    (hD : CoefBound (R.poly - S.poly) σ t)
    (B B' : 𝕜) (Y : Lattice) (V : Config Lattice n) :
    (Summable fun k : Finset Lattice × Finset (EdgeOf Lattice) =>
      ‖R.polyRaw B Y k.1 k.2 V - S.polyRaw B' Y k.1 k.2 V‖) ∧
      (∑' k : Finset Lattice × Finset (EdgeOf Lattice),
        ‖R.polyRaw B Y k.1 k.2 V - S.polyRaw B' Y k.1 k.2 V‖) ≤
      ∑ p ∈ polyOrders, (‖B ^ ((p.2 : ℤ) - p.1) - B' ^ ((p.2 : ℤ) - p.1)‖ * (2 * C) +
        ‖B' ^ ((p.2 : ℤ) - p.1)‖ * (2 * t)) := by
  classical
  let F (p : ℕ × ℕ) (k : Finset Lattice × Finset (EdgeOf Lattice)) :=
    ∑' r : Fin p.2 → Site 0 0 × Site 0 0, if polyKey R Y r = k then
      B ^ ((p.2 : ℤ) - p.1) * ((R.poly p.1 p.2 r *
        polyTermOn R.sym r (toPlane Y) (Periods.plane.extend V) : ℝ) : 𝕜) else 0
  let G (p : ℕ × ℕ) (k : Finset Lattice × Finset (EdgeOf Lattice)) :=
    ∑' r : Fin p.2 → Site 0 0 × Site 0 0, if polyKey R Y r = k then
      B' ^ ((p.2 : ℤ) - p.1) * ((S.poly p.1 p.2 r *
        polyTermOn R.sym r (toPlane Y) (Periods.plane.extend V) : ℝ) : 𝕜) else 0
  have hkey (p : ℕ × ℕ) (r : Fin p.2 → Site 0 0 × Site 0 0) :
      polyKey S Y r = polyKey R Y r := by
    simp only [polyKey, Restoration.graph, hs]
  have hF (k : Finset Lattice × Finset (EdgeOf Lattice)) :
      R.polyRaw B Y k.1 k.2 V = ∑ p ∈ polyOrders, F p k := by
    unfold Restoration.polyRaw
    exact Finset.sum_congr rfl fun p _ => poly_order_grouped R B Y p k V
  have hG (k : Finset Lattice × Finset (EdgeOf Lattice)) :
      S.polyRaw B' Y k.1 k.2 V = ∑ p ∈ polyOrders, G p k := by
    unfold Restoration.polyRaw
    apply Finset.sum_congr rfl
    intro p _
    simpa only [← hs, hkey, G] using poly_order_grouped S B' Y p k V
  have habs (p : ℕ × ℕ) (hp : p ∈ polyOrders) :
      (Summable fun k => ‖F p k - G p k‖) ∧
      (∑' k, ‖F p k - G p k‖) ≤
        ‖B ^ ((p.2 : ℤ) - p.1) - B' ^ ((p.2 : ℤ) - p.1)‖ * (2 * C) +
          ‖B' ^ ((p.2 : ℤ) - p.1)‖ * (2 * t) := by
    obtain ⟨hf, hg, hsum⟩ := hR.poly_order_difference hS hD p hp
      (B ^ ((p.2 : ℤ) - p.1)) (B' ^ ((p.2 : ℤ) - p.1)) R.sym (toPlane Y)
      (Periods.plane.extend V)
    have h := tsum_norm_grouped_sub_le (polyKey R Y) _ _ hf hg
    exact ⟨h.1, h.2.trans hsum⟩
  have hdom (k : Finset Lattice × Finset (EdgeOf Lattice)) :
      ‖R.polyRaw B Y k.1 k.2 V - S.polyRaw B' Y k.1 k.2 V‖ ≤
        ∑ p ∈ polyOrders, ‖F p k - G p k‖ := by
    rw [hF, hG, ← Finset.sum_sub_distrib]
    exact norm_sum_le _ _
  have hsum : Summable (fun k => ∑ p ∈ polyOrders, ‖F p k - G p k‖) :=
    summable_sum (fun p hp => (habs p hp).1)
  have hm := hsum.of_nonneg_of_le (fun _ => norm_nonneg _) hdom
  refine ⟨hm, (hm.tsum_le_tsum hdom hsum).trans ?_⟩
  rw [Summable.tsum_finsetSum (fun p hp => (habs p hp).1)]
  exact Finset.sum_le_sum fun p hp => (habs p hp).2

end SigmaModel.CountTransferCover
