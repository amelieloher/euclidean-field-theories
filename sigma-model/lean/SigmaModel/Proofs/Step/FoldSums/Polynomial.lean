module

public import SigmaModel.Proofs.Step.FoldSums.Grouping
public import SigmaModel.Proofs.Count.TransferCover.PolyMagnitude
public import SigmaModel.Defs.Step.Restore

/-! Absolute polynomial values for RestoreFoldSums (L2082–L2089). -/

public section

namespace SigmaModel.FoldSums

open Classical

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

private theorem poly_order_summable (R : Restoration 𝕜 n) {σ : ℕ → ℕ → ℝ} {N : ℝ}
    (hc : CoefBound R.poly σ N) (p : ℕ × ℕ) (hp : p ∈ polyOrders)
    (Y : Lattice) (V : Config Lattice n) :
    Summable fun k : Finset Lattice × Finset (EdgeOf Lattice) =>
      ‖(∑' r : Fin p.2 → Site 0 0 × Site 0 0,
        if Periods.plane.sites k.2 = k.1 ∧ R.graph Y r = k.2 then
          R.poly p.1 p.2 r * polyTermOn R.sym r (toPlane Y) (Periods.plane.extend V)
        else 0 : ℝ)‖ := by
  let f (r : Fin p.2 → Site 0 0 × Site 0 0) :=
    R.poly p.1 p.2 r * polyTermOn R.sym r (toPlane Y) (Periods.plane.extend V)
  let key (r : Fin p.2 → Site 0 0 × Site 0 0) :=
    (Periods.plane.sites (R.graph Y r), R.graph Y r)
  have hf : Summable fun r => ‖f r‖ := by
    simpa only [f, Real.norm_eq_abs] using
      (hc.polyTerm_abs_sum_le p hp R.sym (toPlane Y) (Periods.plane.extend V)).1
  apply (summable_norm_grouped key f hf).congr
  intro k
  rw [← tsum_group_indicator key f k]
  congr 1
  apply tsum_congr
  intro r
  by_cases he : R.graph Y r = k.2
  · simp [key, f, he, Prod.ext_iff]
  · simp [key, f, he, Prod.ext_iff]

/-- Absolute values of the polynomial family at every configuration and every strength. -/
theorem polyRaw_summable (R : Restoration 𝕜 n) {σ : ℕ → ℕ → ℝ} {N : ℝ}
    (hc : CoefBound R.poly σ N) (B : 𝕜) (Y : Lattice) (V : Config Lattice n) :
    Summable fun k : Finset Lattice × Finset (EdgeOf Lattice) =>
      ‖R.polyRaw B Y k.1 k.2 V‖ := by
  unfold Restoration.polyRaw
  apply summable_norm_finset_family
  intro p hp
  simpa only [norm_mul, RCLike.norm_ofReal, ← Real.norm_eq_abs] using
    (poly_order_summable R hc p hp Y V).mul_left ‖B ^ ((p.2 : ℤ) - p.1)‖

end SigmaModel.FoldSums
