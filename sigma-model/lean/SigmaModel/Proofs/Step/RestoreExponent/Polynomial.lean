module

public import SigmaModel.Proofs.Step.RestoreExponent.Sums
public import SigmaModel.Proofs.Count.TransferCover.PolyMagnitude
public import SigmaModel.Proofs.Loc.SiteSums.PlaneGeometry

/-! Absolute summation of restored polynomials, for RestoreExponent (L2081–L2092, L2130). -/

public section

namespace SigmaModel.RestoreExponentProof

open Classical LocSiteSums

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (R : Restoration 𝕜 n)

abbrev PolyKey := Finset Lattice × Finset (EdgeOf Lattice)

private noncomputable def polyKey (Y : Lattice) {h : ℕ}
    (r : Fin h → Site 0 0 × Site 0 0) : PolyKey :=
  (Periods.plane.sites (R.graph Y r), R.graph Y r)

private noncomputable def polyValue (Y : Lattice) (V : Config Lattice n) (p : ℕ × ℕ)
    (r : Fin p.2 → Site 0 0 × Site 0 0) : 𝕜 :=
  ((R.poly p.1 p.2 r * polyTermOn R.sym r (toPlane Y) (Periods.plane.extend V) : ℝ) : 𝕜)

private theorem polyValue_abs (Y : Lattice) (V : Config Lattice n)
    {σ : ℕ → ℕ → ℝ} {C : ℝ} (hC : CoefBound R.poly σ C)
    {p : ℕ × ℕ} (hp : p ∈ polyOrders) :
    Summable fun r => ‖polyValue R Y V p r‖ := by
  simpa only [polyValue, RCLike.norm_ofReal] using
    (hC.polyTerm_abs_sum_le p hp R.sym (toPlane Y) (Periods.plane.extend V)).1

private theorem polyRaw_eq (B : 𝕜) (Y : Lattice) (V : Config Lattice n) (k : PolyKey) :
    R.polyRaw B Y k.1 k.2 V = ∑ p ∈ polyOrders, B ^ ((p.2 : ℤ) - p.1) *
      (∑' r : {r : Fin p.2 → Site 0 0 × Site 0 0 // polyKey R Y r = k},
        polyValue R Y V p r.1) := by
  unfold Restoration.polyRaw
  apply Finset.sum_congr rfl
  intro p _
  congr 1
  rw [← tsum_indicator_fiber]
  rw [RCLike.ofReal_tsum]
  apply tsum_congr
  intro r
  by_cases he : R.graph Y r = k.2 <;>
    by_cases hs : Periods.plane.sites k.2 = k.1 <;>
      simp [polyKey, polyValue, he, hs, Prod.ext_iff]

private theorem graph_short (Y : Lattice) (V : Config Lattice n) {h : ℕ}
    (r : Fin h → Site 0 0 × Site 0 0) :
    Periods.plane.Short R.u (R.graph Y r) V ↔
      IsShort R.u (polyGraphOn R.sym r (toPlane Y)) (Periods.plane.extend V) := by
  unfold Periods.Short IsShort Restoration.graph
  simp only [Finset.forall_mem_image]
  have hd (e : Bond 0) : Periods.plane.diff V (toLattice e.1, e.2) =
      bondDiff (Periods.plane.extend V) e := by
    simp [Periods.diff, Periods.tip, Periods.step, Periods.plane, bondDiff, Bond.tip,
      Periods.extend, toLattice_add, toLattice_step]
  simp only [hd]

theorem polyRaw_masked_sum (B : 𝕜) (Y : Lattice) (V : Config Lattice n)
    {σ : ℕ → ℕ → ℝ} {C : ℝ} (hC : CoefBound R.poly σ C) :
    (∑' k : PolyKey, Periods.plane.short R.u k.2 V * R.polyRaw B Y k.1 k.2 V) =
      ∑ p ∈ polyOrders, B ^ ((p.2 : ℤ) - p.1) *
        ((∑' r : Fin p.2 → Site 0 0 × Site 0 0, R.poly p.1 p.2 r *
          if IsShort R.u (polyGraphOn R.sym r (toPlane Y)) (Periods.plane.extend V) then
            polyTermOn R.sym r (toPlane Y) (Periods.plane.extend V) else 0 : ℝ) : 𝕜) := by
  let m := fun k : PolyKey => Periods.plane.short (𝕜 := 𝕜) R.u k.2 V
  have hm (k : PolyKey) : ‖m k‖ ≤ 1 := by simp [m, Periods.short]; split <;> simp
  have hg (p : ℕ × ℕ) (hp : p ∈ polyOrders) :=
    (summable_grouped_fibers (polyKey R Y) (polyValue R Y V p)
      (polyValue_abs R Y V hC hp)).1
  have hsum (p : ℕ × ℕ) (hp : p ∈ polyOrders) :
      Summable fun k : PolyKey => m k * (∑' r : {r : Fin p.2 → Site 0 0 × Site 0 0 //
        polyKey R Y r = k}, polyValue R Y V p r.1) := by
    apply (hg p hp).of_norm_bounded
    intro k
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hm k)
  have hpoint (k : PolyKey) :
      m k * R.polyRaw B Y k.1 k.2 V =
        ∑ p ∈ polyOrders, B ^ ((p.2 : ℤ) - p.1) *
          (m k * ∑' r : {r : Fin p.2 → Site 0 0 × Site 0 0 //
            polyKey R Y r = k}, polyValue R Y V p r.1) := by
    rw [polyRaw_eq, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring
  change (∑' k, m k * _) = _
  simp only [hpoint]
  rw [Summable.tsum_finsetSum (fun p hp => (hsum p hp).mul_left _)]
  apply Finset.sum_congr rfl
  intro p hp
  rw [tsum_mul_left, tsum_grouped_mul (polyKey R Y) (polyValue R Y V p) m
    (polyValue_abs R Y V hC hp) 1 hm, RCLike.ofReal_tsum]
  congr 1
  apply tsum_congr
  intro r
  simp only [m, polyKey, Periods.short, graph_short, polyValue]
  split <;> simp

end SigmaModel.RestoreExponentProof


