module

public import SigmaModel.Proofs.Drift.MapRegularity.DiagramBound
public import SigmaModel.Proofs.Drift.MapRegularity.QuotientLimit
import SigmaModel.Proofs.Obs.TorusStep.SiteDist

/-!
# Plane limits of connected diagram sums for `DriftMapRegularity`

L2302 and L2343–2347. Every internal slot is controlled by the distance
from a fixed external slot. The common absolute majorant allows passage
to the limit once the factors converge on fixed lifts.
-/

public section

open Filter Finset
open scoped Topology

namespace SigmaModel.DriftMapRegularity

private theorem exponential_root_majorant {X : Type*} {n : ℕ} (d : X → X → ℝ)
    (root : X) (z : Fin n → X) {N : ℕ} (hN : 0 < N) {a R : ℝ} (ha : 0 < a)
    (hR : 0 ≤ R) (hroot : ∀ i, d root (z i) ≤ N * R) :
    Real.exp (-a * R) ≤
      ∏ i, Real.exp (-(a / ((N : ℝ) * (n + 1))) * d root (z i)) := by
  let b := a / ((N : ℝ) * (n + 1))
  have hb : 0 < b := by dsimp [b]; positivity
  have hsum : ∑ i, d root (z i) ≤ (n : ℝ) * ((N : ℝ) * R) :=
    (sum_le_sum fun i _ => hroot i).trans_eq (by simp)
  have hb' : b * (N : ℝ) * (n + 1) = a := by
    rw [mul_assoc, show b = a / ((N : ℝ) * (n + 1)) from rfl, div_mul_cancel₀ _ (by positivity)]
  have hbn : b * (N : ℝ) * n ≤ a := by
    linarith [mul_nonneg hb.le (Nat.cast_nonneg N)]
  simp only [← Real.exp_sum, ← mul_sum]
  apply Real.exp_le_exp.mpr
  change -a * R ≤ -b * ∑ i, d root (z i)
  have h₁ := mul_le_mul_of_nonneg_left hsum hb.le
  have h₂ := mul_le_mul_of_nonneg_right hbn hR
  nlinarith only [h₁, h₂]

theorem connected_diagram_sum_tendsto {n m : ℕ} {E : Type*} [Fintype E]
    (src dst : E → Fin n ⊕ Fin (m + 1)) (hc : DiagramConnected src dst)
    (N : ℕ → ℕ) [∀ s, NeZero (N s)] (hN : Tendsto N atTop atTop)
    (I : Fin (m + 1) → Lattice) {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B)
    (f : ∀ s, (Fin n → Site (N s) (N s)) → ℝ) (g : (Fin n → Lattice) → ℝ)
    (hpoint : ∀ z : Fin n → Lattice, Tendsto (fun s =>
      f s (fun i => (Periods.square (N s) (N s)).proj (z i))) atTop (𝓝 (g z)))
    (hbound : ∀ s z,
      let P := Periods.square (N s) (N s)
      let x := Sum.elim z (fun i => P.proj (I i))
      |f s z| ≤ B * Real.exp (-a * ∑ e, P.dist (x (src e)) (x (dst e)))) :
    Tendsto (fun s => ∑ z, f s z) atTop (𝓝 (∑' z, g z)) := by
  classical
  obtain ⟨M, hM, hlen⟩ := connected_length_control src dst hc
  let b := a / ((M : ℝ) * (n + 1))
  have hb : 0 < b := by dsimp [b]; positivity
  apply tendsto_quotient_sum N hN n (I 0) hb hB f g hpoint
  intro s z P
  obtain ⟨_, _, hmetric⟩ := TorusSiteDist.proof
  obtain ⟨h0, hn, hsym, ht, _⟩ := hmetric (Site (N s) (N s)) P
  let x := Sum.elim z (fun i => P.proj (I i))
  let R := ∑ e, P.dist (x (src e)) (x (dst e))
  refine (hbound s z).trans (mul_le_mul_of_nonneg_left
    (exponential_root_majorant P.dist (P.proj (I 0)) z hM ha
      (show 0 ≤ R from sum_nonneg fun _ _ => hn _ _) (fun i =>
        hlen P.dist hn h0 hsym ht x (.inr 0) (.inl i))) hB)

end SigmaModel.DriftMapRegularity
