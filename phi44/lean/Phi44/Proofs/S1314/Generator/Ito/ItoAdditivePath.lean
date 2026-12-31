module

public import Phi44.Proofs.S1314.Generator.Ito.ItoGrid
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Phi44.Proofs.S1314.Generator.Ito.ItoTaylor
import Phi44.Proofs.S1314.Generator.Ito.ItoFiniteVariation
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Deterministic additive-path Itô expansion

This is the pathwise part of the expansion at paper line 4993. The first-order
noise sums are obtained by telescoping the Taylor expansion and subtracting
the drift and Hessian terms, given convergence of the quadratic noise sums.
-/

open MeasureTheory Filter Finset Set
open scoped Topology

namespace Phi44.Proofs.Generator.Ito

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

private theorem ou_taylor_sum_tendsto {r t : ℝ} (hrt : r ≤ t)
    {X : ℝ → G} (hX : ContinuousOn X (Icc r t)) {F : G → ℝ} (hF : ContDiff ℝ 2 F)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {Q : ℝ} (hQ : 0 ≤ Q)
    (hvar : ∀ᶠ q : ℕ in atTop,
      (∑ k ∈ range (N q + 1), ‖X (ouItoTime r t (N q) (k + 1)) - X (ouItoTime r t (N q) k)‖ ^ 2) ≤ Q) :
    Tendsto (fun q : ℕ => let m := N q; ∑ k ∈ range (m + 1),
      let x := X (ouItoTime r t m k)
      let y := X (ouItoTime r t m (k + 1))
      F y - F x - fderiv ℝ F x (y - x) -
        (1 / 2) * fderiv ℝ (fderiv ℝ F) x (y - x) (y - x)) atTop (𝓝 0) := by
  obtain ⟨R, hR⟩ := (isCompact_Icc.image_of_continuousOn hX.norm).bddAbove
  rw [Metric.tendsto_nhds]
  intro ε hε
  let e := ε / (Q + 1)
  have hQ' : 0 < Q + 1 := by positivity
  have he : 0 < e := div_pos hε hQ'
  obtain ⟨ρ, hρ, htaylor⟩ := ou_taylor_quadratic_remainder hF R he
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff_le.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hX) ρ hρ
  have hmesh := ((ou_itoMesh_tendsto r t).comp hN).eventually (Iic_mem_nhds hδ)
  filter_upwards [hmesh, hvar] with q hmq hmv
  let m := N q
  have hm : ouItoMesh r t m ≤ δ := hmq
  rw [Real.dist_eq, sub_zero]
  let x (k : ℕ) := X (ouItoTime r t m k)
  let Rm (k : ℕ) := F (x (k + 1)) - F (x k) - fderiv ℝ F (x k) (x (k + 1) - x k) -
    (1 / 2) * fderiv ℝ (fderiv ℝ F) (x k) (x (k + 1) - x k) (x (k + 1) - x k)
  change |∑ k ∈ range (m + 1), Rm k| < ε
  have hterm (k : ℕ) (hk : k ∈ range (m + 1)) :
      |Rm k| ≤ e * ‖x (k + 1) - x k‖ ^ 2 := by
    have hk' : k + 1 ≤ m + 1 := mem_range.mp hk
    have hx := ou_itoTime_mem hrt m ((Nat.le_succ k).trans hk')
    have hy := ou_itoTime_mem hrt m hk'
    have hstep : dist (ouItoTime r t m (k + 1)) (ouItoTime r t m k) ≤ δ := by
      rwa [Real.dist_eq, ou_itoTime_succ, add_sub_cancel_left, abs_of_nonneg (ou_itoMesh_nonneg hrt m)]
    have hxy := hmod _ hy _ hx hstep
    rw [dist_eq_norm] at hxy
    exact htaylor (x k) (hR ⟨_, hx, rfl⟩) (x (k + 1)) (hR ⟨_, hy, rfl⟩) hxy
  calc
    |∑ k ∈ range (m + 1), Rm k| ≤ ∑ k ∈ range (m + 1), |Rm k| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ range (m + 1), e * ‖x (k + 1) - x k‖ ^ 2 := sum_le_sum hterm
    _ ≤ e * Q := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hmv he.le
    _ < ε := by
      have hh : e * (Q + 1) = ε := div_mul_cancel₀ _ hQ'.ne'
      rw [mul_add, mul_one] at hh
      exact hh ▸ lt_add_of_pos_right _ he

private theorem ou_ito_telescope (f : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ range n, (f (k + 1) - f k)) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; ring

/-- For a fixed additive path, convergence of the noise quadratic sum
identifies the first-order noise limit in the Itô expansion. -/
public theorem ou_ito_additive_path {r t : ℝ} (hrt : r ≤ t) {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {X B V b : ℝ → G} (hX : ContinuousOn X (Icc r t)) (hB : ContinuousOn B (Icc r t))
    (hb : ContinuousOn b (Icc r t)) (hXV : ∀ u ∈ Icc r t, X u = B u + V u)
    (hV : ∀ u v, u ∈ Icc r t → v ∈ Icc r t → V v - V u = ∫ s in u..v, b s)
    {F : G → ℝ} (hF : ContDiff ℝ 2 F) {qvar : ℝ}
    (hvar : ∃ Q ≥ 0, ∀ᶠ q in atTop,
      (∑ k ∈ range (N q + 1), ‖B (ouItoTime r t (N q) (k + 1)) - B (ouItoTime r t (N q) k)‖ ^ 2) ≤ Q)
    (hquad : Tendsto (fun q => ∑ k ∈ range (N q + 1),
      let u := ouItoTime r t (N q) k
      let v := ouItoTime r t (N q) (k + 1)
      fderiv ℝ (fderiv ℝ F) (X u) (B v - B u) (B v - B u)) atTop (𝓝 qvar)) :
    IntervalIntegrable (fun u => fderiv ℝ F (X u) (b u)) volume r t ∧
    Tendsto (fun q => ∑ k ∈ range (N q + 1),
      let u := ouItoTime r t (N q) k
      let v := ouItoTime r t (N q) (k + 1)
      fderiv ℝ F (X u) (B v - B u)) atTop
      (𝓝 (F (X t) - F (X r) - (∫ u in r..t, fderiv ℝ F (X u) (b u)) - (1 / 2) * qvar)) := by
  obtain ⟨Q, hQ, hvar⟩ := hvar
  let L (u : ℝ) := fderiv ℝ F (X u)
  let H (u : ℝ) := fderiv ℝ (fderiv ℝ F) (X u)
  have hcL : ContinuousOn L (Icc r t) :=
    (hF.continuous_fderiv (by decide)).comp_continuousOn hX
  have hcH : ContinuousOn H (Icc r t) :=
    ((hF.fderiv_right (m := 1) (by decide)).continuous_fderiv one_ne_zero).comp_continuousOn hX
  obtain ⟨Q', hQ', hvar'⟩ := ou_ito_path_energy_bound hrt hb hXV hV hQ hvar
  obtain ⟨hi, hlinear⟩ := ou_ito_drift_sums hrt hN hb hV hcL
  have hquadratic := ou_ito_remove_drift_quadratic hrt hN hX hB hb hXV hV hcH
  have hremainder := ou_taylor_sum_tendsto hrt hX hF hN hQ' hvar'
  let u (q k : ℕ) := ouItoTime r t (N q) k
  let Δ (Y : ℝ → G) (q k : ℕ) := Y (u q (k + 1)) - Y (u q k)
  have he (q k : ℕ) (hk : k ∈ range (N q + 1)) : Δ X q k = Δ B q k + Δ V q k := by
    have hk' : k + 1 ≤ N q + 1 := mem_range.mp hk
    unfold Δ
    rw [hXV _ (ou_itoTime_mem hrt _ hk'), hXV _ (ou_itoTime_mem hrt _ ((Nat.le_succ k).trans hk'))]
    abel
  have hquadratic' : Tendsto (fun q => ∑ k ∈ range (N q + 1), H (u q k) (Δ X q k) (Δ X q k))
      atTop (𝓝 qvar) := by
    have hh := hquadratic.add hquad
    rw [zero_add] at hh
    convert hh using 1
    funext q
    change (∑ k ∈ range (N q + 1), H (u q k) (Δ X q k) (Δ X q k)) =
        (∑ k ∈ range (N q + 1), (H (u q k) (Δ X q k) (Δ X q k) - H (u q k) (Δ B q k) (Δ B q k))) +
        ∑ k ∈ range (N q + 1), H (u q k) (Δ B q k) (Δ B q k)
    rw [sum_sub_distrib, sub_add_cancel]
  have hsum : ∀ q : ℕ, (∑ k ∈ range (N q + 1),
      (F (X (u q (k + 1))) - F (X (u q k)))) = F (X t) - F (X r) := by
    intro q
    rw [ou_ito_telescope (fun k => F (X (u q k)))]
    simp only [u, ou_itoTime_last, ou_itoTime_zero]
  let R (q k : ℕ) := F (X (u q (k + 1))) - F (X (u q k)) - L (u q k) (Δ X q k) -
    (1 / 2) * H (u q k) (Δ X q k) (Δ X q k)
  have htotal := (((tendsto_const_nhds (x := F (X t) - F (X r))).sub hlinear).sub
    (hquadratic'.const_mul (1 / 2))).sub hremainder
  rw [sub_zero] at htotal
  refine ⟨hi, ?_⟩
  convert htotal using 1
  funext q
  change (∑ k ∈ range (N q + 1), L (u q k) (Δ B q k)) =
    F (X t) - F (X r) - (∑ k ∈ range (N q + 1), L (u q k) (Δ V q k)) -
      (1 / 2) * (∑ k ∈ range (N q + 1), H (u q k) (Δ X q k) (Δ X q k)) -
      ∑ k ∈ range (N q + 1), R q k
  rw [← hsum q, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun k hk => ?_
  dsimp only [R]
  rw [he q k hk]
  simp only [map_add]
  ring

end Phi44.Proofs.Generator.Ito
