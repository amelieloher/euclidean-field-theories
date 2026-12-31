module

public import Phi44.Proofs.S1314.Generator.Ito.ItoGrid
public import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Drift terms for the pathwise Itô expansion

For paper line 4993, the first-order drift sums converge to an ordinary time
integral, the quadratic contribution of the drift vanishes with the mesh,
and the bounded energy of the noise controls the path energy.
-/

open MeasureTheory Filter Finset Metric Set
open scoped Topology

namespace Phi44.Proofs.Generator.Ito

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  {r t : ℝ} {N : ℕ → ℕ}

private theorem ou_sum_mesh (r t : ℝ) (m : ℕ) :
    (∑ _k ∈ range (m + 1), ouItoMesh r t m) = t - r := by
  rw [sum_const, card_range, nsmul_eq_mul, ouItoMesh]
  have h : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  field_simp
  simp only [Nat.cast_add, Nat.cast_one, mul_comm]

private theorem ou_mesh_errors_tendsto (hrt : r ≤ t) (e : ℕ → ℕ → ℝ)
    (he : ∀ ε > 0, ∀ᶠ q in atTop, ∀ k ∈ range (N q + 1), |e q k| ≤ ε * ouItoMesh r t (N q)) :
    Tendsto (fun q => ∑ k ∈ range (N q + 1), e q k) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε / (t - r + 1)
  have hp : 0 < t - r + 1 := by linarith
  have hδ : 0 < δ := div_pos hε hp
  filter_upwards [he δ hδ] with q hq
  rw [Real.dist_eq, sub_zero]
  calc
    |∑ k ∈ range (N q + 1), e q k| ≤ ∑ k ∈ range (N q + 1), |e q k| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ range (N q + 1), δ * ouItoMesh r t (N q) := sum_le_sum hq
    _ = δ * (t - r) := by rw [← mul_sum, ou_sum_mesh]
    _ < ε := by
      have hh : δ * (t - r + 1) = ε := div_mul_cancel₀ _ hp.ne'
      rw [mul_add, mul_one] at hh
      exact hh ▸ lt_add_of_pos_right _ hδ

omit [NormedSpace ℝ G] [CompleteSpace G] in
private theorem ou_small_path_increments {X : ℝ → G} (hX : ContinuousOn X (Icc r t))
    (hrt : r ≤ t) (hN : Tendsto N atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q in atTop, ∀ k ∈ range (N q + 1),
      ‖X (ouItoTime r t (N q) (k + 1)) - X (ouItoTime r t (N q) k)‖ ≤ ε := by
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff_le.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hX) ε hε
  filter_upwards [((ou_itoMesh_tendsto r t).comp hN).eventually (Iic_mem_nhds hδ)] with q hq k hk
  have hk' : k + 1 ≤ N q + 1 := mem_range.mp hk
  rw [← dist_eq_norm]
  refine hmod _ (ou_itoTime_mem hrt _ hk') _ (ou_itoTime_mem hrt _ ((Nat.le_succ k).trans hk')) ?_
  rwa [Real.dist_eq, ou_itoTime_succ, add_sub_cancel_left, abs_of_nonneg (ou_itoMesh_nonneg hrt _)]

/-- The left-point drift sums converge to the integral of the drift density
contracted with the continuous linear coefficient. -/
public theorem ou_ito_drift_sums (hrt : r ≤ t) (hN : Tendsto N atTop atTop)
    {V b : ℝ → G} (hb : ContinuousOn b (Icc r t))
    (hV : ∀ u v, u ∈ Icc r t → v ∈ Icc r t → V v - V u = ∫ s in u..v, b s)
    {L : ℝ → G →L[ℝ] ℝ} (hL : ContinuousOn L (Icc r t)) :
    IntervalIntegrable (fun u => L u (b u)) volume r t ∧
    Tendsto (fun q => ∑ k ∈ range (N q + 1),
      let u := ouItoTime r t (N q) k
      let v := ouItoTime r t (N q) (k + 1)
      L u (V v - V u)) atTop (𝓝 (∫ u in r..t, L u (b u))) := by
  let U (q k : ℕ) := ouItoTime r t (N q) k
  let Δ (q : ℕ) := ouItoMesh r t (N q)
  have hbL : ContinuousOn (fun u => L u (b u)) (Icc r t) := hL.clm_apply hb
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hL.norm).bddAbove
  let M' := max M 0
  have hM' (u : ℝ) (hu : u ∈ Icc r t) : ‖L u‖ ≤ M' := (hM ⟨_, hu, rfl⟩).trans (le_max_left _ _)
  let e (q k : ℕ) := L (U q k) (V (U q (k + 1)) - V (U q k)) -
    L (U q k) (b (U q k)) * Δ q
  have herr : Tendsto (fun q => ∑ k ∈ range (N q + 1), e q k) atTop (𝓝 0) := by
    refine ou_mesh_errors_tendsto hrt e fun ε hε => ?_
    have hpos : 0 < M' + 1 := by positivity
    obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff_le.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hb) (ε / (M' + 1)) (div_pos hε hpos)
    filter_upwards [((ou_itoMesh_tendsto r t).comp hN).eventually (Iic_mem_nhds hδ)] with q hq k hk
    have hk' : k + 1 ≤ N q + 1 := mem_range.mp hk
    let u := U q k
    let v := U q (k + 1)
    have hu := ou_itoTime_mem hrt (N q) ((Nat.le_succ k).trans hk')
    have hv := ou_itoTime_mem hrt (N q) hk'
    have hstep : v = u + Δ q := ou_itoTime_succ ..
    have huv : u ≤ v := by rw [hstep]; exact le_add_of_nonneg_right (ou_itoMesh_nonneg hrt _)
    have hsub : Icc u v ⊆ Icc r t := fun _ hx => ⟨hu.1.trans hx.1, hx.2.trans hv.2⟩
    have hint : IntervalIntegrable (fun s => L u (b s)) volume u v :=
      ((L u).continuous.comp_continuousOn (hb.mono hsub)).intervalIntegrable_of_Icc huv
    have hcint : (∫ s in u..v, L u (b u)) = L u (b u) * Δ q := by
      rw [intervalIntegral.integral_const, hstep]
      simp only [add_sub_cancel_left, smul_eq_mul, mul_comm]
    change |L u (V v - V u) - L u (b u) * Δ q| ≤ ε * Δ q
    rw [hV u v hu hv, ← (L u).intervalIntegral_comp_comm ((hb.mono hsub).intervalIntegrable_of_Icc huv),
      ← hcint, ← intervalIntegral.integral_sub hint intervalIntegrable_const, ← Real.norm_eq_abs]
    have hbound := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := u) (b := v) (f := fun s => L u (b s) - L u (b u)) (C := ε) (fun s hs => by
        rw [uIoc_of_le huv] at hs
        have hsu : s ∈ Icc u v := ⟨hs.1.le, hs.2⟩
        have hd : dist s u ≤ δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hsu.1)]
          have hh : s - u ≤ Δ q := by linarith only [hsu.2, hstep]
          exact hh.trans hq
        have hmo := hmod s (hsub hsu) u hu hd
        rw [dist_eq_norm] at hmo
        rw [← map_sub]
        calc
          ‖L u (b s - b u)‖ ≤ ‖L u‖ * ‖b s - b u‖ := (L u).le_opNorm _
          _ ≤ M' * (ε / (M' + 1)) := mul_le_mul (hM' u hu) hmo (norm_nonneg _) (le_max_right _ _)
          _ ≤ ε := by
            rw [← mul_div_assoc, div_le_iff₀ hpos]
            nlinarith only [hε])
    rw [hstep, add_sub_cancel_left, abs_of_nonneg (ou_itoMesh_nonneg hrt _)] at hbound
    rw [hstep]
    exact hbound
  have hriemann := (ou_ito_grid_integral hrt hbL).comp hN
  have ht := herr.add hriemann
  rw [zero_add] at ht
  refine ⟨hbL.intervalIntegrable_of_Icc hrt, ?_⟩
  convert ht using 1
  funext q
  simp only [e, U, Δ, Function.comp_apply, sum_sub_distrib]
  rw [sub_add_cancel]

omit [CompleteSpace G] in
private theorem ou_drift_increment_le {b V : ℝ → G} {D : ℝ}
    (hb : ContinuousOn b (Icc r t)) (hD : ∀ u ∈ Icc r t, ‖b u‖ ≤ D)
    (hV : ∀ u v, u ∈ Icc r t → v ∈ Icc r t → V v - V u = ∫ s in u..v, b s)
    {u v : ℝ} (hu : u ∈ Icc r t) (hv : v ∈ Icc r t) (huv : u ≤ v) :
    ‖V v - V u‖ ≤ D * (v - u) := by
  have hsub : Icc u v ⊆ Icc r t := fun _ hx => ⟨hu.1.trans hx.1, hx.2.trans hv.2⟩
  have hb' : IntervalIntegrable b volume u v := (hb.mono hsub).intervalIntegrable_of_Icc huv
  rw [hV u v hu hv]
  have hn := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := u) (b := v) (f := b) (C := D) (fun s hs => by
      rw [uIoc_of_le huv] at hs
      exact hD s (hsub ⟨hs.1.le, hs.2⟩))
  rw [abs_of_nonneg (sub_nonneg.mpr huv)] at hn
  exact hn

omit [CompleteSpace G] in
/-- Replacing the two path increments in the quadratic sum by noise increments
changes the sum by an error that vanishes with the mesh. -/
public theorem ou_ito_remove_drift_quadratic (hrt : r ≤ t) (hN : Tendsto N atTop atTop)
    {X B V b : ℝ → G} (hX : ContinuousOn X (Icc r t)) (hB : ContinuousOn B (Icc r t))
    (hb : ContinuousOn b (Icc r t)) (hXV : ∀ u ∈ Icc r t, X u = B u + V u)
    (hV : ∀ u v, u ∈ Icc r t → v ∈ Icc r t → V v - V u = ∫ s in u..v, b s)
    {L : ℝ → G →L[ℝ] G →L[ℝ] ℝ} (hL : ContinuousOn L (Icc r t)) :
    Tendsto (fun q => ∑ k ∈ range (N q + 1),
      let u := ouItoTime r t (N q) k
      let v := ouItoTime r t (N q) (k + 1)
      L u (X v - X u) (X v - X u) - L u (B v - B u) (B v - B u)) atTop (𝓝 0) := by
  have hL' : @ContinuousOn ℝ (G →L[ℝ] G →L[ℝ] ℝ)
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace L (Icc r t) := hL
  have hnorm : ContinuousOn (fun u => ‖L u‖) (Icc r t) :=
    (@continuous_norm (G →L[ℝ] G →L[ℝ] ℝ) inferInstance).comp_continuousOn hL'
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hnorm).bddAbove
  obtain ⟨D, hD⟩ := (isCompact_Icc.image_of_continuousOn hb.norm).bddAbove
  let M' := max M 0
  let D' := max D 0
  have hM' (u : ℝ) (hu : u ∈ Icc r t) : ‖L u‖ ≤ M' := (hM ⟨_, hu, rfl⟩).trans (le_max_left _ _)
  have hD' (u : ℝ) (hu : u ∈ Icc r t) : ‖b u‖ ≤ D' := (hD ⟨_, hu, rfl⟩).trans (le_max_left _ _)
  apply ou_mesh_errors_tendsto hrt
  intro ε hε
  let e := ε / (2 * (M' * D' + 1))
  have hpos : 0 < 2 * (M' * D' + 1) := by positivity
  have he : 0 < e := div_pos hε hpos
  filter_upwards [ou_small_path_increments hX hrt hN he, ou_small_path_increments hB hrt hN he]
    with q hx hβ k hk
  let u := ouItoTime r t (N q) k
  let v := ouItoTime r t (N q) (k + 1)
  let d := ouItoMesh r t (N q)
  have hk' : k + 1 ≤ N q + 1 := mem_range.mp hk
  have hu := ou_itoTime_mem hrt (N q) ((Nat.le_succ k).trans hk')
  have hv := ou_itoTime_mem hrt (N q) hk'
  have hstep : v = u + d := ou_itoTime_succ ..
  have hd : 0 ≤ d := ou_itoMesh_nonneg hrt _
  have huv : u ≤ v := by rw [hstep]; exact le_add_of_nonneg_right hd
  let x := X v - X u
  let z := B v - B u
  let w := V v - V u
  have hw : x - z = w := by
    change (X v - X u) - (B v - B u) = V v - V u
    rw [hXV v hv, hXV u hu]
    abel
  have hw' := ou_drift_increment_le hb hD' hV hu hv huv
  change ‖w‖ ≤ D' * (v - u) at hw'
  rw [hstep, add_sub_cancel_left] at hw'
  have hbilin (y z : G) : ‖L u y z‖ ≤ ‖L u‖ * ‖y‖ * ‖z‖ :=
    ((L u y).le_opNorm z).trans (mul_le_mul_of_nonneg_right ((L u).le_opNorm y) (norm_nonneg _))
  have hzero : 0 ≤ M' * (D' * d) := by positivity
  have hxz : L u x x - L u z z = L u w x + L u z w := by
    have h1 : L u (x - z) x = L u x x - L u z x := by
      exact (congrArg (fun A : G →L[ℝ] ℝ => A x) (map_sub (L u) x z)).trans (sub_apply ..)
    have h2 : L u z (x - z) = L u z x - L u z z := map_sub (L u z) x z
    calc
      _ = (L u x x - L u z x) + (L u z x - L u z z) := by ring
      _ = L u (x - z) x + L u z (x - z) := congrArg₂ (· + ·) h1.symm h2.symm
      _ = _ := by rw [hw]
  change |L u x x - L u z z| ≤ ε * d
  rw [← Real.norm_eq_abs, hxz]
  calc
    ‖L u w x + L u z w‖ ≤ ‖L u w x‖ + ‖L u z w‖ := norm_add_le _ _
    _ ≤ (M' * (D' * d)) * e + (M' * e) * (D' * d) :=
      add_le_add
        ((hbilin w x).trans (mul_le_mul
          (mul_le_mul (hM' u hu) hw' (norm_nonneg _) (le_max_right _ _)) (hx k hk)
          (norm_nonneg _) hzero))
        ((hbilin z w).trans (mul_le_mul
          (mul_le_mul (hM' u hu) (hβ k hk) (norm_nonneg _) (le_max_right _ _)) hw'
          (norm_nonneg _) (mul_nonneg (le_max_right _ _) he.le)))
    _ = (2 * M' * D' * e) * d := by ring
    _ ≤ ε * d := by
      refine mul_le_mul_of_nonneg_right ?_ hd
      dsimp only [e]
      rw [← mul_div_assoc, div_le_iff₀ hpos]
      nlinarith only [hε]

omit [CompleteSpace G] in
/-- A uniform bound on the noise energy gives a bound on the path energy
when the drift has a continuous density. -/
public theorem ou_ito_path_energy_bound (hrt : r ≤ t)
    {X B V b : ℝ → G} (hb : ContinuousOn b (Icc r t)) (hXV : ∀ u ∈ Icc r t, X u = B u + V u)
    (hV : ∀ u v, u ∈ Icc r t → v ∈ Icc r t → V v - V u = ∫ s in u..v, b s)
    {Q : ℝ} (hQ : 0 ≤ Q)
    (hvar : ∀ᶠ q in atTop,
      (∑ k ∈ range (N q + 1), ‖B (ouItoTime r t (N q) (k + 1)) - B (ouItoTime r t (N q) k)‖ ^ 2) ≤ Q) :
    ∃ Q' ≥ 0, ∀ᶠ q in atTop,
      (∑ k ∈ range (N q + 1), ‖X (ouItoTime r t (N q) (k + 1)) - X (ouItoTime r t (N q) k)‖ ^ 2) ≤ Q' := by
  obtain ⟨D, hD⟩ := (isCompact_Icc.image_of_continuousOn hb.norm).bddAbove
  let D' := max D 0
  have hD' (u : ℝ) (hu : u ∈ Icc r t) : ‖b u‖ ≤ D' := (hD ⟨_, hu, rfl⟩).trans (le_max_left _ _)
  refine ⟨2 * Q + 2 * D' ^ 2 * (t - r) ^ 2, by positivity, ?_⟩
  filter_upwards [hvar] with q hq
  let U (k : ℕ) := ouItoTime r t (N q) k
  let d := ouItoMesh r t (N q)
  have hd : 0 ≤ d := ou_itoMesh_nonneg hrt _
  have he (k : ℕ) (hk : k ∈ range (N q + 1)) :
      ‖X (U (k + 1)) - X (U k)‖ ^ 2 ≤ 2 * ‖B (U (k + 1)) - B (U k)‖ ^ 2 +
        2 * D' ^ 2 * (t - r) * d := by
    let u := U k
    let v := U (k + 1)
    have hk' : k + 1 ≤ N q + 1 := mem_range.mp hk
    have hu := ou_itoTime_mem hrt (N q) ((Nat.le_succ k).trans hk')
    have hv := ou_itoTime_mem hrt (N q) hk'
    have hstep : v = u + d := ou_itoTime_succ ..
    have huv : u ≤ v := by rw [hstep]; exact le_add_of_nonneg_right hd
    have hn := ou_drift_increment_le hb hD' hV hu hv huv
    change ‖V v - V u‖ ≤ D' * (v - u) at hn
    have hvs : v - u = d := by rw [hstep, add_sub_cancel_left]
    rw [hvs] at hn
    have hsplit : X v - X u = (B v - B u) + (V v - V u) := by
      rw [hXV v hv, hXV u hu]
      abel
    have hle : ‖X v - X u‖ ≤ ‖B v - B u‖ + D' * d := by
      rw [hsplit]
      exact (norm_add_le _ _).trans (add_le_add_right hn _)
    have hd' : d ≤ t - r := by linarith only [hstep, hv.2, hu.1]
    have hdd : d ^ 2 ≤ (t - r) * d := by
      simpa only [pow_two] using mul_le_mul_of_nonneg_right hd' hd
    calc
      _ ≤ (‖B v - B u‖ + D' * d) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
      _ ≤ 2 * ‖B v - B u‖ ^ 2 + 2 * (D' * d) ^ 2 := by
        nlinarith only [sq_nonneg (‖B v - B u‖ - D' * d)]
      _ ≤ _ := by
        rw [mul_pow, ← mul_assoc (2 : ℝ), mul_assoc (2 * D' ^ 2) (t - r) d]
        exact add_le_add_right (mul_le_mul_of_nonneg_left hdd
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg D'))) _
  calc
    _ ≤ ∑ k ∈ range (N q + 1), (2 * ‖B (U (k + 1)) - B (U k)‖ ^ 2 +
        2 * D' ^ 2 * (t - r) * d) := sum_le_sum he
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, ou_sum_mesh, mul_assoc (2 * D' ^ 2), ← pow_two]
      exact add_le_add_left (mul_le_mul_of_nonneg_left hq (by norm_num)) _

end Phi44.Proofs.Generator.Ito
