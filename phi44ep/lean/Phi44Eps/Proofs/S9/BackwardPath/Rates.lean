module

public import Phi44Eps.Proofs.S9.BackwardPath.Comparison
public import Phi44Eps.Proofs.S9.PathPosed.Drift
public import Phi44Eps.Defs.S7.Shapes
public import Phi44Eps.Defs.S1112.ContinuumKernels
import Phi44Eps.Proofs.S5.KernelBounds.Heat
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.S8.Cutoff.ExpMoment
import Phi44Eps.Proofs.S9.BackwardPath.HeatSums
import Phi44Eps.Proofs.S9.PathPosed.Kernels
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The row sums of `L_u = Q_u ∂²W̄_u(0)`

For the paper's Lemma 9.11 (`paper/phi44eps.tex`, lines 3215–3222). The points of the lattices `N_i⁻¹ℤ³` (rotated) are `p(i,z)`, and the kernel is `driftMajorant κ q G` with `κ_i = N_i^{-(3+α)/2}`. If the rows of `q_u` have the
sum `k N_i³ d_u/u` and those of `G` the sum `m/d_{N_i u}`, then those of `L_u` have the sum `|I| k m/u`, since `d_{Nu} = N^{-α} d_u` (`isRate_of_rows`). The bounds for the heat kernels are `tsum_flowKernel_le`, `tsum_cutDensity_le`
and, for the kernels that bound the derivatives, `tsum_envelope_le`.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.BackPath

open PathPosed

/-- The points `p(i,z)` of finitely many rotated lattices `N_i⁻¹ℤ³`: an isometry followed by the dilation by `N_i` maps them to `ℤ³`. -/
structure IsLattices {I : Type} (N : I → ℝ) (A : I → Space → Space) (p : I × Site → Space) : Prop where
  one_le : ∀ i, 1 ≤ N i
  dist : ∀ i ξ z, ‖ξ - p (i, z)‖ = ‖A i ξ - siteToSpace z‖ / N i

variable {I : Type} {N : I → ℝ} {A : I → Space → Space} {p : I × Site → Space} {ε : ℝ}

theorem IsLattices.dist_points (H : IsLattices N A p) (i : I) (z y : Site) : ‖p (i, z) - p (i, y)‖ = siteNorm (y - z) / N i := by
  have h0 := one_pos.trans_le (H.one_le i)
  have h1 := H.dist i (p (i, z)) z
  rw [sub_self, norm_zero, eq_comm, div_eq_zero_iff, or_iff_left h0.ne', norm_eq_zero, sub_eq_zero] at h1
  rw [H.dist, h1, norm_sub_rev, siteNorm, siteToSpace_sub]

theorem cutMass_pos' (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) {u : ℝ} (hu : 0 < u) : 0 < cutMass ε u := Cutoff.cutMass_pos hε.1 (by linarith [hε.2]) hu

/-- `κ² N³ d_u = d_{Nu}` for `κ = N^{-(3+α)/2}`. -/
theorem scale_cutMass (ε : ℝ) {n u : ℝ} (hn : 0 < n) (hu : 0 < u) : n ^ (-((3 + alphaExp ε) / 2)) * n ^ (-((3 + alphaExp ε) / 2)) * (n ^ 3 * cutMass ε u) = cutMass ε (n * u) := by
  have h1 : n ^ (-((3 + alphaExp ε) / 2)) * n ^ (-((3 + alphaExp ε) / 2)) * n ^ 3 = n ^ (-alphaExp ε) := by
    rw [← Real.rpow_natCast n 3, ← Real.rpow_add hn, ← Real.rpow_add hn]
    congr 1
    push_cast
    ring
  rw [← mul_assoc, h1, cutMass, cutMass, Real.mul_rpow hn.le hu.le, mul_div_assoc]

/-- **The rows of the kernel `Q G`.** -/
theorem isRate_of_rows [Fintype I] (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (H : IsLattices N A p) {X : Type} {pos : X → Space} {q : ℝ → X → I × Site → ℝ≥0∞} {G : ℝ → I → Site → ℝ≥0∞} {c k m a b : ℝ}
    (hc : 0 ≤ c) (hk : 0 ≤ k) (ha : 0 < a)
    (hq : ∀ u ∈ Icc a b, ∀ x i, ∑' z, q u x (i, z) * ENNReal.ofReal (Real.exp (c * ‖pos x - p (i, z)‖ / u)) ≤ ENNReal.ofReal (k * (N i ^ 3 * cutMass ε u / u)))
    (hG : ∀ u ∈ Icc a b, ∀ i, ∑' y, G u i y * ENNReal.ofReal (Real.exp (c * siteNorm y / (N i * u))) ≤ ENNReal.ofReal (m / cutMass ε (N i * u))) :
    IsRate pos p c (Fintype.card I * (k * m)) a b fun u => driftMajorant (fun i => N i ^ (-((3 + alphaExp ε) / 2))) (q u) (G u) := by
  intro u hu x
  have hu0 := ha.trans_le hu.1
  rw [ENNReal.tsum_prod', tsum_fintype]
  have key (i : I) : ∑' y, driftMajorant (fun i => N i ^ (-((3 + alphaExp ε) / 2))) (q u) (G u) x (i, y) * ENNReal.ofReal (Real.exp (c * ‖pos x - p (i, y)‖ / u)) ≤ ENNReal.ofReal (k * m / u) := by
    have hN := one_pos.trans_le (H.one_le i)
    set κ := N i ^ (-((3 + alphaExp ε) / 2)) with hκ
    have hκ0 : 0 < κ := Real.rpow_pos_of_pos hN _
    have hd := cutMass_pos' hε (mul_pos hN hu0)
    have hd' := cutMass_pos' hε hu0
    calc _ ≤ ∑' y, ∑' z, ENNReal.ofReal (κ * κ) * (q u x (i, z) * ENNReal.ofReal (Real.exp (c * ‖pos x - p (i, z)‖ / u)) * (G u i (y - z) * ENNReal.ofReal (Real.exp (c * siteNorm (y - z) / (N i * u))))) := by
          refine ENNReal.tsum_le_tsum fun y => ?_
          rw [driftMajorant, ← ENNReal.tsum_mul_right]
          refine ENNReal.tsum_le_tsum fun z => ?_
          have h1 : Real.exp (c * ‖pos x - p (i, y)‖ / u) ≤ Real.exp (c * ‖pos x - p (i, z)‖ / u) * Real.exp (c * siteNorm (y - z) / (N i * u)) := by
            rw [← Real.exp_add]
            refine Real.exp_le_exp.2 ?_
            have h2 := norm_sub_le_norm_sub_add_norm_sub (pos x) (p (i, z)) (p (i, y))
            rw [H.dist_points] at h2
            have h3 : c * siteNorm (y - z) / (N i * u) = c * (siteNorm (y - z) / N i) / u := by field_simp
            rw [h3, ← add_div, ← mul_add]
            gcongr
          refine (mul_le_mul_right (ENNReal.ofReal_le_ofReal h1) _).trans (le_of_eq ?_)
          rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_mul hκ0.le, ← hκ, abs_of_pos hκ0]
          ring
      _ = ENNReal.ofReal (κ * κ) * ∑' z, q u x (i, z) * ENNReal.ofReal (Real.exp (c * ‖pos x - p (i, z)‖ / u)) * ∑' y, G u i y * ENNReal.ofReal (Real.exp (c * siteNorm y / (N i * u))) := by
          rw [ENNReal.tsum_comm]
          simp only [ENNReal.tsum_mul_left]
          congr 1
          refine tsum_congr fun z => ?_
          congr 1
          exact (Equiv.subRight z).tsum_eq fun y => G u i y * ENNReal.ofReal (Real.exp (c * siteNorm y / (N i * u)))
      _ ≤ ENNReal.ofReal (κ * κ) * (ENNReal.ofReal (k * (N i ^ 3 * cutMass ε u / u)) * ENNReal.ofReal (m / cutMass ε (N i * u))) := by
          rw [ENNReal.tsum_mul_right]
          gcongr
          · exact hq u hu x i
          · exact hG u hu i
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [← scale_cutMass ε hN hu0, ← hκ]
          field_simp
  refine (Finset.sum_le_sum fun i _ => key i).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  ring

/-! ### The rows of the heat kernels -/

/-- `∑_z e^{-s|ξ - p(i,z)|/u} ≤ C (N_i u/s)³`, for `s ≤ 1 ≤ N_i u`. -/
theorem exists_tsum_points_le : ∃ C : ℝ, 0 < C ∧ ∀ {I : Type} {N : I → ℝ} {A : I → Space → Space} {p : I × Site → Space}, IsLattices N A p → ∀ s u : ℝ, 0 < s → s ≤ 1 → 0 < u → ∀ i, 1 ≤ N i * u → ∀ ξ : Space,
    ∑' z, ENNReal.ofReal (Real.exp (-(s * ‖ξ - p (i, z)‖ / u))) ≤ ENNReal.ofReal (C * (N i * u / s) ^ 3) := by
  obtain ⟨C, hC, h⟩ := exists_tsum_exp_le
  refine ⟨C, hC, fun {I N A p} H s u hs hs1 hu i hN ξ => ?_⟩
  have h0 := one_pos.trans_le (H.one_le i)
  have h1 := h (s / (N i * u)) (by positivity) ((div_le_one (by positivity)).2 (hs1.trans hN)) (A i ξ)
  refine le_of_eq_of_le (tsum_congr fun z => ?_) (h1.trans_eq ?_)
  · rw [H.dist]
    congr 3
    field_simp
  · congr 2
    rw [← inv_pow, inv_div]

/-- The envelope of the derivatives of the heat kernels at the length `u`: `C₀ d_u u⁻³ e^{-|ξ-p|/u}/u`. -/
@[expose] noncomputable def envelope (p : I × Site → Space) (ε C₀ u : ℝ) (ξ : Space) (j : I × Site) : ℝ≥0∞ :=
  ENNReal.ofReal (C₀ * cutMass ε u * (u ^ 3)⁻¹ * Real.exp (-(‖ξ - p j‖ / u)) / u)

theorem exists_tsum_envelope_le : ∃ C : ℝ, 0 < C ∧ ∀ {I : Type} {N : I → ℝ} {A : I → Space → Space} {p : I × Site → Space}, IsLattices N A p → ∀ ε ∈ Icc (0 : ℝ) (1 / 5), ∀ C₀ : ℝ, 0 ≤ C₀ →
    ∀ c : ℝ, c ≤ 1 / 2 → ∀ u : ℝ, 0 < u → ∀ i, 1 ≤ N i * u → ∀ ξ : Space,
      ∑' z, envelope p ε C₀ u ξ (i, z) * ENNReal.ofReal (Real.exp (c * ‖ξ - p (i, z)‖ / u)) ≤ ENNReal.ofReal (C₀ * C * (N i ^ 3 * cutMass ε u / u)) := by
  obtain ⟨C, hC, h⟩ := exists_tsum_points_le
  refine ⟨8 * C, by positivity, fun {I N A p} H ε hε C₀ hC₀ c hc u hu i hN ξ => ?_⟩
  have hd := cutMass_pos' hε hu
  have h1 := h H (1 / 2) u (by norm_num) (by norm_num) hu i hN ξ
  have h0 : 0 ≤ C₀ * cutMass ε u * (u ^ 3)⁻¹ / u := by positivity
  calc _ ≤ ∑' z, ENNReal.ofReal (C₀ * cutMass ε u * (u ^ 3)⁻¹ / u) * ENNReal.ofReal (Real.exp (-(1 / 2 * ‖ξ - p (i, z)‖ / u))) := by
        refine ENNReal.tsum_le_tsum fun z => ?_
        rw [envelope, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul h0]
        refine ENNReal.ofReal_le_ofReal ?_
        have h2 : Real.exp (-(‖ξ - p (i, z)‖ / u)) * Real.exp (c * ‖ξ - p (i, z)‖ / u) ≤ Real.exp (-(1 / 2 * ‖ξ - p (i, z)‖ / u)) := by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          have h3 : 0 ≤ ‖ξ - p (i, z)‖ / u := by positivity
          have h4 := mul_le_mul_of_nonneg_right hc h3
          rw [mul_div_assoc, mul_div_assoc]
          linarith
        calc _ = C₀ * cutMass ε u * (u ^ 3)⁻¹ / u * (Real.exp (-(‖ξ - p (i, z)‖ / u)) * Real.exp (c * ‖ξ - p (i, z)‖ / u)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h2 h0
    _ ≤ ENNReal.ofReal (C₀ * cutMass ε u * (u ^ 3)⁻¹ / u) * ENNReal.ofReal (C * (N i * u / (1 / 2)) ^ 3) := by
        rw [ENNReal.tsum_mul_left]
        gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_mul h0]
        congr 1
        field_simp
        ring

/-- The heat kernel of `ℤ³` with a small exponential weight. -/
theorem exists_tsum_flowKernel_le {η : ℝ} (hη : 0 < η) : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c : ℝ, 0 ≤ c → c ≤ c₀ → ∀ ε ∈ Icc (0 : ℝ) (1 / 5), ∀ u : ℝ, 1 ≤ u → ∀ x : Site,
    ∑' z, ENNReal.ofReal |flowKernel ε u (x - z) / u| * ENNReal.ofReal (Real.exp (c * ‖siteToSpace x - siteToSpace z‖ / u)) ≤ ENNReal.ofReal (alphaExp ε * (1 + η) * (cutMass ε u / u)) := by
  obtain ⟨C, hC, h⟩ := exists_tsum_exp_le
  obtain ⟨C₁, hC₁⟩ := heatKernelBounds.1 0 2 two_pos
  set B := |C₁| * C with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨min 1 (η / (B + 1)), by positivity, fun c hc hc0 ε hε u hu x => ?_⟩
  have hu0 := one_pos.trans_le hu
  have hd := cutMass_pos' hε hu0
  have hα : 0 < alphaExp ε := by unfold alphaExp; linarith [hε.1]
  have hK (z : Site) : 0 ≤ smoothingKernel u z := Kernels.heatKernel_nonneg (by positivity) z
  have hs0 : 0 ≤ alphaExp ε * cutMass ε u / u := by positivity
  have h1 : ∑' z, ENNReal.ofReal (smoothingKernel u (x - z)) ≤ ENNReal.ofReal 1 := by
    have h2 := (heatKernelBasic.1 (u ^ 2) (by positivity)).2.1
    have h2' : ∑' z, ENNReal.ofReal (smoothingKernel u (x - z)) = ∑' z, ENNReal.ofReal (smoothingKernel u z) := (Equiv.subLeft x).tsum_eq fun z => ENNReal.ofReal (smoothingKernel u z)
    rw [h2', ← ENNReal.ofReal_tsum_of_nonneg hK h2.summable]
    exact (congrArg ENNReal.ofReal h2.tsum_eq).le
  have h3 : ∑' z, ENNReal.ofReal (smoothingKernel u (x - z)) * ENNReal.ofReal (Real.exp (1 * (‖siteToSpace x - siteToSpace z‖ / u))) ≤ ENNReal.ofReal B := by
    calc _ ≤ ∑' z, ENNReal.ofReal (|C₁| * (u ^ 3)⁻¹) * ENNReal.ofReal (Real.exp (-(1 / u * ‖siteToSpace x - siteToSpace z‖))) := by
          refine ENNReal.tsum_le_tsum fun z => ?_
          rw [← ENNReal.ofReal_mul (hK _), ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h4 := (le_abs_self _).trans (hC₁ (u ^ 2) (one_le_pow₀ hu) (x - z) [] rfl)
          have e1 : (u ^ 2) ^ (-((3 + ((0 : ℕ) : ℝ)) / 2)) = (u ^ 3)⁻¹ := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le, ← Real.rpow_natCast u 3, ← Real.rpow_neg hu0.le]
            norm_num
          rw [e1, Real.sqrt_sq hu0.le, siteNorm, siteToSpace_sub] at h4
          change smoothingKernel u (x - z) ≤ _ at h4
          set d := ‖siteToSpace x - siteToSpace z‖
          calc _ ≤ |C₁| * (u ^ 3)⁻¹ * Real.exp (-(2 * d / u)) * Real.exp (1 * (d / u)) := by
                refine mul_le_mul_of_nonneg_right (h4.trans ?_) (Real.exp_pos _).le
                gcongr
                exact le_abs_self _
            _ = |C₁| * (u ^ 3)⁻¹ * Real.exp (-(1 / u * d)) := by
                rw [mul_assoc _ (Real.exp _), ← Real.exp_add]
                congr 2
                ring
            _ ≤ _ := le_rfl
      _ ≤ ENNReal.ofReal (|C₁| * (u ^ 3)⁻¹) * ENNReal.ofReal (C * ((1 / u) ^ 3)⁻¹) := by
          rw [ENNReal.tsum_mul_left]
          gcongr
          exact h (1 / u) (by positivity) ((div_le_one hu0).2 hu) _
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [hB]
          field_simp
  have h5 := tsum_exp_small hc one_pos (hc0.trans (min_le_left _ _)) zero_le_one hB0 h1 h3
  calc _ = ENNReal.ofReal (alphaExp ε * cutMass ε u / u) * ∑' z, ENNReal.ofReal (smoothingKernel u (x - z)) * ENNReal.ofReal (Real.exp (c * (‖siteToSpace x - siteToSpace z‖ / u))) := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun z => ?_
        have e2 : flowKernel ε u (x - z) / u = alphaExp ε * cutMass ε u / u * smoothingKernel u (x - z) := by rw [flowKernel]; ring
        rw [e2, abs_of_nonneg (mul_nonneg hs0 (hK _)), ENNReal.ofReal_mul hs0, mul_div_assoc c, mul_assoc]
    _ ≤ ENNReal.ofReal (alphaExp ε * cutMass ε u / u) * ENNReal.ofReal (1 + c / 1 * B) := by gcongr
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul hs0]
        refine ENNReal.ofReal_le_ofReal ?_
        have h6 : c / 1 * B ≤ η := by
          rw [div_one]
          calc _ ≤ η / (B + 1) * (B + 1) := mul_le_mul (hc0.trans (min_le_right _ _)) (by linarith) hB0 (by positivity)
            _ = η := div_mul_cancel₀ _ (by positivity)
        calc _ ≤ alphaExp ε * cutMass ε u / u * (1 + η) := mul_le_mul_of_nonneg_left (by linarith) hs0
          _ = _ := by ring

/-- `k_t(v) e^{|v|/t} ≤ C t⁻³ e^{-|v|/t}`. -/
theorem heat_exp_le {t : ℝ} (ht : 0 < t) (v : Space) : spaceHeatKernel t v * Real.exp (‖v‖ / t) ≤ Real.exp 4 * (t ^ 3)⁻¹ * Real.exp (-(‖v‖ / t)) := by
  have h1 : (4 * Real.pi * t ^ 2) ^ (-(3 / 2) : ℝ) ≤ (t ^ 3)⁻¹ := by
    have e1 : (t ^ 3)⁻¹ = (t ^ 2) ^ (-(3 / 2) : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul ht.le, ← Real.rpow_neg ht.le]
      norm_num
    rw [e1]
    refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by norm_num)
    nlinarith [Real.pi_gt_three, sq_nonneg t]
  rw [spaceHeatKernel, mul_assoc (_ ^ _) (Real.exp _), ← Real.exp_add, mul_right_comm (Real.exp 4), ← Real.exp_add, mul_comm (Real.exp (4 + _))]
  refine mul_le_mul h1 (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
  have h2 : (4 + -(‖v‖ / t)) - (-(‖v‖ ^ 2 / (4 * t ^ 2)) + ‖v‖ / t) = (‖v‖ / (2 * t) - 2) ^ 2 := by field_simp; ring
  linarith [sq_nonneg (‖v‖ / (2 * t) - 2)]

/-- `k_u(v) = N³ k_{Nu}(w)` if `|v| = |w|/N`. -/
theorem spaceHeatKernel_scale {n u : ℝ} (hn : 0 < n) (hu : 0 < u) {v w : Space} (h : ‖v‖ = ‖w‖ / n) : spaceHeatKernel u v = n ^ 3 * spaceHeatKernel (n * u) w := by
  have e1 : n ^ 3 = (n ^ 2) ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hn.le]
    norm_num
  have e2 : 4 * Real.pi * (n * u) ^ 2 = n ^ 2 * (4 * Real.pi * u ^ 2) := by ring
  rw [spaceHeatKernel, spaceHeatKernel, e2, Real.mul_rpow (x := n ^ 2) (by positivity) (by positivity), e1, ← mul_assoc, ← mul_assoc, ← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero, one_mul, h]
  congr 3
  field_simp

theorem spaceHeatKernel_nonneg' (u : ℝ) (v : Space) : 0 ≤ spaceHeatKernel u v := by unfold spaceHeatKernel; positivity

/-- The heat kernel of `ℝ³` on the lattices, with a small exponential weight, for large lengths `N_i u`. -/
theorem exists_tsum_cutDensity_le {η : ℝ} (hη : 0 < η) : ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ T : ℝ, 1 ≤ T ∧ ∀ c : ℝ, 0 ≤ c → c ≤ c₀ → ∀ ε ∈ Icc (0 : ℝ) (1 / 5),
    ∀ {I : Type} {N : I → ℝ} {A : I → Space → Space} {p : I × Site → Space}, IsLattices N A p → ∀ u : ℝ, 0 < u → ∀ i, T ≤ N i * u → ∀ ξ : Space,
      ∑' z, ENNReal.ofReal |cutDensity ε u (ξ - p (i, z)) / 2 / u| * ENNReal.ofReal (Real.exp (c * ‖ξ - p (i, z)‖ / u)) ≤ ENNReal.ofReal (alphaExp ε * (1 + η) / 2 * (N i ^ 3 * cutMass ε u / u)) := by
  obtain ⟨C, hC, h⟩ := exists_tsum_exp_le
  obtain ⟨T, hT1, hT⟩ := exists_tsum_heat_le (half_pos hη)
  set B := Real.exp 4 * C with hB
  have hB0 : 0 < B := by positivity
  refine ⟨min 1 (η / 2 / B), by positivity, T, hT1, fun c hc hc0 ε hε {I N A p} H u hu i hN ξ => ?_⟩
  have hn := one_pos.trans_le (H.one_le i)
  set t := N i * u with ht
  have ht1 : 1 ≤ t := hT1.trans hN
  have ht0 : 0 < t := one_pos.trans_le ht1
  have hd := cutMass_pos' hε hu
  have hα : 0 < alphaExp ε := by unfold alphaExp; linarith [hε.1]
  set y := A i ξ
  have hs0 : 0 ≤ alphaExp ε * cutMass ε u / 2 / u * N i ^ 3 := by positivity
  have h1 := hT t hN y
  have h3 : ∑' z, ENNReal.ofReal (spaceHeatKernel t (y - siteToSpace z)) * ENNReal.ofReal (Real.exp (1 * (‖y - siteToSpace z‖ / t))) ≤ ENNReal.ofReal B := by
    calc _ ≤ ∑' z, ENNReal.ofReal (Real.exp 4 * (t ^ 3)⁻¹) * ENNReal.ofReal (Real.exp (-(1 / t * ‖y - siteToSpace z‖))) := by
          refine ENNReal.tsum_le_tsum fun z => ?_
          rw [← ENNReal.ofReal_mul (spaceHeatKernel_nonneg' _ _), ← ENNReal.ofReal_mul (by positivity), one_mul, one_div_mul_eq_div]
          exact ENNReal.ofReal_le_ofReal (heat_exp_le ht0 _)
      _ ≤ ENNReal.ofReal (Real.exp 4 * (t ^ 3)⁻¹) * ENNReal.ofReal (C * ((1 / t) ^ 3)⁻¹) := by
          rw [ENNReal.tsum_mul_left]
          gcongr
          exact h (1 / t) (by positivity) ((div_le_one ht0).2 ht1) _
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [hB]
          field_simp
  have h5 := tsum_exp_small hc one_pos (hc0.trans (min_le_left _ _)) (by positivity) hB0.le h1 h3
  calc _ = ENNReal.ofReal (alphaExp ε * cutMass ε u / 2 / u * N i ^ 3) * ∑' z, ENNReal.ofReal (spaceHeatKernel t (y - siteToSpace z)) * ENNReal.ofReal (Real.exp (c * (‖y - siteToSpace z‖ / t))) := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun z => ?_
        have e1 : spaceHeatKernel u (ξ - p (i, z)) = N i ^ 3 * spaceHeatKernel t (y - siteToSpace z) := spaceHeatKernel_scale hn hu (H.dist i ξ z)
        have e2 : cutDensity ε u (ξ - p (i, z)) / 2 / u = alphaExp ε * cutMass ε u / 2 / u * N i ^ 3 * spaceHeatKernel t (y - siteToSpace z) := by rw [cutDensity, e1]; ring
        have e3 : c * ‖ξ - p (i, z)‖ / u = c * (‖y - siteToSpace z‖ / t) := by rw [H.dist, ht]; field_simp; rfl
        rw [e2, e3, abs_of_nonneg (mul_nonneg hs0 (spaceHeatKernel_nonneg' _ _)), ENNReal.ofReal_mul hs0, mul_assoc]
    _ ≤ ENNReal.ofReal (alphaExp ε * cutMass ε u / 2 / u * N i ^ 3) * ENNReal.ofReal (1 + η / 2 + c / 1 * B) := by gcongr
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul hs0]
        refine ENNReal.ofReal_le_ofReal ?_
        have h6 : c / 1 * B ≤ η / 2 := by
          rw [div_one]
          calc _ ≤ η / 2 / B * B := mul_le_mul_of_nonneg_right (hc0.trans (min_le_right _ _)) hB0.le
            _ = η / 2 := div_mul_cancel₀ _ hB0.ne'
        calc _ ≤ alphaExp ε * cutMass ε u / 2 / u * N i ^ 3 * (1 + η) := mul_le_mul_of_nonneg_left (by linarith) hs0
          _ = _ := by ring

end Phi44Eps.Proofs.BackPath
