module

public import Phi44Eps.Proofs.S9.Transfer.Exchange
public import Phi44Eps.Statements.S9.Transfer
import Phi44Eps.Proofs.S9.PathPosed.Kernels
import Phi44Eps.Proofs.S9.PathPosed.Systems
import Phi44Eps.Proofs.S9.Transfer.OneLawControl
import Phi44Eps.Proofs.S9.Transfer.Situations
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# The kernels of situation (a)

The kernel `Q_r` between the points `O_i(x/N_i)` of the two lattices decays faster than every power (`latticeKernel_rapid`), and so do the kernels `Q^{(i)}` and `Q^{(i)}-Q` on `ℤ³`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace Phi44Eps.Proofs.Transfer

open PathPosed

theorem summable_fast_mul {f G : Site → ℝ} (hf : Fast f) (hG : Tempered G) : Summable fun y => f y * G y := by
  obtain ⟨g, a, ha, h⟩ := hG
  obtain ⟨c, hc, h'⟩ := hf (g + 4)
  refine Summable.of_norm_bounded (summable_weight.mul_left (c * a)) fun y => ?_
  have hy := siteWeight_pos y
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  refine (mul_le_mul (h' y) (h y) (abs_nonneg _) (by positivity)).trans_eq ?_
  rw [pow_add]
  field_simp

theorem cutDensity_neg (ε u : ℝ) (x : Space) : cutDensity ε u (-x) = cutDensity ε u x := by
  rw [cutDensity, cutDensity, spaceHeatKernel, spaceHeatKernel, norm_neg]

theorem scaledSite_neg (L : ℝ) (y : Site) : scaledSite L (-y) = -scaledSite L y := by
  have h0 : scaledSite L 0 = 0 := by simpa using scaledSite_sub L 0 0
  have h := scaledSite_sub L 0 y
  rwa [zero_sub, h0, zero_sub] at h

/-- `Q_u(p-p')` decays in `p` faster than every power, with a loss in `p'`. -/
theorem exists_cutDensity_decay (ε : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Icc a b, ∀ p p' : Space, |cutDensity ε u (p - p')| ≤ C * ((1 + ‖p‖) ^ m)⁻¹ * (1 + ‖p'‖) ^ m := by
  have hb := ha.trans_le hab
  obtain ⟨C, hC, h⟩ := exists_cutDensity_le ε ha hab
  have hc : 0 < 1 / b := by positivity
  refine ⟨2 * b * C * (m.factorial * ((1 / b)⁻¹) ^ m * Real.exp (1 / b)), by positivity, fun u hu p p' => ?_⟩
  have hu0 := ha.trans_le hu.1
  have h1 := h u hu (p - p')
  rw [abs_div, abs_div, abs_of_pos hu0, abs_two, div_div, div_le_iff₀ (by positivity)] at h1
  have h2 := exp_le_pow hc (norm_nonneg (p - p')) m
  have h3 : ((1 + ‖p - p'‖) ^ m)⁻¹ ≤ ((1 + ‖p‖) ^ m)⁻¹ * (1 + ‖p'‖) ^ m := by
    rw [inv_mul_eq_div, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ m
    have h4 : ‖p‖ ≤ ‖p - p'‖ + ‖p'‖ := by simpa using norm_add_le (p - p') p'
    nlinarith [norm_nonneg (p - p'), norm_nonneg p']
  calc _ ≤ C * Real.exp (-(1 / b * ‖p - p'‖)) * (2 * u) := h1
    _ ≤ C * (m.factorial * ((1 / b)⁻¹) ^ m * Real.exp (1 / b) * (((1 + ‖p‖) ^ m)⁻¹ * (1 + ‖p'‖) ^ m)) * (2 * b) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))) hC) (by linarith [hu.2]) (by positivity) (by positivity)
    _ = _ := by ring

variable {ε : ℝ} {N : Fin 2 → ℝ} {O : Fin 2 → Space ≃ₗᵢ[ℝ] Space} {a b r : ℝ}

/-- `Q_r` between the points of the two lattices, with the factors of the sources. -/
@[expose] noncomputable def latticeKernel (ε : ℝ) (N : Fin 2 → ℝ) (O : Fin 2 → Space ≃ₗᵢ[ℝ] Space) (r : ℝ) (i i' : Fin 2) (z y : Site) : ℝ :=
  N i ^ (-((3 + alphaExp ε) / 2)) * (cutDensity ε r (O i (scaledSite (N i) z) - O i' (scaledSite (N i') y)) * N i' ^ (-((3 + alphaExp ε) / 2)))

private theorem point_norm (hN : ∀ i, 1 ≤ N i) (i : Fin 2) (z : Site) : 1 + ‖O i (scaledSite (N i) z)‖ ≤ siteWeight z ∧ siteWeight z ≤ N i * (1 + ‖O i (scaledSite (N i) z)‖) := by
  have h0 := one_pos.trans_le (hN i)
  have e : ‖O i (scaledSite (N i) z)‖ = (N i)⁻¹ * siteNorm z := by
    rw [LinearIsometryEquiv.norm_map, scaledSite, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 h0.le)]
    rfl
  have h1 : 0 ≤ siteNorm z := norm_nonneg _
  rw [e, siteWeight]
  refine ⟨?_, ?_⟩
  · have := mul_le_of_le_one_left h1 (inv_le_one_of_one_le₀ (hN i))
    linarith
  · rw [mul_add, mul_inv_cancel_left₀ h0.ne']
    linarith [hN i]

/-- `Q_r(x - ·)` at the points of a lattice decays faster than every power. -/
theorem point_fast (hN : ∀ i, 1 ≤ N i) (ha : 0 < a) (hr : r ∈ Icc a b) (i : Fin 2) (x : Space) : Fast fun y => cutDensity ε r (x - O i (scaledSite (N i) y)) := by
  intro m
  obtain ⟨C, hC, h⟩ := exists_cutDensity_decay ε ha (hr.1.trans hr.2) m
  have h0 := one_pos.trans_le (hN i)
  refine ⟨C * (N i) ^ m * (1 + ‖x‖) ^ m, by positivity, fun y => ?_⟩
  have h1 := h r hr (O i (scaledSite (N i) y)) x
  rw [← neg_sub, cutDensity_neg] at h1
  have h2 := (point_norm (O := O) hN i y).2
  have h3 : ((1 + ‖O i (scaledSite (N i) y)‖) ^ m)⁻¹ ≤ N i ^ m * (siteWeight y ^ m)⁻¹ := by
    have hw := siteWeight_pos y
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← mul_pow]
    exact pow_le_pow_left₀ hw.le h2 m
  exact h1.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hC) (by positivity)).trans_eq (by ring))

theorem latticeKernel_symm (r : ℝ) (i i' : Fin 2) (z y : Site) : latticeKernel ε N O r i i' z y = latticeKernel ε N O r i' i y z := by
  rw [latticeKernel, latticeKernel, ← cutDensity_neg, neg_sub]
  ring

private theorem latticeKernel_le (hN : ∀ i, 1 ≤ N i) (ha : 0 < a) (hr : r ∈ Icc a b) (i i' : Fin 2) (m : ℕ) : ∃ κ : ℝ, 0 ≤ κ ∧ ∀ z y, |latticeKernel ε N O r i i' z y| ≤ κ * (siteWeight z ^ m)⁻¹ * siteWeight y ^ m := by
  obtain ⟨C, hC, h⟩ := exists_cutDensity_decay ε ha (hr.1.trans hr.2) m
  have h0 := one_pos.trans_le (hN i)
  have h0' := one_pos.trans_le (hN i')
  have hs := Real.rpow_pos_of_pos h0 (-((3 + alphaExp ε) / 2))
  have hs' := Real.rpow_pos_of_pos h0' (-((3 + alphaExp ε) / 2))
  refine ⟨N i ^ (-((3 + alphaExp ε) / 2)) * (C * N i ^ m * N i' ^ (-((3 + alphaExp ε) / 2))), by positivity, fun z y => ?_⟩
  have h2 := (point_norm (O := O) hN i z).2
  have h2' := (point_norm (O := O) hN i' y).1
  have hw := siteWeight_pos z
  have hw' := siteWeight_pos y
  have h3 : ((1 + ‖O i (scaledSite (N i) z)‖) ^ m)⁻¹ ≤ N i ^ m * (siteWeight z ^ m)⁻¹ := by
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← mul_pow]
    exact pow_le_pow_left₀ hw.le h2 m
  have h4 : (1 + ‖O i' (scaledSite (N i') y)‖) ^ m ≤ siteWeight y ^ m := pow_le_pow_left₀ (by positivity) h2' m
  rw [latticeKernel, abs_mul, abs_mul, abs_of_pos hs, abs_of_pos hs']
  calc _ ≤ N i ^ (-((3 + alphaExp ε) / 2)) * (C * (N i ^ m * (siteWeight z ^ m)⁻¹) * siteWeight y ^ m * N i' ^ (-((3 + alphaExp ε) / 2))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ((h r hr _ _).trans ?_) hs'.le) hs.le
        exact mul_le_mul (mul_le_mul_of_nonneg_left h3 hC) h4 (by positivity) (by positivity)
    _ = _ := by ring

theorem latticeKernel_rapid (hN : ∀ i, 1 ≤ N i) (ha : 0 < a) (hr : r ∈ Icc a b) (i i' : Fin 2) : RapidKernel (latticeKernel ε N O r i i') := by
  intro m
  obtain ⟨κ, h0, h⟩ := latticeKernel_le (ε := ε) (O := O) hN ha hr i i' m
  obtain ⟨κ', h0', h'⟩ := latticeKernel_le (ε := ε) (O := O) hN ha hr i' i m
  refine ⟨κ + κ', add_nonneg h0 h0', fun z y => ⟨(h z y).trans ?_, ?_⟩⟩
  · have hw := siteWeight_pos z
    have hw' := siteWeight_pos y
    gcongr
    linarith
  · have hw := siteWeight_pos z
    have hw' := siteWeight_pos y
    rw [latticeKernel_symm]
    refine (h' y z).trans ?_
    gcongr
    linarith

/-- The kernel `Q` on the `i`-th lattice. -/
@[expose] noncomputable def ownKernel (ε : ℝ) (N : Fin 2 → ℝ) (i : Fin 2) (r : ℝ) (y : Site) : ℝ := N i ^ (-(3 + alphaExp ε)) * cutDensity ε r (scaledSite (N i) y)

theorem latticeKernel_self (hN : ∀ i, 1 ≤ N i) (r : ℝ) (i : Fin 2) (z y : Site) : latticeKernel ε N O r i i z y = ownKernel ε N i r (z - y) := by
  have h0 := one_pos.trans_le (hN i)
  have e : N i ^ (-((3 + alphaExp ε) / 2)) * N i ^ (-((3 + alphaExp ε) / 2)) = N i ^ (-(3 + alphaExp ε)) := by
    rw [← Real.rpow_add h0]
    congr 1
    ring
  rw [latticeKernel, ownKernel, ← map_sub, cutDensity_isometry, scaledSite_sub, ← e]
  ring

theorem ownKernel_neg (i : Fin 2) (r : ℝ) (y : Site) : ownKernel ε N i r (-y) = ownKernel ε N i r y := by
  rw [ownKernel, ownKernel, scaledSite_neg, cutDensity_neg]

theorem ownKernel_fast (hN : ∀ i, 1 ≤ N i) (ha : 0 < a) (hr : r ∈ Icc a b) (i : Fin 2) : Fast (ownKernel ε N i r) := by
  intro m
  obtain ⟨c, hc, h⟩ := point_fast (ε := ε) (O := fun _ => LinearIsometryEquiv.refl ℝ Space) hN ha hr i 0 m
  have h0 := one_pos.trans_le (hN i)
  have hs := Real.rpow_pos_of_pos h0 (-(3 + alphaExp ε))
  refine ⟨N i ^ (-(3 + alphaExp ε)) * c, by positivity, fun y => ?_⟩
  have h1 := h y
  simp only [zero_sub, cutDensity_neg, LinearIsometryEquiv.coe_refl, id_eq] at h1
  rw [ownKernel, abs_mul, abs_of_pos hs, mul_assoc]
  exact mul_le_mul_of_nonneg_left h1 hs.le

theorem ownKernel_bounded (ha : 0 < a) (hab : a ≤ b) (i : Fin 2) : ∃ κ : ℝ, ∀ r ∈ Icc a b, ∀ y, |ownKernel ε N i r y| ≤ κ := by
  obtain ⟨C, hC, h⟩ := exists_cutDensity_decay ε ha hab 0
  refine ⟨|N i ^ (-(3 + alphaExp ε))| * C, fun r hr y => ?_⟩
  rw [ownKernel, abs_mul]
  exact mul_le_mul_of_nonneg_left (by simpa using h r hr (scaledSite (N i) y) 0) (abs_nonneg _)

theorem ownKernel_continuousOn (ha : 0 < a) (i : Fin 2) (y : Site) : ContinuousOn (fun r => ownKernel ε N i r y) (Icc a b) := by
  have h := (continuousOn_cutDensity ε (b := b) ha (scaledSite (N i) y)).mul (continuousOn_id.const_mul 2)
  refine (h.const_mul (N i ^ (-(3 + alphaExp ε)))).congr fun u hu => ?_
  have hu0 := (ha.trans_le hu.1).ne'
  change N i ^ (-(3 + alphaExp ε)) * cutDensity ε u (scaledSite (N i) y) = N i ^ (-(3 + alphaExp ε)) * (cutDensity ε u (scaledSite (N i) y) / 2 / u * (2 * u))
  field_simp

theorem kernelError_fast (hN : ∀ i, 1 ≤ N i) (ha : 0 < a) (hr : r ∈ Icc a b) (i : Fin 2) : Fast (kernelError ε N i r) := by
  have h0 := one_pos.trans_le (hN i)
  have h1 : Fast (flowKernel ε (N i * r)) := fun m => by
    obtain ⟨κ, hκ, h⟩ := exists_flowKernel_decay ε (mul_pos h0 (ha.trans_le hr.1)) (le_refl (N i * r)) m
    exact ⟨κ, hκ, h _ ⟨le_rfl, le_rfl⟩⟩
  intro m
  obtain ⟨c, hc, h⟩ := (h1.add ((ownKernel_fast (ε := ε) hN ha hr i).div (-1))) m
  refine ⟨c, hc, fun y => ?_⟩
  refine (le_of_eq ?_).trans (h y)
  dsimp only
  rw [div_neg, div_one, ← sub_eq_add_neg]
  rfl

theorem kernelError_neg (i : Fin 2) (r : ℝ) (y : Site) : kernelError ε N i r (-y) = kernelError ε N i r y := by
  have h := ownKernel_neg (ε := ε) (N := N) i r y
  rw [ownKernel, ownKernel] at h
  rw [kernelError, kernelError, flowKernel_neg, h]

theorem flowKernel_split (i : Fin 2) (r : ℝ) : flowKernel ε (N i * r) = fun y => kernelError ε N i r y + ownKernel ε N i r y := by
  funext y
  rw [kernelError, ownKernel, sub_add_cancel]

end Phi44Eps.Proofs.Transfer
