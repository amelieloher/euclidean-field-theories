module

public import Phi44Eps.Proofs.S9.Derivatives.Probe
import Phi44Eps.Proofs.S5.GrowingSource.LocalFunctions
import Phi44Eps.Proofs.S7.FiniteFlow.Entry
import Phi44Eps.Proofs.S9.Derivatives.Local
import Phi44Eps.Proofs.S9.LogZ.Cumulants
import Phi44Eps.Proofs.S9.LogZ.Jet
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Cutting off the source

Paper `paper/phi44eps.tex`, lines 2869–2877 (proof of Proposition 9.4). For a source `h` with finite support let `h'` be its restriction to the ball of radius `s R` around `x₁`. The function `h - h'` is a finite sum of
multiples of unit probes at the corners of the cells of mesh `R/2`, so (e.src.local) with one more probe bounds the change of a cumulant from `h'` to `h` by `K |h|_{R,x₁} e^{-c's}`.
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.Derivatives

/-- The restriction of `h` to the ball of radius `ρ` around `x`. -/
noncomputable def cutAround (x : Space) (ρ : ℝ) (h : Field) : Field := fun z => if ‖siteToSpace z - x‖ ≤ ρ then h z else 0

theorem cutAround_eq_zero {x : Space} {ρ : ℝ} (h : Field) {z : Site} (hz : ρ < ‖siteToSpace z - x‖) : cutAround x ρ h z = 0 := ite_eq_right (not_le.2 hz)

theorem abs_cutAround_le (x : Space) (ρ : ℝ) (h : Field) (z : Site) : |cutAround x ρ h z| ≤ |h z| := by
  unfold cutAround
  split_ifs
  · rfl
  · rw [abs_zero]
    exact abs_nonneg _

variable {c C ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}

/-- A function with finite support that is zero in the ball of radius `s R` around `x₀`, as a finite sum of multiples of unit probes. -/
private theorem exists_probes (hR : 0 < R) {a s : ℝ} (ha : 0 ≤ a) {x₀ : Space} {d : Field} (hd : d.support.Finite)
    (hbound : ∀ z, |d z| ≤ a * probeSize ε R * (1 + ‖siteToSpace z - x₀‖ / R)) (hzero : ∀ z, ‖siteToSpace z - x₀‖ ≤ s * R → d z = 0) :
    ∃ (M : Finset Site) (r : Site → Field), (∀ m, IsUnitProbe ε R (cellPoint R m) (r m)) ∧ (∀ m ∈ M, s - 1 ≤ ‖cellPoint R m - x₀‖ / R) ∧
      ∀ z, d z = ∑ m ∈ M, a * (2 + ‖cellPoint R m - x₀‖ / R) * r m z := by
  classical
  have hν := probeSize_pos (ε := ε) hR
  let b : Site → ℝ := fun m => a * (2 + ‖cellPoint R m - x₀‖ / R)
  have hb0 (m : Site) : 0 ≤ b m := by positivity
  have hdist (z : Site) : ‖siteToSpace z - x₀‖ / R ≤ ‖cellPoint R (cell R z) - x₀‖ / R + 1 := by
    rw [div_add_one hR.ne']
    refine div_le_div_of_nonneg_right ?_ hR.le
    linarith [norm_sub_le_norm_sub_add_norm_sub (siteToSpace z) (cellPoint R (cell R z)) x₀, norm_sub_cellPoint_le hR z]
  have hdb (z : Site) : |d z| ≤ probeSize ε R * b (cell R z) := by
    refine (hbound z).trans ?_
    have := mul_le_mul_of_nonneg_left (hdist z) (mul_nonneg ha hν.le)
    simp only [b]
    linarith
  refine ⟨hd.toFinset.image (cell R), fun m z => if cell R z = m then d z / b m else 0, fun m => ⟨fun z => ?_, fun z hz => ?_⟩, fun m hm => ?_, fun z => ?_⟩
  · beta_reduce
    split_ifs with h
    · rw [abs_div, abs_of_nonneg (hb0 m)]
      exact div_le_of_le_mul₀ (hb0 m) hν.le (h ▸ hdb z)
    · rw [abs_zero]
      exact hν.le
  · refine ite_eq_right fun h => ?_
    rw [← h] at hz
    exact absurd (norm_sub_cellPoint_le hR z) (not_le.2 hz)
  · obtain ⟨z, hz, rfl⟩ := mem_image.1 hm
    have h1 : s * R < ‖siteToSpace z - x₀‖ := by
      by_contra h
      exact (by simpa using hz : d z ≠ 0) (hzero z (not_lt.1 h))
    have h2 := (lt_div_iff₀ hR).2 h1
    linarith [hdist z]
  · have h1 : ∀ m, a * (2 + ‖cellPoint R m - x₀‖ / R) * (if cell R z = m then d z / b m else 0) = if cell R z = m then d z else 0 := fun m => by
      split_ifs with h
      · rcases eq_or_ne (b m) 0 with h0 | h0
        · have h2 := hdb z
          rw [h, h0, mul_zero] at h2
          rw [abs_nonpos_iff.1 h2, zero_div, mul_zero]
        · exact mul_div_cancel₀ _ h0
      · rw [mul_zero]
    simp only [h1, sum_ite_eq]
    split_ifs with h
    · rfl
    · by_contra hne
      exact h (mem_image_of_mem _ (by simpa using hne))

/-- `(2 + ρ) e^{-4κρ} ≤ (2 + 1/κ) e^{κ} e^{-κs} e^{-κρ}` for `ρ ≥ max(s - 1, 0)`. -/
private theorem weight_le {κ ρ s : ℝ} (hκ : 0 < κ) (hρ : 0 ≤ ρ) (hs : s - 1 ≤ ρ) :
    (2 + ρ) * Real.exp (-(4 * κ * ρ)) ≤ (2 + κ⁻¹) * Real.exp κ * Real.exp (-(κ * s)) * Real.exp (-(κ * ρ)) := by
  have h1 : 2 + ρ ≤ (2 + κ⁻¹) * Real.exp (κ * ρ) := by
    have h2 := Real.add_one_le_exp (κ * ρ)
    have h3 : ρ = κ⁻¹ * (κ * ρ) := by rw [inv_mul_cancel_left₀ hκ.ne']
    have h4 : κ⁻¹ * (κ * ρ) ≤ κ⁻¹ * Real.exp (κ * ρ) := mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 hκ.le)
    have h5 : 0 ≤ κ * ρ := by positivity
    rw [add_mul]
    linarith
  have h6 : Real.exp (κ * ρ) * Real.exp (-(4 * κ * ρ)) ≤ Real.exp κ * Real.exp (-(κ * s)) * Real.exp (-(κ * ρ)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    nlinarith [mul_le_mul_of_nonneg_left hs hκ.le, mul_nonneg hκ.le hρ]
  calc _ ≤ (2 + κ⁻¹) * Real.exp (κ * ρ) * Real.exp (-(4 * κ * ρ)) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = (2 + κ⁻¹) * (Real.exp (κ * ρ) * Real.exp (-(4 * κ * ρ))) := by ring
    _ ≤ (2 + κ⁻¹) * (Real.exp κ * Real.exp (-(κ * s)) * Real.exp (-(κ * ρ))) := mul_le_mul_of_nonneg_left h6 (by positivity)
    _ = _ := by ring

/-- **Cutting off the source** (lines 2869–2877). -/
theorem exists_cut (hc : 0 < c) (C : ℝ) (l : ℕ) (hl : 1 ≤ l) : ∃ K c' : ℝ, 0 ≤ K ∧ 0 < c' ∧ ∀ {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}, Decaying c C ε g lam R →
    ∀ h : Field, h.support.Finite → ∀ (x : Fin l → Space) (q : Fin l → Field), (∀ i, IsUnitProbe ε R (x i) (q i)) → ∀ (i₀ : Fin l) (s : ℝ),
      |logZDeriv (cutLaw ε g lam R h) q - logZDeriv (cutLaw ε g lam R (cutAround (x i₀) (s * R) h)) q| ≤ K * sourceAmplitude ε R (x i₀) h * Real.exp (-(c' * s)) := by
  obtain ⟨K, c₀, hK, hc₀, key⟩ := exists_diam_decay hc C (l + 1) (by omega)
  set κ := c₀ / 4 with hκdef
  have hκ : 0 < κ := by positivity
  have hc4 : c₀ = 4 * κ := by rw [hκdef]; ring
  obtain ⟨S, hS, hsum⟩ := exists_cell_sum hκ
  refine ⟨K * ((2 + κ⁻¹) * Real.exp κ) * S, κ, by positivity, hκ, fun {ε g lam R} H h hh x q hq i₀ s => ?_⟩
  have hR := H.pos
  set x₀ := x i₀
  set a := sourceAmplitude ε R x₀ h
  have ha : 0 ≤ a := amplitudeFrom_nonneg hR fun _ => norm_nonneg _
  have hhs := isSource_of_finite hh
  set h' := cutAround x₀ (s * R) h with hh'
  have hh'f : h'.support.Finite := hh.subset fun z hz hz' => hz (abs_nonpos_iff.1 ((abs_cutAround_le _ _ _ _).trans_eq (by rw [hz', abs_zero])))
  set d : Field := h - h' with hd
  have hdz (z : Site) : d z = if ‖siteToSpace z - x₀‖ ≤ s * R then 0 else h z := by
    simp only [hd, hh', Pi.sub_apply, cutAround]
    split_ifs <;> simp
  have hdf : d.support.Finite := hh.subset fun z hz hz' => hz (by rw [hdz, hz', ite_self])
  obtain ⟨M, r, hr, hfar, hdec⟩ := exists_probes (ε := ε) (s := s) hR ha (x₀ := x₀) hdf (fun z => by
    refine le_trans ?_ (abs_le_amplitudeFrom hR (fun _ => norm_nonneg _) (hhs.bddAbove ε hR x₀) z)
    rw [hdz]
    split_ifs
    · rw [abs_zero]
      exact abs_nonneg _
    · rfl) fun z hz => by rw [hdz, ite_eq_left hz]
  have hqf (i : Fin l) : (q i).support.Finite := probe_finite (hq i)
  -- the cumulant with the additional entry `d`
  have hbound (k : Field) (hk : IsSource k) : |logZDeriv (cutLaw ε g lam R k) (Fin.snoc (α := fun _ => Field) q d)| ≤
      K * ((2 + κ⁻¹) * Real.exp κ) * S * a * Real.exp (-(κ * s)) := by
    have hμ := (H.facts hk).2.1
    set μ := cutLaw ε g lam R k
    let b : M → ℝ := fun m => a * (2 + ‖cellPoint R m - x₀‖ / R)
    have hpair : fieldPairing d = fun φ => ∑ m : M, b m * fieldPairing (r m) φ := by
      funext φ
      have hsm (m : Site) : Summable fun z => r m z * φ z := summable_of_hasFiniteSupport ((probe_finite (hr m)).subset fun z hz => left_ne_zero_of_mul hz)
      rw [sum_coe_sort M fun m => a * (2 + ‖cellPoint R m - x₀‖ / R) * fieldPairing (r m) φ]
      simp only [fieldPairing, ← tsum_mul_left]
      rw [← Summable.tsum_finsetSum fun m _ => (hsm m).mul_left _]
      exact tsum_congr fun z => by rw [hdec z, sum_mul]; exact sum_congr rfl fun m _ => by ring
    have hexp : logZDeriv μ (Fin.snoc (α := fun _ => Field) q d) = ∑ m : M, b m * logZDeriv μ (Fin.snoc (α := fun _ => Field) q (r m)) := by
      simp only [LogZ.logZDeriv_snoc, hpair]
      exact FiniteFlow.jointCumulant_sum_entry μ (fun i => fieldPairing (q i)) b (fun m => fieldPairing (r m)) fun m Q =>
        (GrowingSource.isLocal_prod Q fun o => by
          rcases o with _ | i
          · exact LogZ.isLocal_fieldPairing (probe_finite (hr m))
          · exact LogZ.isLocal_fieldPairing (hqf i)).integrable hμ
    have hterm (m : Site) (hm : m ∈ M) : |a * (2 + ‖cellPoint R m - x₀‖ / R) * logZDeriv μ (Fin.snoc (α := fun _ => Field) q (r m))| ≤
        a * K * ((2 + κ⁻¹) * Real.exp κ * Real.exp (-(κ * s))) * Real.exp (-(κ * ‖cellPoint R m - x₀‖ / R)) := by
      set ρ := ‖cellPoint R m - x₀‖ / R with hρ
      have hρ0 : 0 ≤ ρ := by positivity
      have h1 := key H k hk (Fin.snoc (α := fun _ => Space) x (cellPoint R m)) (Fin.snoc (α := fun _ => Field) q (r m)) fun i => by
        refine Fin.lastCases ?_ (fun j => ?_) i
        · rw [Fin.snoc_last, Fin.snoc_last]
          exact hr m
        · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact hq j
      have h2 := norm_sub_le_configDiam (Fin.snoc (α := fun _ => Space) x (cellPoint R m)) (Fin.last l) i₀.castSucc
      rw [Fin.snoc_last, Fin.snoc_castSucc] at h2
      have h3 : Real.exp (-(c₀ * configDiam (Fin.snoc (α := fun _ => Space) x (cellPoint R m)) / R)) ≤ Real.exp (-(4 * κ * ρ)) := by
        refine Real.exp_le_exp.2 (neg_le_neg ?_)
        rw [hc4, hρ, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h2 hR.le) (by positivity)
      have h4 := weight_le hκ hρ0 (hfar m hm)
      rw [abs_mul, abs_of_nonneg (by positivity), mul_div_assoc]
      calc _ ≤ a * (2 + ρ) * (K * Real.exp (-(4 * κ * ρ))) :=
            mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h3 hK)) (by positivity)
        _ = a * K * ((2 + ρ) * Real.exp (-(4 * κ * ρ))) := by ring
        _ ≤ a * K * ((2 + κ⁻¹) * Real.exp κ * Real.exp (-(κ * s)) * Real.exp (-(κ * ρ))) := mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = _ := by ring
    rw [hexp, sum_coe_sort M fun m => a * (2 + ‖cellPoint R m - x₀‖ / R) * logZDeriv μ (Fin.snoc (α := fun _ => Field) q (r m))]
    calc _ ≤ ∑ m ∈ M, a * K * ((2 + κ⁻¹) * Real.exp κ * Real.exp (-(κ * s))) * Real.exp (-(κ * ‖cellPoint R m - x₀‖ / R)) :=
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum hterm)
      _ ≤ a * K * ((2 + κ⁻¹) * Real.exp κ * Real.exp (-(κ * s))) * S := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (hsum R hR x₀ M) (by positivity)
      _ = _ := by ring
  have hline (t : ℝ) := H.hasDerivAt_line hl (isSource_of_finite hh'f) hqf hdf t
  have h5 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.univ) (C := K * ((2 + κ⁻¹) * Real.exp κ) * S * a * Real.exp (-(κ * s)))
    (fun t _ => (hline t).hasDerivWithinAt) (fun t _ => hbound _ (isSource_line (isSource_of_finite hh'f) hdf t)) convex_univ (Set.mem_univ 0) (Set.mem_univ 1)
  simp only [one_smul, zero_smul, add_zero, hd, add_sub_cancel, sub_zero, norm_one, mul_one, Real.norm_eq_abs] at h5
  exact h5

end Phi44Eps.Proofs.Derivatives
