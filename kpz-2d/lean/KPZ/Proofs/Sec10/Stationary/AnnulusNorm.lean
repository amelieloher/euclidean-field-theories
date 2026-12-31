module

public import KPZ.Proofs.Sec10.Stationary.Observables
import KPZ.Proofs.Sec10.Stationary.Annuli
import KPZ.Proofs.Sec10.Stationary.Cover
import KPZ.Proofs.Sec10.Stationary.Moments
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Calculus
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean

/-! The weighted stationary norm in terms of the uniform disk norm, Step 1
of Proposition 10.4. -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace KPZ.StationaryProof

open Foundations

private theorem geom_sum_bound {q : ℝ} (h₀ : 0 ≤ q) (h₁ : q < 1) (m : ℕ) :
    (∑ j ∈ Finset.range m, q ^ j) ≤ (1 - q)⁻¹ := by
  rw [← one_div]
  apply (le_div_iff₀ (sub_pos.2 h₁)).2
  rw [mul_comm _ (1 - q)]
  have he : (1 - q) * (∑ j ∈ Finset.range m, q ^ j) = 1 - q ^ m := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
  rw [he]
  linarith only [pow_nonneg h₀ m]

private theorem lp_annulus_sum {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {p' : ℝ≥0∞} (hp' : 1 ≤ p') {m : ℕ} {q B D₀ : ℝ}
    (hq₀ : 0 ≤ q) (hq₁ : q < 1) (hB : 0 ≤ B)
    {E : ℕ → Ω → ℝ} {U : Ω → ℝ} (hEmem : ∀ j ≤ m, MemLp (E j) p' P)
    (hEn : ∀ j ≤ m, lpNorm (E j) p' P ≤ B) (hUmem : MemLp U p' P)
    (hUnorm : lpNorm U p' P ≤ D₀ * B) :
    let W := (∑ j ∈ Finset.range (m + 1), q ^ j • E j) + q ^ m • U
    MemLp W p' P ∧ lpNorm W p' P ≤ ((1 - q)⁻¹ + D₀) * B := by
  let W := (∑ j ∈ Finset.range (m + 1), q ^ j • E j) + q ^ m • U
  have hterms j (hj : j ∈ Finset.range (m + 1)) : MemLp (q ^ j • E j) p' P :=
    (hEmem j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).const_smul (q ^ j)
  have htotal : MemLp (∑ j ∈ Finset.range (m + 1), q ^ j • E j) p' P :=
    by simpa only [← Finset.sum_apply] using memLp_finsetSum (Finset.range (m + 1)) hterms
  have hWm : MemLp W p' P := htotal.add (hUmem.const_smul (q ^ m))
  have hWn : lpNorm W p' P ≤ ((1 - q)⁻¹ + D₀) * B := by
    have hlam j (hj : j ∈ Finset.range (m + 1)) : lpNorm (q ^ j • E j) p' P ≤ q ^ j * B := by
      rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg (pow_nonneg hq₀ _)]
      exact mul_le_mul_of_nonneg_left (hEn j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) (pow_nonneg hq₀ _)
    have hsum : lpNorm (∑ j ∈ Finset.range (m + 1), q ^ j • E j) p' P ≤ (1 - q)⁻¹ * B := calc
      _ ≤ ∑ j ∈ Finset.range (m + 1), lpNorm (q ^ j • E j) p' P :=
        lpNorm_sum_le hterms hp'
      _ ≤ ∑ j ∈ Finset.range (m + 1), q ^ j * B := Finset.sum_le_sum hlam
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (geom_sum_bound hq₀ hq₁ _) hB
    have htail : lpNorm (q ^ m • U) p' P ≤ D₀ * B := by
      rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg (pow_nonneg hq₀ _)]
      exact (mul_le_of_le_one_left lpNorm_nonneg (pow_le_one₀ hq₀ hq₁.le)).trans hUnorm
    have h := lpNorm_add_le htotal hp'
      (g := q ^ m • U)
    dsimp only [W]
    linarith only [h, hsum, htail, add_mul (1 - q)⁻¹ D₀ B]
  exact ⟨hWm, hWn⟩

public theorem stationary_annulus_norm {K G Q : ℝ} (hK : 0 < K) (hG : 1 ≤ G) (hQ : 1 ≤ Q) :
    ∃ C : ℝ, 0 < C ∧ ∀ {η : Mollifier} {l : ℝ≥0∞} {d v : ℝ} {μ : Measure Height},
      0 < d → 0 ≤ v → ENNReal.ofReal d ≤ l → l < ⊤ → IsStationaryLaw η d v l μ →
      ∀ {p B : ℝ}, 1 ≤ p → 0 ≤ B →
      ∀ (r A : ℕ → ℝ), 0 < r 0 → (∀ j, 0 < A j) → K * r 0 ≤ l.toReal →
      (∀ j, 2 * r j ≤ r (j + 1)) → (∀ j, r (j + 1) ≤ Q * r j) →
      (∀ j, A j ≤ G * (r j / r 0) ^ (2 / 3 : ℝ) * A 0) →
      (∀ j, K * r j ≤ l.toReal →
        lpNorm (fun h => (diskOsc (r j) 0 h).toReal) (ENNReal.ofReal p) μ ≤ B * A j) →
      lpNorm (fun h => (weightedOsc (r 0) 0 h).toReal) (ENNReal.ofReal p) μ ≤ C * B * A 0 := by
  classical
  obtain ⟨n, c, N, hcover⟩ := periodic_disk_cover (K * Q)
  let q := (2 : ℝ) ^ (-7 / 30 : ℝ)
  let C₀ := G * Q ^ (9 / 10 : ℝ)
  let C := C₀ * ((1 - q)⁻¹ + (N + 1 : ℝ) * n)
  have hq₀ : 0 ≤ q := by dsimp [q]; positivity
  have hq₁ : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hC₀ : 0 < C₀ := mul_pos (zero_lt_one.trans_le hG) (Real.rpow_pos_of_pos (zero_lt_one.trans_le hQ) _)
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro η l d v μ hd hv hdl hlt hμ p B hp hB r A hr hA hstart hstep hupper hsize hnorm
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  let : IsProbabilityMeasure μ := hμ.1
  let p' := ENNReal.ofReal p
  have hp' : 1 ≤ p' := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  have hrj j : 0 < r j := (mul_pos (by positivity) hr).trans_le (dyadic_radius_lower hstep j)
  obtain ⟨m, hm, hside⟩ := last_admissible_radius hK hr hstart hstep hupper
  let E (j : ℕ) (h : Height) := (diskOsc (r j) 0 h).toReal / A j
  let U₀ (i : Fin n) (h : Height) := (diskOsc (r m) (r m • c i) h).toReal / A m
  let U : Height → ℝ := (N + 1 : ℝ) • ∑ i, U₀ i
  have hE₀ j h : 0 ≤ E j h := div_nonneg ENNReal.toReal_nonneg (hA j).le
  have hU₀ i h : 0 ≤ U₀ i h := div_nonneg ENNReal.toReal_nonneg (hA m).le
  have hU h : 0 ≤ U h := by
    simp only [U, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => hU₀ i h)
  obtain ⟨D, hD, hseed⟩ := uniform_periodic_seed hl hlt
  have hper := hμ.2.1.mono fun _ h => h.1
  have hfinite j y : ∀ᵐ h ∂μ, diskOsc (r j) y h ≠ ⊤ :=
    hper.mono fun h hh => ((hseed h hh (r j) y (hrj j)).1.trans_lt ENNReal.ofReal_lt_top).ne
  have hmem j y : MemLp (fun h => (diskOsc (r j) y h).toReal) p' μ := by
    have hm := aemeasurable_diskOsc measurable_id hl hlt hper (r j) y
    have hb : ∀ᵐ h ∂μ, ‖(diskOsc (r j) y h).toReal‖ ≤ D := by
      filter_upwards [hper] with h hh
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg, ← ENNReal.toReal_ofReal hD]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top ((hseed h hh (r j) y (hrj j)).1)
    exact MemLp.of_bound hm.ennreal_toReal.aestronglyMeasurable D hb
  have hn j (hj : j ≤ m) y :
      lpNorm (fun h => (diskOsc (r j) y h).toReal) p' μ ≤ B * A j := by
    rw [← toReal_eLpNorm, ← ofReal_toReal_profile (hfinite j y),
      diskOsc_lp_translate hd hv hdl hlt hμ,
      ofReal_toReal_profile (hfinite j 0), toReal_eLpNorm]
    exact hnorm j (hm j hj)
  have heE j : E j = (A j)⁻¹ • (fun h => (diskOsc (r j) 0 h).toReal) := by
    funext h
    simp only [E, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
  have hEmem j : MemLp (E j) p' μ := by rw [heE]; exact (hmem j 0).const_smul _
  have hEn j (hj : j ≤ m) : lpNorm (E j) p' μ ≤ B := by
    rw [heE, lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg (inv_nonneg.mpr (hA j).le),
      ← div_eq_inv_mul, div_le_iff₀ (hA j)]
    exact hn j hj 0
  have heU i : U₀ i = (A m)⁻¹ • (fun h => (diskOsc (r m) (r m • c i) h).toReal) := by
    funext h
    simp only [U₀, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
  have hUm i : MemLp (U₀ i) p' μ := by rw [heU]; exact (hmem m (r m • c i)).const_smul _
  have hUn i : lpNorm (U₀ i) p' μ ≤ B := by
    rw [heU, lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg (inv_nonneg.mpr (hA m).le),
      ← div_eq_inv_mul, div_le_iff₀ (hA m)]
    exact hn m le_rfl (r m • c i)
  have hUmem : MemLp U p' μ := by
    have hh : MemLp (∑ i, U₀ i) p' μ := by
      simpa only [← Finset.sum_apply] using memLp_finsetSum Finset.univ (fun i _ => hUm i)
    exact hh.const_smul (N + 1 : ℝ)
  have hUnorm : lpNorm U p' μ ≤ (N + 1 : ℝ) * (n * B) := by
    dsimp only [U]
    rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (lpNorm_sum_le (fun i _ => hUm i) hp').trans ?_
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hUn i)
  let W : Height → ℝ := (∑ j ∈ Finset.range (m + 1), q ^ j • E j) + q ^ m • U
  obtain ⟨hWm, hWn⟩ := lp_annulus_sum hp' hq₀ hq₁ hB (fun j _ => hEmem j)
    hEn hUmem (show lpNorm U p' μ ≤ (↑N + 1) * ↑n * B by rwa [mul_assoc])
  have hpoint : ∀ᵐ h ∂μ,
      |(weightedOsc (r 0) 0 h).toReal| ≤ ((A 0 * C₀) • W) h := by
    filter_upwards [hper] with h hh
    let g : Plane → ℝ := smoothedHeight 1 h
    have hgp : IsPeriodic l g :=
      (smoothedHeightCalculus h (KPZ.Foundations.Tools.bounded_of_periodic hl hlt (h := h) hh) 1
        one_pos).2.2.1 l hh
    have hlocal j (_ : j ≤ m) (x : Plane) (hx : ‖x - 0‖ ≤ r j) :
        |g x - g 0| ≤ A j * E j h := by
      change _ ≤ A j * ((diskOsc (r j) 0 h).toReal / A j)
      rw [mul_div_cancel₀ _ (hA j).ne']
      exact diskOsc_point 0 ((hseed h hh (r j) 0 (hrj j)).1.trans_lt ENNReal.ofReal_lt_top).ne hx
    have hglobal x : |g x - g 0| ≤ A m * U h := by
      have hh' (i : Fin n) (z : Plane) (hz : ‖z - r m • c i‖ ≤ r m) :
          |g z - g (r m • c i)| ≤ A m * ∑ i, U₀ i h := by
        have hle := diskOsc_point (r m • c i)
          ((hseed h hh (r m) (r m • c i) (hrj m)).1.trans_lt ENNReal.ofReal_lt_top).ne hz
        have hsingle : U₀ i h ≤ ∑ b, U₀ b h :=
          Finset.single_le_sum (fun b _ => hU₀ b h) (Finset.mem_univ _)
        refine hle.trans ?_
        simpa only [U₀, mul_comm (A m), div_mul_cancel₀ _ (hA m).ne'] using
          mul_le_mul_of_nonneg_left hsingle (hA m).le
      have h := hcover hl hlt (hrj m) hside.le g hgp _ hh' x
      simp only [U, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      rwa [mul_left_comm] at h
    have ht (x : Plane) := weighted_annuli_pointwise m hr hA hG hQ hstep hupper hsize
      g 0 (fun j => E j h) (U h) (fun j => hE₀ j h) (hU h) hlocal hglobal x
    have hmajor : weightedOsc (r 0) 0 h ≤ ENNReal.ofReal (((A 0 * C₀) • W) h) := by
      refine iSup_le fun x => ENNReal.ofReal_le_ofReal ?_
      simpa only [W, q, C₀, g, id_eq, Pi.smul_apply, Finset.sum_apply, Pi.add_apply, smul_eq_mul] using ht x
    have hW₀ : 0 ≤ ((A 0 * C₀) • W) h := by
      simp only [Pi.smul_apply, smul_eq_mul, W, Pi.add_apply, Finset.sum_apply]
      exact mul_nonneg (mul_nonneg (hA 0).le hC₀.le) (add_nonneg
        (Finset.sum_nonneg fun j _ => mul_nonneg (pow_nonneg hq₀ _) (hE₀ j h))
        (mul_nonneg (pow_nonneg hq₀ _) (hU h)))
    rw [abs_of_nonneg ENNReal.toReal_nonneg, ← ENNReal.toReal_ofReal hW₀]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hmajor
  have hf := (aemeasurable_weightedOsc measurable_id hl hlt hper hr 0).ennreal_toReal
  have hdom := (real_lp_domination hf (hWm.const_smul (A 0 * C₀)) hpoint).2
  rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg (mul_nonneg (hA 0).le hC₀.le)] at hdom
  calc
    _ ≤ _ := hdom
    _ ≤ (A 0 * C₀) * (((1 - q)⁻¹ + (N + 1 : ℝ) * n) * B) :=
      mul_le_mul_of_nonneg_left hWn (mul_nonneg (hA 0).le hC₀.le)
    _ = _ := by dsimp only [C]; ring

end KPZ.StationaryProof
