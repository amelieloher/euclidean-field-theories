module

public import SigmaModel.Proofs.FieldLimit.IncrementValues.Telescope

/-! FieldIncrementValues at one time, L8139–L8142, with the terminal cell enlarged
by a bounded factor so that its signed mass vanishes identically. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.FieldIncrementValuesAux

private theorem value_rescale {n R : ℕ} [NeZero R] (hn : 3 ≤ n)
    {β r B B' d : ℝ} (hβ : 0 < β) (hB' : 0 < B') (hB : B' ≤ B)
    (hd : 0 < d) (u : E2) (z : ℤ) (hz : ∀ i, (r * d) * u i = z)
    {f : E2 → ℝ} (hf : Integrable f) (p : ℝ≥0∞) :
    let g := fun y : E2 => d ^ 2 * f (d • (y - u))
    eLpNorm (fieldSpinValue (R := R) (n := n) β r B f) p (torusLaw β R R n) ≤
      eLpNorm (fieldSpinValue (R := R) (n := n) β (r * d) B' g) p
        (torusLaw β R R n) := by
  let g := fun y : E2 => d ^ 2 * f (d • (y - u))
  let a : Site R R := ((z : ZMod R), (z : ZMod R))
  let c := Real.sqrt (β / mobilityScale n β B)
  let c' := Real.sqrt (β / mobilityScale n β B')
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hθ : mobilityScale n β B' ≤ mobilityScale n β B := by
    unfold mobilityScale
    exact Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hB hβ.le)
      (inv_nonneg.mpr (by linarith))
  have hθ' : 0 < mobilityScale n β B' := Real.rpow_pos_of_pos (by positivity) _
  have hc' : 0 < c' := Real.sqrt_pos.mpr (div_pos hβ hθ')
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hcc : c ≤ c' := Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hβ.le hθ' hθ)
  have hcoef : ‖c / c'‖ₑ ≤ 1 := by
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hc hc'.le)]
    exact ENNReal.ofReal_le_one.mpr ((div_le_iff₀ hc').mpr (by simpa using hcc))
  let Q := fun (q : Config (Site R R) n) x => q (x - a)
  have hQ := translate_law hn β a
  have hEq (q : Config (Site R R) n) :
      fieldSpinValue β r B f q = (c / c') • fieldSpinValue β (r * d) B' g (Q q) := by
    rw [affine_spinValue β r B' d hd u z hz f q]
    change _ = (c / c') • (c' • ∫ x, f x • (q (rescaledSite R r x) : Amb n))
    unfold fieldSpinValue rescaledField
    change (∫ x, f x • (c • (q (rescaledSite R r x) : Amb n))) = _
    simp_rw [smul_comm (f _) c]
    rw [integral_smul, smul_smul, div_mul_cancel₀ _ hc'.ne']
  have hgi : Integrable g := by
    apply (Integrable.comp_add_right (hf.comp_smul hd.ne') (-u)).const_mul
  change eLpNorm (fieldSpinValue β r B f) p _ ≤ eLpNorm (fieldSpinValue β (r * d) B' g) p _
  rw [show fieldSpinValue β r B f = (c / c') •
    (fieldSpinValue β (r * d) B' g ∘ Q) from funext hEq, eLpNorm_const_smul]
  rw [← eLpNorm_map_measure (continuous_value hgi β (r * d) B').aestronglyMeasurable
    hQ.measurable.aemeasurable, hQ.map_eq]
  exact (mul_le_mul' hcoef le_rfl).trans_eq (one_mul _)

private theorem half_center :
    ∃ u : E2, ‖u‖ ≤ 1 ∧ ∀ i, u i = 1 / 2 := by
  refine ⟨WithLp.toLp 2 (fun _ => (1 / 2 : ℝ)), ?_, fun _ => rfl⟩
  rw [EuclideanSpace.norm_eq]
  norm_num [Fin.sum_univ_two]
  exact inv_le_one_of_one_le₀ (by simp)

/-- At any large observation length a zero-integral BV test obeys the logarithmic bound. -/
theorem static_bound (hsplit : FieldSplit.Stmt)
    (n : ℕ) (hn : 3 ≤ n) (a : ℝ) (ha : 0 < a) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ A D : ℝ, 1 ≤ A → 0 < D → ∀ p : ℝ, 2 ≤ p →
      ∃ C M : ℝ, 0 < C ∧ 1 ≤ M ∧
      ∀ (β : ℝ) (R : ℕ) [NeZero R] (r B : ℝ), IsFieldRange n a β₀ M β R r B →
      ∀ (f : E2 → ℝ) (V x : ℝ), IsFieldBV f A V → 1 ≤ x →
      eLpNorm f 1 volume ≤ 2 → V ≤ D * x → (∫ y, f y) = 0 →
      eLpNorm (fieldSpinValue (R := R) (n := n) β r B f)
        (ENNReal.ofReal p) (torusLaw β R R n) ≤
        ENNReal.ofReal (C * (1 + Real.log x) ^ (3 / 2 : ℝ)) := by
  obtain ⟨L₀, hL₀, hsplit⟩ := hsplit n hn
  let L := 2 ^ (L₀ + 1)
  have hL : L₀ ≤ L := (Nat.le_succ _).trans (Nat.lt_two_pow_self).le
  have hL2 : 2 ≤ L := by omega
  obtain ⟨β₀, hβ₀, hsplit⟩ := hsplit L hL ⟨L₀ + 1, rfl⟩ a ha
  refine ⟨β₀, hβ₀, ?_⟩
  intro A D hA hD p hp
  obtain ⟨C₀, M₀, hC₀, hM₀, hsplit⟩ := hsplit 2 (by norm_num) p hp
  let U := 4 * (A + 1)
  let W := (L : ℝ) * U
  have hU : 1 < U := by dsimp [U]; linarith
  have hL' : 2 ≤ (L : ℝ) := by exact_mod_cast hL2
  have hW : 1 ≤ W := by dsimp [W]; nlinarith
  obtain ⟨M, hM, henlarge⟩ := remaining_enlarge hn hW hM₀
  obtain ⟨K, hK, hcell⟩ := zero_cell_bound hn hL2 hC₀ (D := W * D)
  refine ⟨K, max M M₀, hK, hM₀.trans (le_max_right _ _), ?_⟩
  intro β R _ r B hr f V x hf hx hmass hV hfm
  obtain ⟨hβ, hR, hRa, hrM, hBM, hrem⟩ := hr
  have hr1 : 1 ≤ r := hrem.1
  have hr0 : 0 < r := by linarith
  have hβp := hβ₀.trans_le hβ
  have hUr : 1 < U * r := by nlinarith
  obtain ⟨k, hk, hpow, hpow'⟩ := exists_grid_power hL2 hUr
  let r' := (L : ℝ) ^ k
  let d := r' / r
  have hdr : r * d = r' := by dsimp [d]; field_simp
  have hdU : U ≤ d := (le_div_iff₀ hr0).mpr hpow
  have hdW : d ≤ W := by
    apply (div_le_iff₀ hr0).mpr
    dsimp [W]
    simpa only [mul_assoc] using hpow'
  have hd : 1 ≤ d := hU.le.trans hdU
  have hdp : 0 < d := by linarith
  have hrle : r ≤ r' := by rw [← hdr]; nlinarith
  have hrW : r' ≤ W * r := (div_le_iff₀ hr0).mp hdW
  obtain ⟨B', hB', hB'B, hrem'⟩ := henlarge β r B r'
    ((le_max_left _ _).trans hBM) hrem hrle hrW
  obtain ⟨S, hS0, hSk, hS⟩ := remaining_grid hn hL2 hrem'
  have hB'1 := hM₀.trans hB'
  have hrange : IsFieldRange n a β₀ M₀ β R r' B' :=
    ⟨hβ, hR, hRa, ((le_max_right _ _).trans hrM).trans hrle, hB', hrem'⟩
  obtain ⟨u, hu, hcoord⟩ := half_center
  let g := fun y : E2 => d ^ 2 * f (d • (y - u))
  have hdA : A < d / 2 := by dsimp [U] at hdU; linarith
  obtain ⟨hg, hgm, hgi⟩ := affine_profile hf hd (by linarith : A ≤ d) hu
  have hgV : d * V ≤ W * D * x := by
    calc
      _ ≤ W * (D * x) := mul_le_mul hdW hV hf.2.2.2.1 (by positivity)
      _ = _ := by ring
  have hsupp := centered_profile_support hf.2.2.2.2.1 hdp hdA u hcoord
  have hLpos : 0 < (L : ℝ) := by linarith
  have hm : r' / (L : ℝ) ^ k = 1 := div_self (pow_ne_zero _ hLpos.ne')
  have hsplit' := hsplit β R r' B' hrange k (fieldLevel_le_grid hL2 hB'1) le_rfl S hS
  rw [hm] at hsplit'
  simp only [show max (2 : ℝ) (2 * 1) = 2 by norm_num] at hsplit'
  have hc := hcell β R B' k S hβp hB'1 hS0 hSk hS g (d * V) x hg hx
    (hgm.trans_le hmass) hgV (hgi.trans hfm) hsupp p hp (hsplit' g (d * V) hg)
  have heven : Even (L ^ k) := by
    have hLe : Even L := by
      dsimp [L]
      rw [pow_succ]
      exact even_two.mul_left _
    exact hLe.pow_of_ne_zero (by omega)
  obtain ⟨z, hz⟩ := heven
  have hcoord' (i : Fin 2) : r * d * u i = (z : ℤ) := by
    rw [hdr, hcoord, show r' = (L ^ k : ℕ) by simp [r'], hz]
    push_cast
    ring
  have hv := value_rescale (R := R) hn hβp (zero_lt_one.trans_le hB'1) hB'B hdp u
    (z : ℤ) hcoord' hf.2.1 (ENNReal.ofReal p)
  rw [hdr] at hv
  exact hv.trans hc

end SigmaModel.FieldIncrementValuesAux
