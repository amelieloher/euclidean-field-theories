module

public import SigmaModel.Statements.Drift.MapRegularity

/-!
# Scalar neighborhoods along a line for `DriftMapRegularity`

L2310–2315 and L2348. Affine segments in the scalar class admit a small
extension past their endpoints.

Strip summability lemmas adapted within sigma-model from
`SigmaModel/Proofs/Drift/MapFolding/PeriodInput.lean`.

-/

public section

open scoped ENNReal

namespace SigmaModel.DriftMapRegularity

private theorem norm_cos_le_im_exp (z : ℂ) : ‖Complex.cos z‖ ≤ Real.exp |z.im| := by
  have h := norm_add_le (Complex.exp (z * Complex.I)) (Complex.exp (-z * Complex.I))
  rw [← Complex.two_cos, norm_mul] at h
  norm_num [Complex.norm_ofNat, Complex.norm_exp, Complex.mul_re, Complex.I_re,
    Complex.I_im] at h
  have hp := Real.exp_le_exp.mpr (le_abs_self z.im)
  have hn := Real.exp_le_exp.mpr (neg_le.mp (neg_abs_le z.im))
  linarith

private theorem summable_strip_terms {h : ℝ} {p : Fin 2 → ℂ} (hp : ∀ i, |(p i).im| < h)
    {κ : Lattice → ℝ} (hκ : Summable fun x => |κ x| * Real.exp (h * ∑ i, |(x i : ℝ)|)) :
    Summable (fun x => (κ x : ℂ) * Complex.cos (∑ i, p i * (x i : ℂ))) := by
  refine hκ.of_norm_bounded fun x => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (norm_cos_le_im_exp _).trans
  apply Real.exp_le_exp.mpr
  rw [Complex.im_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  simp only [Complex.mul_im, Complex.intCast_im, mul_zero, Complex.intCast_re,
    zero_add, abs_mul]
  exact mul_le_mul_of_nonneg_right (hp i).le (abs_nonneg _)

private theorem strip_symbol_add {h : ℝ} {p : Fin 2 → ℂ} (hp : ∀ i, |(p i).im| < h)
    {κ k : Lattice → ℝ} (hκ : Summable fun x => |κ x| * Real.exp (h * ∑ i, |(x i : ℝ)|))
    (hk : Summable fun x => |k x| * Real.exp (h * ∑ i, |(x i : ℝ)|)) :
    driftStripSymbol (fun x => κ x + k x) p = driftStripSymbol κ p + driftStripSymbol k p := by
  unfold driftStripSymbol
  simp only [Complex.ofReal_add, add_mul]
  exact (summable_strip_terms hp hκ).tsum_add (summable_strip_terms hp hk)

private theorem strip_symbol_mul (b : ℝ) (κ : Lattice → ℝ) (p : Fin 2 → ℂ) :
    driftStripSymbol (fun x => b * κ x) p = (b : ℂ) * driftStripSymbol κ p := by
  unfold driftStripSymbol
  simp only [Complex.ofReal_mul, mul_assoc, tsum_mul_left]

@[expose] def StripWeightedSummable (h : ℝ) (κ : Lattice → ℝ) : Prop :=
  Summable (fun x => |κ x| * Real.exp (h * ∑ i, |(x i : ℝ)|))

private theorem weighted_add {h : ℝ} {κ k : Lattice → ℝ}
    (hκ : StripWeightedSummable h κ) (hk : StripWeightedSummable h k) :
    StripWeightedSummable h (fun x => κ x + k x) := by
  unfold StripWeightedSummable at *
  refine (hκ.add hk).of_nonneg_of_le (fun x => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
    (fun x => ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (Real.exp_pos _).le

private theorem weighted_mul {h : ℝ} {κ : Lattice → ℝ} (hκ : StripWeightedSummable h κ) (t : ℝ) :
    StripWeightedSummable h (fun x => t * κ x) := by
  unfold StripWeightedSummable at *
  simpa only [abs_mul, mul_assoc] using hκ.mul_left |t|

private theorem unweighted {h : ℝ} {κ : Lattice → ℝ} (hh : 0 ≤ h) (hκ : StripWeightedSummable h κ) :
    Summable κ := by
  unfold StripWeightedSummable at hκ
  apply Summable.of_norm
  refine hκ.of_nonneg_of_le (fun x => norm_nonneg _) fun x => ?_
  rw [Real.norm_eq_abs]
  exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp
    (mul_nonneg hh (Finset.sum_nonneg fun _ _ => abs_nonneg _)))

@[expose] def scalarMix (κ κ' : Lattice → ℝ) (u : ℝ) (x : Lattice) : ℝ :=
  (1 - u) * κ x + u * κ' x

private theorem weighted_mix {h : ℝ} {κ κ' : Lattice → ℝ}
    (hκ : StripWeightedSummable h κ) (hκ' : StripWeightedSummable h κ') (u : ℝ) :
    StripWeightedSummable h (scalarMix κ κ' u) :=
  weighted_add (weighted_mul hκ _) (weighted_mul hκ' _)

private theorem strip_term_bound {h : ℝ} (p : Fin 2 → ℂ) (hp : ∀ i, |(p i).im| < h)
    (κ : Lattice → ℝ) (x : Lattice) :
    ‖(κ x : ℂ) * Complex.cos (∑ i, p i * (x i : ℂ))‖ ≤
      |κ x| * Real.exp (h * ∑ i, |(x i : ℝ)|) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (norm_cos_le_im_exp _).trans
  apply Real.exp_le_exp.mpr
  rw [Complex.im_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  simp only [Complex.mul_im, Complex.intCast_im, mul_zero, Complex.intCast_re, zero_add, abs_mul]
  exact mul_le_mul_of_nonneg_right (hp i).le (abs_nonneg _)

theorem strip_norm_finite {h : ℝ} {κ : Lattice → ℝ} (hκ : StripWeightedSummable h κ) :
    driftStripNorm κ h < ∞ := by
  let B := ∑' x, |κ x| * Real.exp (h * ∑ i, |(x i : ℝ)|)
  refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := B))
  refine iSup_le fun p => iSup_le fun hp => ENNReal.ofReal_le_ofReal ?_
  have hs := hκ.of_nonneg_of_le (fun _ => norm_nonneg _) (strip_term_bound p hp κ)
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (strip_term_bound p hp κ) hκ)

private theorem form_symbol_mix {h : ℝ} (hh : 0 ≤ h) {κ κ' : Lattice → ℝ}
    (hκ : StripWeightedSummable h κ) (hκ' : StripWeightedSummable h κ')
    (u : ℝ) (p : Fin 2 → ℝ) :
    formSymbol (scalarMix κ κ' u) p = (1 - u) * formSymbol κ p + u * formSymbol κ' p := by
  have hs {k : Lattice → ℝ} (hk : StripWeightedSummable h k) :
      Summable (fun x => k x * Real.cos (∑ i, p i * x i)) := by
    refine hk.of_norm_bounded fun x => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left ((Real.abs_cos_le_one _).trans (Real.one_le_exp
      (mul_nonneg hh (Finset.sum_nonneg fun _ _ => abs_nonneg _)))) (abs_nonneg _)
  unfold scalarMix formSymbol
  simp_rw [add_mul, mul_assoc]
  rw [((hs hκ).mul_left _).tsum_add ((hs hκ').mul_left _), tsum_mul_left, tsum_mul_left]

theorem form_mix {F : FormClass} {h : ℝ} (hh : 0 ≤ h) {κ κ' : Lattice → ℝ}
    (hκ : StripWeightedSummable h κ) (hκ' : StripWeightedSummable h κ')
    (hF : IsForm F κ) (hF' : IsForm F κ') (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    IsForm F (scalarMix κ κ' u) := by
  have ha : 0 ≤ 1 - u := sub_nonneg.mpr hu'
  constructor
  · intro S
    calc
      _ ≤ ∑ x ∈ S, ((1 - u) * (Real.exp (F.rate * euclNorm x) * |κ x|) +
          u * (Real.exp (F.rate * euclNorm x) * |κ' x|)) := by
        apply Finset.sum_le_sum
        intro x _
        unfold scalarMix
        have hle := abs_add_le ((1 - u) * κ x) (u * κ' x)
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hu] at hle
        refine (mul_le_mul_of_nonneg_left hle (Real.exp_nonneg _)).trans_eq ?_
        ring
      _ ≤ F.upper := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        linarith [mul_le_mul_of_nonneg_left (hF.decay S) ha,
          mul_le_mul_of_nonneg_left (hF'.decay S) hu]
  · intro x
    simp only [scalarMix, hF.turn x, hF'.turn x]
  · intro p hp
    rw [form_symbol_mix hh hκ hκ' u p]
    obtain ⟨hla, hua⟩ := hF.elliptic p hp
    obtain ⟨hlb, hub⟩ := hF'.elliptic p hp
    constructor
    · linarith [mul_le_mul_of_nonneg_left hla ha, mul_le_mul_of_nonneg_left hlb hu]
    · linarith [mul_le_mul_of_nonneg_left hua ha, mul_le_mul_of_nonneg_left hub hu]
  · intro p hp
    rw [form_symbol_mix hh hκ hκ' u p,
      show (1 - u) * formSymbol κ p + u * formSymbol κ' p - latticeSymbol p =
        (1 - u) * (formSymbol κ p - latticeSymbol p) +
          u * (formSymbol κ' p - latticeSymbol p) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hu]
    linarith [mul_le_mul_of_nonneg_left (hF.expand p hp) ha,
      mul_le_mul_of_nonneg_left (hF'.expand p hp) hu]

private theorem weighted_sub_line {h : ℝ} {κ κ' : Lattice → ℝ}
    (hκ : StripWeightedSummable h κ) (hκ' : StripWeightedSummable h κ') :
    StripWeightedSummable h (κ - κ') := by
  have he : κ - κ' = fun x => κ x + (-1) * κ' x := by
    funext x
    change κ x - κ' x = κ x + (-1) * κ' x
    ring
  rw [he]
  exact weighted_add hκ (weighted_mul hκ' _)

private theorem strip_symbol_mix {h : ℝ} {κ κ' : Lattice → ℝ}
    (hκ : StripWeightedSummable h κ) (hκ' : StripWeightedSummable h κ') (u : ℝ)
    {p : Fin 2 → ℂ} (hp : ∀ i, |(p i).im| < h) :
    driftStripSymbol (scalarMix κ κ' u) p =
      ((1 - u : ℝ) : ℂ) * driftStripSymbol κ p + (u : ℂ) * driftStripSymbol κ' p := by
  unfold scalarMix
  rw [strip_symbol_add hp (weighted_mul hκ _) (weighted_mul hκ' _), strip_symbol_mul,
    strip_symbol_mul]

private theorem mix_strip_le {h B : ℝ} {κ κ' : Lattice → ℝ}
    (hκ : StripWeightedSummable h κ) (hκ' : StripWeightedSummable h κ') (hB : 0 ≤ B)
    (hb : driftStripNorm κ h ≤ ENNReal.ofReal B)
    (hb' : driftStripNorm κ' h ≤ ENNReal.ofReal B)
    {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) {p : Fin 2 → ℂ} (hp : ∀ i, |(p i).im| < h) :
    ‖driftStripSymbol (scalarMix κ κ' v) p‖ ≤ B := by
  have h₁ : ‖driftStripSymbol κ p‖ ≤ B :=
    (ENNReal.ofReal_le_ofReal_iff hB).mp ((le_iSup₂_of_le p hp le_rfl).trans hb)
  have h₂ : ‖driftStripSymbol κ' p‖ ≤ B :=
    (ENNReal.ofReal_le_ofReal_iff hB).mp ((le_iSup₂_of_le p hp le_rfl).trans hb')
  rw [strip_symbol_mix hκ hκ' v hp]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg hv, abs_of_nonneg (sub_nonneg.mpr hv')]
  linarith [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hv'),
    mul_le_mul_of_nonneg_left h₂ hv]

theorem scalar_mix_neighbourhood {F : FormClass} {h ε : ℝ} (hh : 0 < h) (hε : 0 < ε)
    {κ κ' : Lattice → ℝ} (hκ : IsDriftScalar F h (ε / 2) κ)
    (hκ' : IsDriftScalar F h (ε / 2) κ') :
    ∃ r : ℝ, 0 < r ∧ ∀ u ∈ Set.Ioo (-r) (1 + r), IsDriftScalar F h ε (scalarMix κ κ' u) := by
  obtain ⟨hκ, hz, hsym, μ, hμ, hμs, hclose⟩ := hκ
  obtain ⟨hκ', hz', hsym', μ', hμ', hμs', hclose'⟩ := hκ'
  have hd := weighted_sub_line hκ' hκ
  let B := ∑' x, |(κ' - κ) x| * Real.exp (h * ∑ i, |(x i : ℝ)|)
  have hB : 0 ≤ B := tsum_nonneg fun _ => by positivity
  let r := ε / (2 * (B + 1))
  have hr : 0 < r := by dsimp [r]; positivity
  refine ⟨r, hr, fun u hu => ?_⟩
  let v := max 0 (min 1 u)
  have hv : 0 ≤ v := le_max_left _ _
  have hv' : v ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have hdist : |u - v| ≤ r := by
    rcases lt_or_ge u 0 with h | h
    · have he : v = 0 := by dsimp [v]; rw [min_eq_right (h.le.trans zero_le_one),
        max_eq_left h.le]
      rw [he, sub_zero, abs_of_neg h]
      exact (neg_le.mpr hu.1.le)
    · rcases le_or_gt u 1 with h' | h'
      · have he : v = u := by dsimp [v]; rw [min_eq_right h', max_eq_right h]
        rw [he, sub_self, abs_zero]
        exact hr.le
      · have he : v = 1 := by dsimp [v]; rw [min_eq_left h'.le, max_eq_right zero_le_one]
        rw [he, abs_of_nonneg (sub_nonneg.mpr h'.le)]
        linarith [hu.2]
  refine ⟨weighted_mix hκ hκ' u, ?_, ?_, scalarMix μ μ' v,
    form_mix hh.le hμs hμs' hμ hμ' v hv hv', weighted_mix hμs hμs' v, ?_⟩
  · unfold scalarMix
    rw [((unweighted hh.le hκ).mul_left _).tsum_add ((unweighted hh.le hκ').mul_left _),
      tsum_mul_left, tsum_mul_left, hz, hz']
    ring
  · intro x
    simp only [scalarMix, (hsym x).1, (hsym x).2, (hsym' x).1, (hsym' x).2, and_self]
  have hidentity : scalarMix κ κ' u - scalarMix μ μ' v =
      fun x => scalarMix (κ - μ) (κ' - μ') v x + (u - v) * (κ' - κ) x := by
    funext x
    change scalarMix κ κ' u x - scalarMix μ μ' v x = _
    simp only [scalarMix, Pi.sub_apply]
    ring
  rw [hidentity]
  refine iSup_le fun p => iSup_le fun hp => ENNReal.ofReal_le_ofReal ?_
  have hδ : ‖driftStripSymbol (κ' - κ) p‖ ≤ B := by
    have hs := hd.of_nonneg_of_le (fun _ => norm_nonneg _) (strip_term_bound p hp (κ' - κ))
    exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (strip_term_bound p hp _) hd)
  have h₀ := weighted_sub_line hκ hμs
  have h₁ := weighted_sub_line hκ' hμs'
  rw [strip_symbol_add hp (weighted_mix h₀ h₁ v) (weighted_mul hd _), strip_symbol_mul]
  calc
    _ ≤ ‖driftStripSymbol (scalarMix (κ - μ) (κ' - μ') v) p‖ +
        ‖((u - v : ℝ) : ℂ) * driftStripSymbol (κ' - κ) p‖ := norm_add_le _ _
    _ ≤ ε / 2 + r * B := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact add_le_add (mix_strip_le h₀ h₁ (half_pos hε).le hclose hclose' hv hv' hp)
        (mul_le_mul hdist hδ (norm_nonneg _) hr.le)
    _ ≤ ε := by
      have he : r * (2 * (B + 1)) = ε := div_mul_cancel₀ _ (by positivity)
      nlinarith only [he, hr.le]

end SigmaModel.DriftMapRegularity
