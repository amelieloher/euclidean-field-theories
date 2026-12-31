module

public import SigmaModel.Proofs.Hist.Oscillation.Difference
public import SigmaModel.Proofs.Hist.Oscillation.Maximum
public import SigmaModel.Statements.Hist.Inverse
public import SigmaModel.Proofs.Hist.BirthRates.Rates
public import SigmaModel.Proofs.Hist.BirthRates.Closed.HistoryWordSum
public import SigmaModel.Proofs.Hist.RateRows.Proof

/-!
# HistoryInverseOscillation
P2:L2072–2087, L2163. The weighted row estimate controls the insertion differences of the
bounded inverse. A direct supremum argument applies the generator difference to that inverse.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist

namespace SigmaModel
namespace HistoryInverseOscillation

noncomputable section

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n} {E : Set d.Word} {r : State X Y n}
  {F G : d.Collection → ℂ} {γ : d.Collection} {g : d.Word} {w : d.Word → ℝ}
  {S : ℝ}

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
private theorem norm_retained_integral_le (hg : insertionAllowed d E r γ g)
    (hr : RateBounds (d := d) E r) [IsFiniteMeasure (reference d)]
    (hbound : ∀ η h, insertionAllowed d E r η h → ‖d.delta E r G η h‖ ≤ S * w h) :
    ‖∫ h, retainedBirth E r G γ g h ∂reference d‖ ≤
      (∫ h, d.rate E r (Collection.insert γ g) h ∂reference d) * (S * w g) := by
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_mul_const]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    ((hr.integrable_rate _).mul_const _) (ae_of_all _ fun h => ?_)
  simp only [retainedBirth, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr.nonneg _ _)]
  by_cases hh : insertionAllowed d E r (Collection.insert γ g) h
  · obtain ⟨hh', hc⟩ := (insertion_allowed_after_insert hg).mp hh
    exact mul_le_mul_of_nonneg_left
      (hbound _ _ ((insertion_allowed_after_insert hh').mpr ⟨hg, hc.symm⟩)) (hr.nonneg _ _)
  · simp [rate_eq_zero_of_forbidden hh]

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
private theorem norm_variation_integral_le (hr : RateBounds (d := d) E r)
    [IsFiniteMeasure (reference d)] (hw : Measurable w) {W : ℝ}
    (hwB : ∀ h, 0 ≤ w h ∧ w h ≤ W) (hS : 0 ≤ S)
    (hbound : ∀ η h, insertionAllowed d E r η h → ‖d.delta E r G η h‖ ≤ S * w h)
    (hrow : (∫ h, |rateChange E r γ g h| * w h ∂reference d) ≤ w g / 2) :
    ‖∫ h, birthVariation E r G γ g h ∂reference d‖ ≤ S * (w g / 2) := by
  have hdiff : Measurable (rateChange E r γ g) :=
    (hr.section_measurable (Collection.insert γ g)).sub (hr.section_measurable γ)
  have hm := (continuous_abs.measurable.comp hdiff).mul hw
  have hi : Integrable (fun h => |rateChange E r γ g h| * w h) (reference d) := by
    refine Integrable.of_bound hm.aestronglyMeasurable W (ae_of_all _ fun h => ?_)
    have habs : |rateChange E r γ g h| ≤ 1 := by
      simp only [rateChange, abs_le]
      constructor
      · linarith [hr.nonneg (Collection.insert γ g) h, hr.le_one γ h]
      · linarith [hr.le_one (Collection.insert γ g) h, hr.nonneg γ h]
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (hwB h).1)]
    exact (mul_le_of_le_one_left (hwB h).1 habs).trans (hwB h).2
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    (∫ h, ‖birthVariation E r G γ g h‖ ∂reference d) ≤
        ∫ h, S * (|rateChange E r γ g h| * w h) ∂reference d := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
        (hi.const_mul _) (ae_of_all _ fun h => ?_)
      simp only [birthVariation, norm_mul, Complex.norm_real, mul_left_comm S]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      by_cases hh : insertionAllowed d E r γ h
      · exact hbound γ h hh
      · simpa [delta_of_forbidden G hh] using mul_nonneg hS (hwB h).1
    _ ≤ S * (w g / 2) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hrow hS

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
private theorem inverse_row (hg : insertionAllowed d E r γ g) (hr : RateBounds (d := d) E r)
    [IsFiniteMeasure (reference d)] (hG : d.inverseEquation E r F G)
    (hw : Measurable w) {W K : ℝ} (hwB : ∀ h, 0 ≤ w h ∧ w h ≤ W) (hS : 0 ≤ S)
    (hbound : ∀ η h, insertionAllowed d E r η h → ‖d.delta E r G η h‖ ≤ S * w h)
    (hrow : (∫ h, |rateChange E r γ g h| * w h ∂reference d) ≤ w g / 2)
    (hF : ‖d.delta E r F γ g‖ ≤ K * w g) :
    (1 + exitRate E r γ g) * ‖d.delta E r G γ g‖ ≤
      (K + exitRate E r γ g * S + S / 2) * w g := by
  have hq : 0 ≤ exitRate E r γ g :=
    add_nonneg (Nat.cast_nonneg _) (integral_nonneg (hr.nonneg _))
  have hdeath : ‖∑ j ∈ members γ, d.delta E r G (Collection.erase γ j) g‖ ≤
      (members γ).card * (S * w g) :=
    (norm_sum_le _ _).trans (by
      simpa only [Finset.sum_const, nsmul_eq_mul] using
        (Finset.sum_le_sum (s := members γ) fun j _ =>
          hbound _ _ (insertion_allowed_after_erase hg j)))
  have hb := norm_retained_integral_le (G := G) hg hr hbound
  have hv := norm_variation_integral_le (G := G) (γ := γ) (g := g) hr hw hwB hS hbound hrow
  have he := congrArg norm (inverse_difference hg hr hG)
  rw [norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
    Real.norm_of_nonneg (by linarith : 0 ≤ 1 + exitRate E r γ g)] at he
  rw [he]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add_left (norm_add_le _ _) _).trans ?_
  refine (add_le_add_left (add_le_add_left (norm_add_le _ _) _) _).trans ?_
  calc
    _ ≤ K * w g + (members γ).card * (S * w g) +
        (∫ h, d.rate E r (Collection.insert γ g) h ∂reference d) * (S * w g) +
        S * (w g / 2) := by gcongr
    _ = _ := by unfold exitRate; ring

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- The bounded inverse contracts insertion differences for any bounded measurable weight
that is uniformly positive on allowed insertions and satisfies the weighted rate row bound. -/
theorem inverse_oscillation_of_rows (hr : RateBounds (d := d) E r)
    [IsFiniteMeasure (reference d)] (hG : d.inverseEquation E r F G)
    (hw : Measurable w) {L W K : ℝ} (hL : 0 < L) (hwB : ∀ h, 0 ≤ w h ∧ w h ≤ W)
    (hpos : ∀ γ g, insertionAllowed d E r γ g → L ≤ w g)
    (hrow : ∀ γ g, insertionAllowed d E r γ g →
      (∫ h, |rateChange E r γ g h| * w h ∂reference d) ≤ w g / 2)
    (hF : ∀ γ g, insertionAllowed d E r γ g → ‖d.delta E r F γ g‖ ≤ K * w g)
    (γ : d.Collection) (g : d.Word) (hg : insertionAllowed d E r γ g) :
    ‖d.delta E r G γ g‖ ≤ 2 * K * w g := by
  let I := {p : d.Collection × d.Word // insertionAllowed d E r p.1 p.2}
  let i : I := ⟨(γ, g), hg⟩
  let z : I → ℝ := fun p => ‖d.delta E r G p.1.1 p.1.2‖ / w p.1.2
  let q : I → ℝ := fun p => exitRate E r p.1.1 p.1.2
  let S := ⨆ p, z p
  have hpos' (p : I) : 0 < w p.1.2 := hL.trans_le (hpos _ _ p.2)
  obtain ⟨M, hM, hB⟩ := hG.2.1
  have hzz : BddAbove (Set.range z) := by
    refine ⟨2 * M / L, ?_⟩
    rintro _ ⟨p, rfl⟩
    exact (div_le_div_of_nonneg_right (norm_delta_le hM hB _ _) (hpos' p).le).trans
      (div_le_div_of_nonneg_left (by positivity) hL (hpos _ _ p.2))
  have hS : 0 ≤ S := (div_nonneg (norm_nonneg _) (hpos' i).le).trans (le_ciSup hzz i)
  have hz (p : I) : ‖d.delta E r G p.1.1 p.1.2‖ ≤ S * w p.1.2 :=
    (div_le_iff₀ (hpos' p)).mp (le_ciSup hzz p)
  let Q : ℝ := Fintype.card J + (reference d).real Set.univ
  have hq (p : I) : q p ≤ Q := by
    refine add_le_add (by exact_mod_cast Finset.card_le_univ _) ?_
    calc
      _ ≤ ∫ _ : d.Word, (1 : ℝ) ∂reference d :=
        integral_mono (hr.integrable_rate _) (integrable_const _) (hr.le_one _)
      _ = _ := by simp [integral_const]
  have hcontract (p : I) : (1 + q p) * z p ≤ K + q p * S + (1 / 2) * S := by
    have hi := inverse_row p.2 hr hG hw hwB hS (fun η h hh => hz ⟨(η, h), hh⟩)
      (hrow _ _ p.2) (hF _ _ p.2)
    apply (le_of_mul_le_mul_right ?_ (hpos' p))
    simpa only [z, q, mul_assoc, div_mul_cancel₀ _ (hpos' p).ne', one_div, inv_mul_eq_div] using hi
  have hf := le_of_supremum_row hzz hq (show 0 ≤ Q by positivity)
    (by norm_num : (1 / 2 : ℝ) < 1) hcontract i
  have hf' : z i ≤ 2 * K := hf.trans_eq (by ring)
  exact (div_le_iff₀ (hpos' i)).mp hf'


omit [DecidableEq X] [DecidableEq Y] in
private theorem insertion_sites_nonempty {C c₀ cPath : ℝ} {P : ℕ}
    (hp : RuleProperties d C P c₀ cPath) (hg : insertionAllowed d E r γ g) : g.sites.Nonempty := by
  obtain ⟨j, hj⟩ := hg.2.1.2.1.1
  have hj' : j ∈ g.1.1 := by
    rw [hg.2.1.2.2.1, Hist.neighbourhood, Finset.mem_biUnion]
    exact ⟨j, hj, by simp [neighbours]⟩
  obtain ⟨y, hy⟩ := (hp.moving j).1
  exact ⟨y, Finset.mem_biUnion.mpr ⟨j, hj', (hp.locality j).1 hy⟩⟩

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J] in
private theorem cover_bounds (A : Finset (Site R R)) {u : ℝ} (hu : 0 ≤ u) :
    (∀ g : d.Word, 0 ≤ coverWeight d A u g ∧
      coverWeight d A u g ≤ Fintype.card (Site R R)) ∧
    ∃ L : ℝ, 0 < L ∧ ∀ g : d.Word, g.sites.Nonempty → L ≤ coverWeight d A u g := by
  classical
  constructor
  · intro g
    refine ⟨Finset.sum_nonneg (fun _ _ => (Real.exp_pos _).le), ?_⟩
    calc
      coverWeight d A u g ≤ ∑ _ ∈ g.sites, (1 : ℝ) :=
        Finset.sum_le_sum fun y _ => Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu) (Nat.cast_nonneg _))
      _ ≤ _ := by simpa using (Nat.cast_le.mpr (Finset.card_le_univ g.sites) :
        (g.sites.card : ℝ) ≤ Fintype.card (Site R R))
  · let D := (Finset.univ : Finset (Site R R)).sup (fun y => setDistance {y} A)
    refine ⟨Real.exp (-u * D), Real.exp_pos _, ?_⟩
    rintro g ⟨y, hy⟩
    have hd : setDistance {y} A ≤ D :=
      Finset.le_sup (f := fun x : Site R R => setDistance {x} A) (Finset.mem_univ y)
    calc
      Real.exp (-u * D) ≤ Real.exp (-u * setDistance {y} A) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by exact_mod_cast hd) (neg_nonpos.mpr hu))
      _ ≤ coverWeight d A u g :=
        Finset.single_le_sum (f := fun y => Real.exp (-u * setDistance {y} A))
          (fun _ _ => (Real.exp_pos _).le) hy

end
end HistoryInverseOscillation

private theorem HistoryInverseOscillation.of_rows (hRows : HistoryRateRows.Stmt) :
    HistoryInverseOscillation.Stmt := by
  intro n hn α hα C P c₀ cPath sStar hC hc₀ hcPath
  obtain ⟨bRows, hbRows, rows⟩ := hRows n hn α hα C P c₀ cPath sStar hC hc₀ hcPath
  obtain ⟨_, c, bBirth, _, hc, hbBirth, births⟩ :=
    HistoryBirthRates.proof n hn α hα C P c₀ cPath sStar hC hc₀ hcPath
  refine ⟨max bRows bBirth, hbRows.trans (le_max_left _ _), ?_⟩
  intro R hR _ X Y J _ _ _ _ _ _ d hb hp hs hi E hE r hr F G _ _ hG u K A hu huα _ hA hF
  have hrow := rows R hR X Y J d ((le_max_left _ _).trans hb) hp hs hi E hE r hr
  obtain ⟨hB, hMeas, _⟩ :=
    births R hR X Y J d ((le_max_right _ _).trans hb) hp hs hi E hE r hr
  have hb' := hbBirth.trans ((le_max_right _ _).trans hb)
  have hRate : HistoryInverseOscillation.RateBounds (d := d) E r :=
    ⟨fun γ g => (hB γ g).1, fun γ g => (hB γ g).2.trans
      (Real.exp_le_one_iff.mpr (by
        have hcb : 0 ≤ 2 * c * d.b * (g.1.count : ℝ) := by positivity
        linarith)), hMeas⟩
  have := HistoryInverseOscillation.finite_reference (d := d)
    (fun j => let _ := (hp.normalized j).1; inferInstance)
  obtain ⟨hw, L, hL, hlow⟩ := HistoryInverseOscillation.cover_bounds (d := d) A hu
  refine HistoryInverseOscillation.inverse_oscillation_of_rows hRate hG
    (HistoryInverseOscillation.measurable_cover_weight A u) hL hw
    (fun _ g hg => hlow g (HistoryInverseOscillation.insertion_sites_nonempty hp hg))
    (fun γ g hg => hrow γ g hg u hu huα _ (Or.inl ⟨A, hA, rfl⟩)) hF

theorem HistoryInverseOscillation.proof : HistoryInverseOscillation.Stmt :=
  HistoryInverseOscillation.of_rows
    (HistoryRateRows.proof_of HistoryBirthRates.proof HistoryWordSum.proof)

end SigmaModel


