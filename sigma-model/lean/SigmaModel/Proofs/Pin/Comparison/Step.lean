module

public import SigmaModel.Proofs.Pin.Comparison.Moments

/-! The first difference and square estimates of L4653–L4659, for deterministic rows. -/

public section

namespace SigmaModel.PinComparisonAux

open MeasureTheory
open scoped ENNReal

variable {Ω Y I K E F G : Type*} [MeasurableSpace Ω] [Fintype Y] [Fintype I] [Fintype K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedAddCommGroup G]
  {μ : Measure Ω} {p : ℝ}

noncomputable section

/-- The three transport majorants at one site, with the clipped chord weight
already bounded by the logarithmic error scale. -/
structure SiteRows (h : Y → Ω → E) (d : I → Ω → F) (m : K → Ω → G)
    (a v : Ω → E) (Q P : Y → ℝ) (B ε : ℝ) : Prop where
  row : ∑ y, |Q y| ≤ B
  tail : ∑ y, |Q y - P y| ≤ ε ^ 2
  transport : ∃ w : Y → ℝ, (∀ y, 0 ≤ w y) ∧ (∑ y, w y) ≤ B ∧
    ∀ q, ‖v q - ∑ y, Q y • h y q‖ ≤ ε * ∑ y, w y * ‖h y q‖
  correction : ∃ (w : Y → ℝ) (u : K → ℝ), (∀ y, 0 ≤ w y) ∧ (∀ z, 0 ≤ u z) ∧
    (∑ y, w y) ≤ B ∧ (∑ z, u z) ≤ B ∧
    ∀ q, ‖a q - v q‖ ≤ ε ^ 2 * (∑ y, w y * ‖h y q‖) + ∑ z, u z * ‖m z q‖
  square : ∃ (w : Y → ℝ) (u : I → ℝ), (∀ y, 0 ≤ w y) ∧ (∀ z, 0 ≤ u z) ∧
    (∑ y, w y) ≤ B ∧ (∑ z, u z) ≤ B ∧
    ∀ q, |‖v q‖ ^ 2 - ∑ y, Q y * ‖h y q‖ ^ 2| ≤
      (∑ z, u z * ‖d z q‖ ^ 2) + ε ^ 2 * ∑ y, w y * ‖h y q‖ ^ 2

/-- Moment data at a single step of the comparison. -/
structure SiteMoments (μ : Measure Ω) (p : ℝ)
    (h : Y → Ω → E) (d : I → Ω → F) (m : K → Ω → G)
    (a v : Ω → E) (B ε : ℝ) (H D : ℝ≥0∞) : Prop where
  input : AEStronglyMeasurable a μ
  transport : AEStronglyMeasurable v μ
  out : ∀ y, AEStronglyMeasurable (h y) μ
  grad : ∀ z, AEStronglyMeasurable (d z) μ
  mixed : ∀ z, AEStronglyMeasurable (m z) μ
  out_bound : ∀ y, eLpNorm (h y) (ENNReal.ofReal p) μ ≤ H
  grad_bound : ∀ z, eLpNorm (d z) (ENNReal.ofReal p) μ ≤ D
  mixed_bound : ∀ z, eLpNorm (m z) (ENNReal.ofReal p) μ ≤
    ENNReal.ofReal B * ENNReal.ofReal ε ^ 2 * H

/-- A deterministic signed row acts on vector-valued fields with its absolute row sum. -/
theorem signed_row_moment (hp : 1 ≤ p) (h : Y → Ω → E)
    (hh : ∀ y, AEStronglyMeasurable (h y) μ)
    (Q : Y → ℝ) {B : ℝ} (hB : ∑ y, |Q y| ≤ B)
    {H : ℝ≥0∞} (hH : ∀ y, eLpNorm (h y) (ENNReal.ofReal p) μ ≤ H) :
    eLpNorm (fun q => ∑ y, Q y • h y q) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal B * H := by
  refine row_moment hp (Finset.aestronglyMeasurable_fun_sum _ fun y _ =>
    (hh y).const_smul _) hh (fun _ => abs_nonneg _) hB hH fun q => ?_
  exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun y _ => by
    change ‖Q y • h y q‖ = _
    rw [norm_smul, Real.norm_eq_abs])

/-- The correction to the transported field is of second order in the error scale. -/
theorem correction_moment {h : Y → Ω → E} {d : I → Ω → F} {m : K → Ω → G}
    {a v : Ω → E} {Q P : Y → ℝ} {B ε : ℝ} {H D : ℝ≥0∞}
    (hp : 2 ≤ p) (hε : 0 ≤ ε)
    (hr : SiteRows h d m a v Q P B ε) (hm : SiteMoments μ p h d m a v B ε H D) :
    eLpNorm (fun q => a q - v q) (ENNReal.ofReal p) μ ≤
      (ENNReal.ofReal B * (1 + ENNReal.ofReal B)) * ENNReal.ofReal ε ^ 2 * H := by
  obtain ⟨w, u, hw, hu, hws, hus, hb⟩ := hr.correction
  have hrow : ∑ y, ε ^ 2 * w y ≤ ε ^ 2 * B := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hws (sq_nonneg _)
  have hh := row_moment_two (f := fun q => a q - v q)
    (by linarith : 1 ≤ p) (hm.input.sub hm.transport)
    hm.out hm.mixed (fun y => mul_nonneg (sq_nonneg _) (hw y)) hu hrow hus
    hm.out_bound hm.mixed_bound (fun q => by
      simpa only [mul_assoc, ← Finset.mul_sum] using hb q)
  rw [ENNReal.ofReal_mul (sq_nonneg ε), ENNReal.ofReal_pow hε] at hh
  refine hh.trans_eq ?_
  ring

omit [NormedSpace ℝ E] in
/-- Triangle inequality with a common intermediate field. -/
theorem difference_triangle (hp : 1 ≤ p) (f g v : Ω → E) :
    eLpNorm (fun q => f q - g q) (ENNReal.ofReal p) μ ≤
      eLpNorm (fun q => f q - v q) (ENNReal.ofReal p) μ +
        eLpNorm (fun q => v q - g q) (ENNReal.ofReal p) μ := by
  have he : (fun q => f q - g q) = (fun q => f q - v q) + (fun q => v q - g q) := by
    funext q
    change f q - g q = (f q - v q) + (v q - g q)
    abel
  rw [he]
  exact eLpNorm_add_le (ENNReal.one_le_ofReal.mpr hp)

/-- The first transport difference (L4633), before replacing the cut prediction. -/
theorem transport_moment {h : Y → Ω → E} {d : I → Ω → F} {m : K → Ω → G}
    {a v : Ω → E} {Q P : Y → ℝ} {B ε : ℝ} {H D : ℝ≥0∞}
    (hp : 2 ≤ p) (hε : 0 ≤ ε)
    (hr : SiteRows h d m a v Q P B ε) (hm : SiteMoments μ p h d m a v B ε H D) :
    eLpNorm (fun q => v q - ∑ y, Q y • h y q) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal B * ENNReal.ofReal ε * H := by
  obtain ⟨w, hw, hws, hb⟩ := hr.transport
  have hrow : ∑ y, ε * w y ≤ ε * B := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hws hε
  have hh := row_moment (f := fun q => v q - ∑ y, Q y • h y q)
    (by linarith : 1 ≤ p) (hm.transport.sub
      (Finset.aestronglyMeasurable_fun_sum _ fun y _ => (hm.out y).const_smul _))
    hm.out (fun y => mul_nonneg hε (hw y)) hrow hm.out_bound (fun q => by
      simpa only [mul_assoc, ← Finset.mul_sum] using hb q)
  rwa [ENNReal.ofReal_mul hε, mul_comm (ENNReal.ofReal ε)] at hh

/-- Error from replacing one signed row by another. -/
theorem row_difference (hp : 1 ≤ p) (h : Y → Ω → E)
    (hh : ∀ y, AEStronglyMeasurable (h y) μ)
    (Q P : Y → ℝ) {B : ℝ} (hB : ∑ y, |Q y - P y| ≤ B)
    {H : ℝ≥0∞} (hH : ∀ y, eLpNorm (h y) (ENNReal.ofReal p) μ ≤ H) :
    eLpNorm (fun q => (∑ y, Q y • h y q) - ∑ y, P y • h y q)
      (ENNReal.ofReal p) μ ≤ ENNReal.ofReal B * H := by
  have he : (fun q => (∑ y, Q y • h y q) - ∑ y, P y • h y q) =
      fun q => ∑ y, (Q y - P y) • h y q := by
    funext q
    simp only [sub_smul, Finset.sum_sub_distrib]
  rw [he]
  exact signed_row_moment hp h hh _ hB hH

/-- The comparison for the first difference in L4656. -/
theorem first_difference {h : Y → Ω → E} {d : I → Ω → F} {m : K → Ω → G}
    {a v : Ω → E} {Q P : Y → ℝ} {B ε : ℝ} {H D : ℝ≥0∞}
    (hp : 2 ≤ p) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hr : SiteRows h d m a v Q P B ε) (hm : SiteMoments μ p h d m a v B ε H D) :
    eLpNorm (fun q => a q - ∑ y, P y • h y q) (ENNReal.ofReal p) μ ≤
      (ENNReal.ofReal B * (1 + ENNReal.ofReal B) + ENNReal.ofReal B + 1) *
        ENNReal.ofReal ε * H := by
  let qh (q : Ω) := ∑ y, Q y • h y q
  let ph (q : Ω) := ∑ y, P y • h y q
  let e := ENNReal.ofReal ε
  let c := ENNReal.ofReal B
  have he : e ≤ 1 := by simpa [e] using ENNReal.ofReal_le_ofReal hε₁
  have he₂ : e ^ 2 ≤ e := by simpa only [pow_two, mul_one] using mul_le_mul_right he e
  have ht := transport_moment hp hε hr hm
  have hc := correction_moment hp hε hr hm
  have hd := row_difference (p := p) (by linarith) h hm.out Q P hr.tail hm.out_bound
  rw [ENNReal.ofReal_pow hε] at hd
  calc
    _ ≤ eLpNorm (fun q => a q - v q) (ENNReal.ofReal p) μ +
        (eLpNorm (fun q => v q - qh q) (ENNReal.ofReal p) μ +
          eLpNorm (fun q => qh q - ph q) (ENNReal.ofReal p) μ) :=
      (difference_triangle (p := p) (μ := μ) (by linarith) a ph v).trans
        (add_le_add_right (difference_triangle (p := p) (μ := μ) (by linarith) v ph qh) _)
    _ ≤ c * (1 + c) * e ^ 2 * H + (c * e * H + e ^ 2 * H) :=
      add_le_add hc (add_le_add ht hd)
    _ ≤ c * (1 + c) * e * H + (c * e * H + e * H) := by gcongr
    _ = _ := by dsimp [c, e]; ring

omit [NormedSpace ℝ E] in
/-- A field's moment is at most that of an intermediate field plus its correction. -/
theorem moment_le_difference_add (hp : 1 ≤ p) (f g : Ω → E) :
    eLpNorm f (ENNReal.ofReal p) μ ≤
      eLpNorm (fun q => f q - g q) (ENNReal.ofReal p) μ +
        eLpNorm g (ENNReal.ofReal p) μ := by
  have he : f = (fun q => f q - g q) + g := by
    funext q
    change f q = f q - g q + g q
    abel
  conv_lhs => rw [he]
  exact eLpNorm_add_le (ENNReal.one_le_ofReal.mpr hp)

/-- The transport field has a uniform moment in terms of the outgoing peak. -/
theorem transport_field_moment {h : Y → Ω → E} {d : I → Ω → F} {m : K → Ω → G}
    {a v : Ω → E} {Q P : Y → ℝ} {B ε : ℝ} {H D : ℝ≥0∞}
    (hp : 2 ≤ p) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hr : SiteRows h d m a v Q P B ε) (hm : SiteMoments μ p h d m a v B ε H D) :
    eLpNorm v (ENNReal.ofReal p) μ ≤ 2 * ENNReal.ofReal B * H := by
  have he : ENNReal.ofReal ε ≤ 1 := by simpa using ENNReal.ofReal_le_ofReal hε₁
  refine (moment_le_difference_add (by linarith) v (fun q => ∑ y, Q y • h y q)).trans ?_
  calc
    _ ≤ ENNReal.ofReal B * ENNReal.ofReal ε * H + ENNReal.ofReal B * H :=
      add_le_add (transport_moment hp hε hr hm)
        (signed_row_moment (by linarith) h hm.out Q hr.row hm.out_bound)
    _ ≤ ENNReal.ofReal B * 1 * H + ENNReal.ofReal B * H := by gcongr
    _ = _ := by ring

/-- The square estimate for the transport field and cut prediction (L4641). -/
theorem transport_square_moment {h : Y → Ω → E} {d : I → Ω → F} {m : K → Ω → G}
    {a v : Ω → E} {Q P : Y → ℝ} {B ε : ℝ} {H D : ℝ≥0∞}
    (hp : 2 ≤ p) (hε : 0 ≤ ε)
    (hr : SiteRows h d m a v Q P B ε) (hm : SiteMoments μ p h d m a v B ε H D) :
    eLpNorm (fun q => ‖v q‖ ^ 2 - ∑ y, Q y * ‖h y q‖ ^ 2)
      (ENNReal.ofReal (p / 2)) μ ≤
        ENNReal.ofReal B * (D ^ 2 + (ENNReal.ofReal ε * H) ^ 2) := by
  obtain ⟨w, u, hw, hu, hws, hus, hb⟩ := hr.square
  have hrow : ∑ y, ε ^ 2 * w y ≤ ε ^ 2 * B := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hws (sq_nonneg _)
  have hsq (y : Y) :
      eLpNorm (fun q => ‖h y q‖ ^ 2) (ENNReal.ofReal (p / 2)) μ ≤ H ^ 2 := by
    rw [square_moment (by linarith : 0 ≤ p) (hm.out y)]
    gcongr
    exact hm.out_bound y
  have hd (z : I) :
      eLpNorm (fun q => ‖d z q‖ ^ 2) (ENNReal.ofReal (p / 2)) μ ≤ D ^ 2 := by
    rw [square_moment (by linarith : 0 ≤ p) (hm.grad z)]
    gcongr
    exact hm.grad_bound z
  have hmeas : AEStronglyMeasurable
      (fun q => ‖v q‖ ^ 2 - ∑ y, Q y * ‖h y q‖ ^ 2) μ :=
    (hm.transport.norm.pow 2).sub (Finset.aestronglyMeasurable_fun_sum _ fun y _ =>
      aestronglyMeasurable_const.mul ((hm.out y).norm.pow 2))
  have hh := row_moment_two (p := p / 2)
    (h := fun z q => ‖d z q‖ ^ 2) (g := fun y q => ‖h y q‖ ^ 2)
    (by linarith) hmeas
    (fun z => (hm.grad z).norm.pow 2) (fun y => (hm.out y).norm.pow 2)
    hu (fun y => mul_nonneg (sq_nonneg _) (hw y)) hus hrow hd hsq (fun q => by
      simp only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (_ : ℝ)),
        mul_assoc, ← Finset.mul_sum]
      exact hb q)
  rw [ENNReal.ofReal_mul (sq_nonneg ε), ENNReal.ofReal_pow hε] at hh
  exact hh.trans_eq (by ring)

/-- Hölder bounds the changes of squares in L4657–L4659. -/
theorem square_difference {h : Y → Ω → E} {d : I → Ω → F} {m : K → Ω → G}
    {a v : Ω → E} {Q P : Y → ℝ} {B ε : ℝ} {H D : ℝ≥0∞}
    (hp : 2 ≤ p) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hr : SiteRows h d m a v Q P B ε) (hm : SiteMoments μ p h d m a v B ε H D) :
    let c := ENNReal.ofReal B
    eLpNorm (fun q => ‖a q‖ ^ 2 - ∑ y, P y * ‖h y q‖ ^ 2)
      (ENNReal.ofReal (p / 2)) μ ≤
      (c * (1 + c) * (4 * c + c * (1 + c)) + c + 1) *
        (D ^ 2 + (ENNReal.ofReal ε * H) ^ 2) := by
  dsimp only
  let c := ENNReal.ofReal B
  let e := ENNReal.ofReal ε
  have he : e ≤ 1 := by simpa [e] using ENNReal.ofReal_le_ofReal hε₁
  have he₂ : e ^ 2 ≤ 1 := by simpa using pow_le_pow_left' he 2
  have hv := transport_field_moment hp hε hε₁ hr hm
  have hc := correction_moment hp hε hr hm
  have ha : eLpNorm a (ENNReal.ofReal p) μ ≤ (c * (1 + c) + 2 * c) * H := by
    refine (moment_le_difference_add (by linarith) a v).trans ((add_le_add hc hv).trans ?_)
    calc
      _ ≤ c * (1 + c) * 1 * H + 2 * c * H := by gcongr
      _ = _ := by ring
  have hdiff := square_difference_moment hp hm.input hm.transport
  have hdiff' : eLpNorm (fun q => ‖a q‖ ^ 2 - ‖v q‖ ^ 2)
      (ENNReal.ofReal (p / 2)) μ ≤
      c * (1 + c) * (4 * c + c * (1 + c)) * (e * H) ^ 2 := by
    refine hdiff.trans ((mul_le_mul hc (add_le_add ha hv) bot_le bot_le).trans_eq ?_)
    ring
  have hsquare := transport_square_moment hp hε hr hm
  have hsq (y : Y) :
      eLpNorm (fun q => ‖h y q‖ ^ 2) (ENNReal.ofReal (p / 2)) μ ≤ H ^ 2 := by
    rw [square_moment (by linarith : 0 ≤ p) (hm.out y)]
    gcongr
    exact hm.out_bound y
  have htail := row_difference (p := p / 2) (by linarith)
    (fun y q => ‖h y q‖ ^ 2) (fun y => (hm.out y).norm.pow 2) Q P hr.tail hsq
  rw [ENNReal.ofReal_pow hε] at htail
  let a₂ (q : Ω) := ‖a q‖ ^ 2
  let v₂ (q : Ω) := ‖v q‖ ^ 2
  let q₂ (q : Ω) := ∑ y, Q y * ‖h y q‖ ^ 2
  let p₂ (q : Ω) := ∑ y, P y * ‖h y q‖ ^ 2
  calc
    _ ≤ eLpNorm (fun q => a₂ q - v₂ q) (ENNReal.ofReal (p / 2)) μ +
        (eLpNorm (fun q => v₂ q - q₂ q) (ENNReal.ofReal (p / 2)) μ +
          eLpNorm (fun q => q₂ q - p₂ q) (ENNReal.ofReal (p / 2)) μ) :=
      (difference_triangle (p := p / 2) (μ := μ) (by linarith) a₂ p₂ v₂).trans
        (add_le_add_right (difference_triangle (p := p / 2) (μ := μ)
          (by linarith) v₂ p₂ q₂) _)
    _ ≤ c * (1 + c) * (4 * c + c * (1 + c)) * (e * H) ^ 2 +
        (c * (D ^ 2 + (e * H) ^ 2) + e ^ 2 * H ^ 2) :=
      add_le_add hdiff' (add_le_add hsquare htail)
    _ = (c * (1 + c) * (4 * c + c * (1 + c)) + c + 1) * (e * H) ^ 2 +
        c * D ^ 2 := by ring
    _ ≤ _ := by
      let K := c * (1 + c) * (4 * c + c * (1 + c)) + c + 1
      change K * (e * H) ^ 2 + c * D ^ 2 ≤ K * (D ^ 2 + (e * H) ^ 2)
      have hK : c ≤ K := (le_add_left le_rfl).trans (le_add_right le_rfl)
      calc
        _ ≤ K * (e * H) ^ 2 + K * D ^ 2 := add_le_add_right (mul_le_mul_left hK _) _
        _ = _ := by ring

end

end SigmaModel.PinComparisonAux
