module

public import SigmaModel.Proofs.Mass.One.StripCoordinates

/-! # Inserted strip moments, L6225–L6232
The lifted anchor is translated to the beginning of the retained strip.
For the reflected moment the retained strip begins one strip-length earlier. -/

public section

open MeasureTheory

namespace SigmaModel.MassOneRows

open ExcessHilbertSchmidt

noncomputable section

variable {n w a : ℕ} [NeZero w]

/-- Express a test on ZMod-labelled transverse rows in Fin row coordinates. -/
def rowTest (V : Config (Fin (a + 1) × ZMod w) n → ℝ)
    (q : Fin (a + 1) → Row n w) : ℝ :=
  V fun i => q i.1 ((ZMod.finEquiv w).symm i.2)

theorem measurable_rowTest {V : Config (Fin (a + 1) × ZMod w) n → ℝ}
    (hV : Measurable V) : Measurable (rowTest V) :=
  hV.comp (Measurable.of_eval fun _ => (measurable_pi_apply _).comp (measurable_pi_apply _))

/-- The row test multiplied by the Boltzmann factors along its internal bonds. -/
def weight (β : ℝ) (V : Config (Fin (a + 1) × ZMod w) n → ℝ)
    (q : Fin (a + 1) → Row n w) : ℝ :=
  rowTest V q * internal (rowPower β 1) q

theorem measurable_weight {β : ℝ} {V : Config (Fin (a + 1) × ZMod w) n → ℝ}
    (hV : Measurable V) : Measurable (weight β V) := by
  have hc : Continuous (internal (rowPower β 1) : (Fin (a + 1) → Row n w) → ℝ) := by
    unfold internal
    rw [rowPower_one]
    exact continuous_finsetProd _ fun i _ => (continuous_rowKernelReal β).comp
      ((continuous_apply _).prodMk (continuous_apply _))
  exact (measurable_rowTest hV).mul hc.measurable

omit [NeZero w] in
private theorem rowPower_one_le_one {β : ℝ} (hβ : 0 ≤ β) (p : Row n w × Row n w) :
    rowPower β 1 p ≤ 1 := by
  simp only [rowPower_one, rowTransferKernel, Complex.ofReal_re, Real.exp_le_one_iff]
  exact neg_nonpos.mpr (add_nonneg
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))))

theorem bounded_weight {β : ℝ} (hβ : 0 ≤ β)
    {V : Config (Fin (a + 1) × ZMod w) n → ℝ}
    (h₀ : ∀ q, 0 ≤ V q) (hbound : ∃ C : ℝ, ∀ q, V q ≤ C) :
    ∃ C : ℝ, ∀ q, ‖weight β V q‖ ≤ C := by
  obtain ⟨C, hC⟩ := hbound
  refine ⟨C, fun q => ?_⟩
  have hp : 0 ≤ internal (rowPower β 1) q := by
    unfold internal
    exact Finset.prod_nonneg fun i _ => (rowKernelReal_pos β _).le
  have hq : internal (rowPower β 1) q ≤ 1 := by
    unfold internal
    exact Finset.prod_le_one₀ (fun i _ => (rowKernelReal_pos β _).le)
      (fun i _ => rowPower_one_le_one hβ _)
  change ‖rowTest V q * internal (rowPower β 1) q‖ ≤ C
  have hr : 0 ≤ rowTest V q := h₀ _
  rw [Real.norm_of_nonneg (mul_nonneg hr hp)]
  exact (mul_le_of_le_one_right hr hq).trans (hC _)

private theorem finEquiv_cast (j : Fin w) :
    ZMod.finEquiv w j = (j.val : ZMod w) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne w)
  exact (Fin.cast_val_eq_self j).symm

private theorem finEquiv_symm_cast (j : ZMod w) :
    (((ZMod.finEquiv w).symm j).val : ZMod w) = j := by
  rw [← finEquiv_cast]
  exact (ZMod.finEquiv w).apply_symm_apply j

private theorem comp_translate_integral {t : ℕ} [NeZero t] (hn : 0 < n) (β : ℝ)
    (anchor : ℤ) {F : Config (Site t w) n → ℝ} (hF : Measurable F) :
    (∫ q, F (fun x => q (((anchor : ZMod t) + x.1), x.2)) ∂torusLaw β t w n) =
      ∫ q, F q ∂torusLaw β t w n := by
  have hT := LocTileProof.preserve_translation (t := t) (w := w) hn β ((anchor : ZMod t), 0)
  have h := integral_map hT.aemeasurable (hF.aestronglyMeasurable)
  rw [hT.map_eq] at h
  symm at h
  convert h using 2
  funext q
  congr 1
  funext x
  congr 1
  exact Prod.ext rfl (zero_add _).symm

variable [IsProbabilityMeasure (RowMeasure n w)]

theorem single_moment (hn : 3 ≤ n) {β : ℝ} (hβ : 0 < β) (hw : 3 ≤ w)
    (D : CountSpectrum n β w) (b : ℕ) [NeZero (a + b)] (ht : 3 ≤ a + b) (hb : 1 ≤ b)
    (anchor : ℤ) {V : Config (Fin (a + 1) × ZMod w) n → ℝ} (hV : Measurable V) :
    partitionFn β (a + b) w n * (∫ q, massReadRows anchor V q ∂torusLaw β (a + b) w n) =
      ∫ q, weight β V q * rowPower β b (q (Fin.last a), q 0)
        ∂Measure.pi (fun _ => RowMeasure n w) := by
  let F := rowTest V
  have hF := measurable_rowTest hV
  have hread (q : Config (Site (a + b) w) n) :
      massReadRows anchor V q = F (countStripRestrict (a := a) (b := b)
        (fun x => q (((anchor : ZMod (a + b)) + x.1), x.2))) := by
    change V _ = V _
    congr 1
    funext i
    simp only [countStripRestrict, finEquiv_symm_cast, Int.cast_add, Int.cast_natCast]
  have hπ : Measurable (countStripRestrict (n := n) (a := a) (b := b) (w := w)) :=
    Measurable.of_eval fun _ => Measurable.of_eval fun _ => measurable_pi_apply _
  simp_rw [hread]
  have htrans := comp_translate_integral (by omega : 0 < n) β anchor (hF.comp hπ)
  simp only [Function.comp_apply] at htrans
  rw [htrans]
  rw [strip_integral hn hβ hw D a b ht hb hF]
  apply integral_congr_ae
  filter_upwards with q
  change F q * (internal (rowPower β 1) q * rowPower β b (q (Fin.last a), q 0)) = _
  unfold weight
  change F q * _ = (F q * internal (rowPower β 1) q) * _
  ring

private def forwardStrip (q : Fin ((a + 1) + (a + 1)) → Row n w) :
    Fin (a + 1) → Row n w := fun i => q (Fin.natAdd (a + 1) i)

private def reflectedStrip (q : Fin ((a + 1) + (a + 1)) → Row n w) :
    Fin (a + 1) → Row n w := fun i => q (i.rev.castAdd (a + 1))

omit [NeZero w] [IsProbabilityMeasure (RowMeasure n w)] in
private theorem measurable_forwardStrip : Measurable (forwardStrip (n := n) (w := w) (a := a)) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

omit [NeZero w] [IsProbabilityMeasure (RowMeasure n w)] in
private theorem measurable_reflectedStrip :
    Measurable (reflectedStrip (n := n) (w := w) (a := a)) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

theorem reflected_moment (hn : 3 ≤ n) {β : ℝ} (hβ : 0 < β) (hw : 3 ≤ w)
    (D : CountSpectrum n β w) (b : ℕ) [NeZero ((a + 1 + a) + b)]
    (ht : 3 ≤ (a + 1 + a) + b) (hb : 1 ≤ b)
    (anchor : ℤ) {V : Config (Fin (a + 1) × ZMod w) n → ℝ} (hV : Measurable V) :
    let t := (a + 1 + a) + b
    let ν := Measure.pi fun _ : Fin (a + 1) => RowMeasure n w
    partitionFn β t w n *
      (∫ q, massReadRows anchor V q *
        V (fun i => q (((anchor - 1 - i.1.val : ℤ) : ZMod t), i.2)) ∂torusLaw β t w n) =
      ∫ p, weight β V p.1 * weight β V p.2 * rowPower β 1 (p.1 0, p.2 0) *
        rowPower β b (p.2 (Fin.last a), p.1 (Fin.last a)) ∂ν.prod ν := by
  intro t ν
  let F (q : Fin ((a + 1) + (a + 1)) → Row n w) :=
    rowTest V (forwardStrip q) * rowTest V (reflectedStrip q)
  have hF : Measurable F := ((measurable_rowTest hV).comp measurable_forwardStrip).mul
    ((measurable_rowTest hV).comp measurable_reflectedStrip)
  let c := anchor - (a + 1 : ℕ)
  have hread (q : Config (Site t w) n) :
      massReadRows anchor V q *
        V (fun i => q (((anchor - 1 - i.1.val : ℤ) : ZMod t), i.2)) =
      F (countStripRestrict (a := a + 1 + a) (b := b)
        (fun x => q (((c : ZMod t) + x.1), x.2))) := by
    change V _ * V _ = V _ * V _
    congr 2
    · funext i
      simp only [countStripRestrict, forwardStrip, finEquiv_symm_cast, Int.cast_add,
        Int.cast_natCast, Fin.val_natAdd, c, Int.cast_sub]
      push_cast
      congr 2
      ring
    · funext i
      simp only [countStripRestrict, reflectedStrip, finEquiv_symm_cast, Int.cast_sub,
        Int.cast_natCast, Fin.val_castAdd, Fin.val_rev, c]
      have hi : (i.1.val : ℕ) ≤ a := by omega
      rw [Nat.cast_sub (by omega : i.1.val + 1 ≤ a + 1)]
      congr 2
      push_cast
      ring
  have hπ : Measurable
      (countStripRestrict (n := n) (a := a + 1 + a) (b := b) (w := w)) :=
    Measurable.of_eval fun _ => Measurable.of_eval fun _ => measurable_pi_apply _
  simp_rw [hread]
  have htrans := comp_translate_integral (by omega : 0 < n) β c (hF.comp hπ)
  simp only [Function.comp_apply] at htrans
  rw [htrans]
  rw [strip_integral hn hβ hw D (a + 1 + a) b ht hb hF]
  let G (q : Fin ((a + 1) + (a + 1)) → Row n w) :=
    F q * closedPath (rowPower β 1) (rowPower β b) q
  have hg : Measurable G := by
    have hc := continuous_kernel D hb
    have hcb : Continuous (rowPower (n := n) (w := w) β b) := by
      have hfun : rowPower (n := n) (w := w) β b =
          fun p => D.kernel b p.1 p.2 * ‖D.operator‖ ^ b := by
        funext p
        simp only [CountSpectrum.kernel, rowPower]
        field_simp [D.norm_pos.ne']
      rw [hfun]
      exact hc.mul continuous_const
    exact hF.mul (continuous_closedPath (by rw [rowPower_one]; exact continuous_rowKernelReal β)
      hcb).measurable
  have hj := measurePreserving_join (a := a) (RowMeasure n w)
  have he := integral_map hj.aemeasurable (hg.aestronglyMeasurable)
  rw [hj.map_eq] at he
  change (∫ q, G q ∂Measure.pi (fun _ => RowMeasure n w)) = _
  rw [he]
  apply integral_congr_ae
  filter_upwards with p
  have hy : forwardStrip (joinStrips p.1 p.2) = p.2 :=
    funext (join_read_forward p.1 p.2)
  have hz : reflectedStrip (joinStrips p.1 p.2) = p.1 :=
    funext (join_read_reflected p.1 p.2)
  change G (joinStrips p.1 p.2) = _
  simp only [G, F, hy, hz, join_closedPath (rowPower_one_symm β), weight]
  ring

end

end SigmaModel.MassOneRows
