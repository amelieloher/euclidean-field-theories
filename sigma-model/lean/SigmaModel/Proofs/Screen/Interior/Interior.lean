module

public import SigmaModel.Statements.Screen.Decrease
public import SigmaModel.Statements.Bg.Forms.Fibred
public import SigmaModel.Statements.Bg.Forms.Mixed
public import SigmaModel.Statements.FormCalc.Score
import SigmaModel.Proofs.Screen.Interior.Cutoff
import SigmaModel.Proofs.Screen.Interior.Averages
import SigmaModel.Proofs.Screen.Amplitude.Geometry
import SigmaModel.Proofs.FormCalc.Divergence.SitePairBounds
import SigmaModel.Proofs.FormCalc.Divergence.RotationDivergence
import Mathlib.Tactic.Linarith

/-!
# ScreenInterior

The residual, localization by the boundary-distance cutoff, and averaged strip estimate
of L6010–L6022, using the amplitude estimate at L6003–L6009.
-/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace SigmaModel

open FormCalc Bg

namespace ScreenInterior

noncomputable section

private theorem box_cutoffError_le (hsite : SitePairBounds.Stmt)
    {n t w S : ℕ} (hb : IsScreenBox t w S) (a : Site t w)
    (β h : ℝ) (hβ : 0 < β) (hh : 0 < h) {ν : Measure (Config (square a S) n)}
    (V : FormSp ℝ ν 1) :
    cutoffError β (bondCount Subtype.val) (fun _ => h / √β)
      (fun l : Fin 1 → square a S => screenInteriorCutoff (square a S) h (l 0)) V ≤
        2 * ‖V‖ ^ 2 := by
  refine cutoffError_le hsite β (h / √β) _ (screenInteriorCutoff (square a S) h ∘ Subtype.val)
    boxBond_symm boxBond_nonneg boxBond_row (fun x y hc => ?_) hβ.le V
  have he := cutoff_edge hb a x.val y.val hh (boxBond_dist hc)
  have hsq : (screenInteriorCutoff (square a S) h x -
      screenInteriorCutoff (square a S) h y) ^ 2 ≤ (1 / h) ^ 2 := by
    rw [← sq_abs]
    gcongr
  change β * (h / √β) ^ 2 *
    (screenInteriorCutoff (square a S) h x - screenInteriorCutoff (square a S) h y) ^ 2 ≤ 1
  rw [div_pow, Real.sq_sqrt hβ.le, show β * (h ^ 2 / β) = h ^ 2 by field_simp]
  calc
    _ ≤ h ^ 2 * (1 / h) ^ 2 := mul_le_mul_of_nonneg_left hsq (sq_nonneg h)
    _ = 1 := by field_simp

private theorem cutoffError_measurable (hf : FibreLabelsMeasurable.Stmt)
    {n t w : ℕ} (hn : 0 < n) (β h : ℝ) (X : Finset (Site t w))
    (A : Matrix (Fin n) (Fin n) ℝ) (χ : Site t w → ℝ) :
    Measurable fun η => cutoffError β (bondCount Subtype.val) (fun _ => h / √β)
      (fun l : Fin 1 → X => χ (l 0))
      (boxPair β h X (rotArr (𝕜 := ℝ) (fun _ => 1) (fun _ => A)) η).fst := by
  simp_rw [cutoffError_sitePair β (h / √β) (bondCount Subtype.val) (fun x : X => χ x)]
  apply Measurable.div ?_ measurable_const
  exact Finset.measurable_sum _ fun x _ => Finset.measurable_sum _ fun y _ =>
    measurable_const.mul (rotation_sites_measurable hf hn β h X A (fun _ => 1) x y)

private theorem cutoff_average (hlocal : LocalisationPair.Stmt) (hrot : RotationDivergence.Stmt)
    (hsite : SitePairBounds.Stmt) (hf : FibreMeasurable.Stmt) (hfl : FibreLabelsMeasurable.Stmt)
    {n t w S : ℕ} (hn : 2 ≤ n) (hb : IsScreenBox t w S) (a : Site t w)
    (β h : ℝ) (hβ : 0 < β) (hh : 1 ≤ h)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A)
    (μ : Measure (Config (Site t w) n)) [IsFiniteMeasure μ] :
    let X := square a S
    let χ := screenInteriorCutoff X h
    let g : Site t w → ℝ := fun x => χ x ^ 2
    let U := rotArr (𝕜 := ℝ) (fun _ : Site t w => 1) (fun _ => A)
    let W := fun η => condLaw β X η
    let P := boxPair β h X U
    let m := ∫ η, ‖P η‖ ^ 2 ∂μ
    let m₂ := ∫ η, ‖boxPair β h X (rotArr g (fun _ => A)) η‖ ^ 2 ∂μ
    ∀ (Y' : ∀ η, FormSp ℝ (W η) 1) (D : ∀ η, PairSp ℝ (W η) 0),
      (∀ η, IsLabelMul (fun l : Fin 1 → X => χ (l 0)) (P η).fst (Y' η)) →
      (∀ η, WithLp.toLp 2 (Y' η, D η) ∈ hodgeGraph ℝ (W η) (fun _ => h / √β) 0) →
      Integrable (fun η => ‖Y' η‖ ^ 2 + ‖D η‖ ^ 2) μ ∧
        (∫ η, ‖Y' η‖ ^ 2 + ‖D η‖ ^ 2 ∂μ) ≤ √(m * m₂) + 2 * m := by
  intro X χ g U W P m m₂ Y' D hY' hD
  have hn' : 0 < n := by omega
  let E (η : Config (Site t w) n) := ‖Y' η‖ ^ 2 + ‖D η‖ ^ 2
  let F (η : Config (Site t w) n) := ⟪boxCls β X (rotArr g (fun _ => A)) η, (P η).fst⟫_ℝ
  let R (η : Config (Site t w) n) := cutoffError β (bondCount Subtype.val)
    (fun _ => h / √β) (fun l : Fin 1 → X => χ (l 0)) (P η).fst
  have he : ∀ η, E η = F η + R η :=
    fun η => cutoff_fibre hlocal hrot hn β h hh hβ X A hA η (Y' η) (D η) (hY' η) (hD η)
  have hE : Measurable E := by
    rw [funext he]
    exact (rotation_measurable hf hn' β h X A (fun _ => 1) g).2.add
      (cutoffError_measurable hfl hn' β h X A χ)
  obtain ⟨hF, hFbound⟩ := rotation_pair_integral hf hn' β h X A (fun _ => 1) g μ
  have hP : Integrable (fun η => ‖P η‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq (rotation_measurable hf hn' β h X A (fun _ => 1)
      (fun _ => 1)).1.aestronglyMeasurable).1 (rotation_memLp hf hn' β h X A (fun _ => 1) μ)
  have hpoint (η) : E η ≤ F η + 2 * ‖P η‖ ^ 2 := by
    rw [he]
    apply add_le_add_right
    have hs : ‖(P η).fst‖ ^ 2 ≤ ‖P η‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      exact le_add_of_nonneg_right (sq_nonneg _)
    exact (box_cutoffError_le hsite hb a β h hβ (by linarith) (P η).fst).trans
      (mul_le_mul_of_nonneg_left hs zero_le_two)
  have hG : Integrable (fun η => F η + 2 * ‖P η‖ ^ 2) μ := hF.add (hP.const_mul _)
  have hEi : Integrable E μ :=
    hG.mono' hE.aestronglyMeasurable (.of_forall fun η => by
      rw [Real.norm_of_nonneg (show 0 ≤ E η by dsimp [E]; positivity)]
      exact hpoint η)
  refine ⟨hEi, ?_⟩
  calc
    (∫ η, E η ∂μ) ≤ ∫ η, F η + 2 * ‖P η‖ ^ 2 ∂μ :=
      integral_mono_ae hEi hG (.of_forall hpoint)
    _ = (∫ η, F η ∂μ) + 2 * m := by
      rw [integral_add hF (hP.const_mul _), integral_const_mul]
    _ ≤ √(m * m₂) + 2 * m :=
      add_le_add_left ((le_abs_self _).trans hFbound) _

private theorem boundary_average (hf : FibreMeasurable.Stmt)
    {n t w : ℕ} (hn : 0 < n) (β h : ℝ) (X : Finset (Site t w))
    (A : Matrix (Fin n) (Fin n) ℝ) (χ : Site t w → ℝ)
    (μ : Measure (Config (Site t w) n)) [IsFiniteMeasure μ] :
    let U := rotArr (𝕜 := ℝ) (fun _ : Site t w => 1) (fun _ => A)
    let P := boxPair β h X U
    let m := ∫ η, ‖P η‖ ^ 2 ∂μ
    let g : Site t w → ℝ := fun x => 1 - χ x
    let m₁ := ∫ η, ‖boxPair β h X (rotArr g (fun _ => A)) η‖ ^ 2 ∂μ
    ∀ (Y' : ∀ η, FormSp ℝ (condLaw β X η) 1),
      (∀ η, IsLabelMul (fun l : Fin 1 → X => χ (l 0)) (P η).fst (Y' η)) →
      Integrable (fun η => ⟪boxCls β X U η, (P η).fst - Y' η⟫_ℝ) μ ∧
      |∫ η, ⟪boxCls β X U η, (P η).fst - Y' η⟫_ℝ ∂μ| ≤ √(m * m₁) := by
  intro U P m g m₁ Y' hY'
  have he (η) : ⟪boxCls β X U η, (P η).fst - Y' η⟫_ℝ =
      ⟪boxCls β X (rotArr g (fun _ => A)) η, (P η).fst⟫_ℝ := by
    have he' := label_pair (fun x : X => g x) (P η).fst ((P η).fst - Y' η)
      (labelMul_complement (fun x : X => χ x) (P η).fst (Y' η) (hY' η))
      (boxArr X U η) (rotation_box_memLp hn β X A (fun _ => 1) η)
    have hR : (fun q I => g (I 0).1 * boxArr X U η q I) =
        boxArr X (rotArr g (fun _ => A)) η := by
      funext q I
      simp only [U, rotation_box_eq, rotArr, oneArr, one_mul]
    rw [hR] at he'
    exact he'
  simp_rw [he]
  exact rotation_pair_integral hf hn β h X A (fun _ => 1) g μ

private theorem cutoff_square_edge {t w S : ℕ} (hb : IsScreenBox t w S)
    (a x y : Site t w) {h r : ℝ} (hr : 0 < r) (hrh : r ≤ h) (hxy : siteDist x y = 1) :
    |screenInteriorCutoff (square a S) h x ^ 2 - screenInteriorCutoff (square a S) h y ^ 2| ≤
      2 / r := by
  let χ := screenInteriorCutoff (square a S) h
  have hv := cutoff_edge hb a x y (hr.trans_le hrh) hxy.le
  have hx := cutoff_range (square a S) h x
  have hy := cutoff_range (square a S) h y
  change |χ x ^ 2 - χ y ^ 2| ≤ _
  rw [show χ x ^ 2 - χ y ^ 2 = (χ x - χ y) * (χ x + χ y) by ring, abs_mul]
  rw [abs_of_nonneg (add_nonneg hx.1 hy.1)]
  calc
    _ ≤ (1 / h) * 2 := mul_le_mul hv (by linarith [hx.2, hy.2])
      (add_nonneg hx.1 hy.1) (one_div_nonneg.mpr (hr.trans_le hrh).le)
    _ = 2 / h := by ring
    _ ≤ 2 / r := div_le_div_of_nonneg_left zero_le_two hr hrh

private theorem strip_edge {t w S : ℕ} (hb : IsScreenBox t w S)
    (a x y : Site t w) {h r : ℝ} (hr : 0 < r) (hrh : r ≤ h) (hxy : siteDist x y = 1) :
    |(1 - screenInteriorCutoff (square a S) h x) -
      (1 - screenInteriorCutoff (square a S) h y)| ≤ 2 / r := by
  let χ := screenInteriorCutoff (square a S) h
  change |(1 - χ x) - (1 - χ y)| ≤ _
  rw [show (1 - χ x) - (1 - χ y) = -(χ x - χ y) by ring, abs_neg]
  calc
    _ ≤ 1 / h := cutoff_edge hb a x y (hr.trans_le hrh) hxy.le
    _ ≤ 1 / r := div_le_div_of_nonneg_left zero_le_one hr hrh
    _ ≤ 2 / r := div_le_div_of_nonneg_right one_le_two hr.le

private theorem strip_cost_comparison {S : ℕ} (hS : 0 < S) {β B h : ℝ}
    (hβ : 0 < β) (hB : 0 ≤ B) {W : ℕ} (hW : (W : ℝ) ≤ 24 * h * S) :
    B * W / β ≤ 24 * (B * (S * S : ℕ) / β) * h / S := by
  have hs : (S : ℝ) ≠ 0 := by exact_mod_cast hS.ne'
  rw [Nat.cast_mul, show 24 * (B * ((S : ℝ) * S) / β) * h / S =
    B * (24 * h * S) / β by field_simp]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hW hB) hβ.le

end

end ScreenInterior

open ScreenInterior

theorem ScreenInterior.proof_of
    (hamp : ScreenAmplitude.Stmt) (hlocal : Bg.LocalisationPair.Stmt)
    (hf : Bg.FibreMeasurable.Stmt) (hfl : Bg.FibreLabelsMeasurable.Stmt) :
    ScreenInterior.Stmt := by
  classical
  intro n L hn hL K hK
  obtain ⟨C₀, hC₀, hAmp⟩ := hamp n L hn hL K 2 hK zero_le_two
  refine ⟨3 * C₀ + √(24 * C₀) + 1, by positivity, ?_⟩
  intro β B J hdata t w k hJ hb a A hplane X r h χ U μ _ hμ M hM M₀ Y W m
  have hn' : 0 < n := by omega
  have hβ : 0 < β := lt_of_lt_of_le zero_lt_one hdata.1
  have hr : 0 < r := pow_pos (by omega : 0 < L) _
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hrd : r ∣ L ^ k := pow_dvd_pow _ hJ
  have hrh : (r : ℝ) ≤ h := by
    change (r : ℝ) ≤ √((r : ℝ) * (L : ℝ) ^ k)
    apply Real.le_sqrt_of_sq_le
    have hle : (r : ℝ) ≤ (L : ℝ) ^ k := by
      rw [← Nat.cast_pow]
      exact_mod_cast Nat.le_of_dvd hb.1 hrd
    simpa only [pow_two] using mul_le_mul_of_nonneg_left hle hr'.le
  have hh : 1 ≤ h := (by exact_mod_cast hr : (1 : ℝ) ≤ r).trans hrh
  let R := planeGen A.1 A.2
  have hR : R.transpose = -R := by
    simp [R, planeGen, Matrix.transpose_sub, Matrix.transpose_single, neg_sub]
  have hm0 : 0 ≤ M₀ := by dsimp [M₀]; positivity
  have hm : 0 ≤ m := integral_nonneg fun _ => sq_nonneg _
  let N (g : Site t w → ℝ) :=
    ∫ η, ‖boxPair β h X (rotArr g (fun _ => R)) η‖ ^ 2 ∂μ
  have hAmp' (T : Finset (Finset (Site t w))) (g : Site t w → ℝ)
      (hT : T ⊆ screenTiles X a r)
      (hg : ∀ x ∈ X, |g x| ≤ 1 ∧ (x ∉ T.biUnion id → g x = 0))
      (hl : ∀ x ∈ X, ∀ y ∈ X, siteDist x y = 1 → |g x - g y| ≤ 2 / (r : ℝ)) :
      N g ≤ C₀ * M.toReal * (T.biUnion id).card / β :=
    hAmp β B J hdata t w k hJ hb a A hplane h hrh T g hT hg hl μ hμ hM
  have hFull := ScreenAmplitude.selected_union hb (a := a)
    (T := screenTiles X a r) hr hrd (Finset.Subset.refl _)
  have hFullCard : (((screenTiles X a r).biUnion id).card : ℝ) ≤ X.card :=
    by exact_mod_cast Finset.card_le_card hFull.1
  have hfull (g : Site t w → ℝ) (hg : ∀ x ∈ X, |g x| ≤ 1)
      (hl : ∀ x ∈ X, ∀ y ∈ X, siteDist x y = 1 → |g x - g y| ≤ 2 / (r : ℝ)) :
      N g ≤ C₀ * M₀ := by
    refine (hAmp' _ g (Finset.Subset.refl _) (fun x hx => ⟨hg x hx, fun hn => ?_⟩) hl).trans ?_
    · exact (hn (all_tiles_cover hb a hr hx)).elim
    · unfold M₀
      rw [← mul_div_assoc, ← mul_assoc]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hFullCard (by positivity)) hβ.le
  have hmBound : m ≤ C₀ * M₀ :=
    hfull (fun _ => 1) (fun _ _ => by norm_num) (fun _ _ _ _ _ => by simp; positivity)
  have hsqBound : N (fun x => χ x ^ 2) ≤ C₀ * M₀ := by
    apply hfull
    · intro x _
      have hx := cutoff_range X h x
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ hx.1 hx.2
    · intro x _ y _ hxy
      exact cutoff_square_edge hb a x y hr' hrh hxy
  let T := stripTiles X a r h
  have hstrip := stripTiles_spec hb a hr hrh
  have hTsub : T.biUnion id ⊆ X :=
    (ScreenAmplitude.selected_union hb hr hrd hstrip.1).1
  have hTcard : ((T.biUnion id).card : ℝ) ≤ 24 * h * (L : ℝ) ^ k := by
    have hc := hstrip.2.2
    change ((T.biUnion id ∩ X).card : ℝ) ≤ 24 * h * ↑(L ^ k) at hc
    rw [Finset.inter_eq_left.mpr hTsub, Nat.cast_pow] at hc
    exact hc
  have hstripBound : N (fun x => 1 - χ x) ≤ 24 * C₀ * M₀ * h / (L : ℝ) ^ k := by
    refine (hAmp' T _ hstrip.1 (fun x hx => ⟨?_, hstrip.2.1 x hx⟩)
      (fun x _ y _ hxy => strip_edge hb a x y hr' hrh hxy)).trans ?_
    · have hhx := cutoff_range X h x
      rw [abs_of_nonneg (sub_nonneg.2 hhx.2)]
      linarith [hhx.1]
    · have hcomp := strip_cost_comparison (S := L ^ k) hb.1 (B := C₀ * M.toReal) hβ
        (by positivity) (by simpa only [Nat.cast_pow] using hTcard)
      unfold M₀
      rw [← Nat.cast_pow, show X.card = L ^ k * L ^ k from square_card hb a]
      convert hcomp using 1
      ring
  have hint : Integrable (fun η => ‖boxPair β h X U η‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq (rotation_measurable hf hn' β h X R (fun _ => 1)
      (fun _ => 1)).1.aestronglyMeasurable).1 (rotation_memLp hf hn' β h X R (fun _ => 1) μ)
  have hC : C₀ ≤ 3 * C₀ + √(24 * C₀) + 1 := by linarith [Real.sqrt_nonneg (24 * C₀)]
  refine ⟨hint, hmBound.trans (mul_le_mul_of_nonneg_right hC hm0), ?_⟩
  intro Y' D hY' hD
  obtain ⟨hEi, hEb⟩ := cutoff_average hlocal RotationDivergence.proof SitePairBounds.proof hf hfl
    (by omega : 2 ≤ n) hb a β h hβ hh R hR μ Y' D hY' hD
  obtain ⟨hBi, hBb⟩ := boundary_average hf hn' β h X R χ μ Y' hY'
  refine ⟨hEi, hEb.trans ?_, hBi, hBb.trans ?_⟩
  · have hrhs : √(m * N (fun x => χ x ^ 2)) ≤ C₀ * M₀ := by
      have hprod := mul_le_mul hmBound hsqBound (integral_nonneg fun _ => sq_nonneg _)
        (mul_nonneg hC₀.le hm0)
      exact (Real.sqrt_le_sqrt hprod).trans_eq (Real.sqrt_mul_self (mul_nonneg hC₀.le hm0))
    have hc : 3 * C₀ ≤ 3 * C₀ + √(24 * C₀) + 1 := by linarith [Real.sqrt_nonneg (24 * C₀)]
    calc
      _ ≤ 3 * C₀ * M₀ := by linarith only [hrhs, hmBound]
      _ ≤ _ := mul_le_mul_of_nonneg_right hc hm0
  · have hprod := mul_le_mul_of_nonneg_left hstripBound hm
    refine (Real.sqrt_le_sqrt hprod).trans ?_
    have heq : m * (24 * C₀ * M₀ * h / (L : ℝ) ^ k) =
        (24 * C₀) * (m * M₀ * h / (L : ℝ) ^ k) := by ring
    rw [heq, Real.sqrt_mul (by positivity : 0 ≤ 24 * C₀)]
    exact mul_le_mul_of_nonneg_right
      (by linarith) (Real.sqrt_nonneg _)

end SigmaModel
