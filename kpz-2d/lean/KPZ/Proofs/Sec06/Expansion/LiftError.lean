module

public import KPZ.Defs.TrialOperators
import KPZ.Proofs.Sec06.Expansion.ForwardHeat
import KPZ.Proofs.Foundations.TorusMeasures.FreeTransfer
import KPZ.Proofs.Sec06.Analysis.HeatRatio
import KPZ.Proofs.Sec06.Contraction.Heat
import KPZ.Proofs.Sec05.Free.Heat
import KPZ.Proofs.Sec08.Resolvent.HeatPeriodization
import KPZ.Proofs.Sec08.Resolvent.HeatKernel
import KPZ.Proofs.Sanity

/-! Error from replacing a torus backward row by the planar row of its
central lift, using Sections 6.2 and 6.3. -/

open MeasureTheory Set KPZ.Foundations.Value
open scoped ENNReal

namespace KPZ.Expansion

open Foundations

private theorem periodic_top {E : Type*} {n : ℕ} (f : (Fin n → Plane) → E) :
    IsPeriodicTest ⊤ f := by
  intro β hb X
  have he : β = 0 := funext fun i => by
    change β i = 0
    simpa only [lattice_top, Set.mem_singleton_iff] using hb i
  rw [he, add_zero]

private theorem ratio_nonneg_le_one {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    {t : ℝ} (ht : 0 < t) (z : Plane) :
    0 ≤ heatKernel t z / periodize l (heatKernel t) z ∧
      heatKernel t z / periodize l (heatKernel t) z ≤ 1 := by
  let hL := (ENNReal.toReal_pos (zero_lt_one.trans_le hl).ne' hlt.ne).ne'
  have hp := freeHeat_periodized_pos hL ht z
  refine ⟨div_nonneg (resolvent_heatKernel_nonneg ht.le _) hp.le, (div_le_one₀ hp).mpr ?_⟩
  let b₀ : lattice l := ⟨0, by exact ⟨0, by ext i; simp⟩⟩
  have hh := (freeHeat_summable hL ht z).le_tsum b₀
    (fun b _ => resolvent_heatKernel_nonneg ht.le (z - (b : Plane)))
  simpa only [b₀, Subtype.coe_mk, sub_zero, periodize] using hh

private theorem singleLiftError :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {l : ℝ≥0∞} (_hl : 1 ≤ l) (_hlt : l < ⊤)
      {t : ℝ} (_ht : 0 < t) (_hscale : Real.sqrt t ≤ l.toReal)
      {z : Plane} (_hz : ‖z‖ ≤ l.toReal/4),
      1 - heatKernel t z / periodize l (heatKernel t) z ≤
        C * Real.exp (-c * l.toReal ^ 2 / t) := by
  obtain ⟨c,C,hc,hC,h⟩ := periodisedHeatRatio_partComparison
  refine ⟨c,C,hc,hC,?_⟩
  intro l hl hlt t ht hscale z hz
  let a := Real.sqrt t
  let L := l / ENNReal.ofReal a
  let x : Plane := a⁻¹ • z
  have ha : 0 < a := Real.sqrt_pos.mpr ht
  have ha₂ : a ^ 2 = t := Real.sq_sqrt ht.le
  have hl' : 1 ≤ L := by
    change 1 ≤ l / _
    rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr ha).ne')
      (Or.inl ENNReal.ofReal_ne_top), one_mul, ← ENNReal.ofReal_toReal hlt.ne]
    exact ENNReal.ofReal_le_ofReal hscale
  have hlt' : L < ⊤ := ENNReal.div_lt_top hlt.ne (ENNReal.ofReal_pos.mpr ha).ne'
  have hL : L.toReal = l.toReal / a := by
    simp only [L, ENNReal.toReal_div, ENNReal.toReal_ofReal ha.le]
  have hx : ‖x‖ ≤ L.toReal / 4 := by
    rw [show ‖x‖ = ‖a⁻¹ • z‖ from rfl, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le), hL]
    rw [show l.toReal / a / 4 = a⁻¹ * (l.toReal/4) by ring]
    exact mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr ha.le)
  let f : Plane → ℝ := ({x} : Set Plane).indicator (fun _ => 1)
  have hf : Measurable f := measurable_const.indicator (measurableSet_singleton x)
  have hb (y : Plane) : |f y| ≤ 1 := by
    by_cases h : y ∈ ({x} : Set Plane)
    · rw [show f y = 1 from indicator_of_mem h _, abs_one]
    · rw [show f y = 0 from indicator_of_notMem h _, abs_zero]
      exact zero_le_one
  have hcomp := (h L hl' hlt' 1 ⟨le_rfl, by norm_num⟩ 1 zero_le_one f hf hb).2 x hx
  have hn : periodize L (fun y => heatKernel 1 y * f y) x = heatKernel 1 x := by
    let b₀ : lattice L := ⟨0, by exact ⟨0, by ext i; simp⟩⟩
    unfold periodize
    rw [tsum_eq_single b₀]
    · simp only [b₀, sub_zero, f, mem_singleton_iff, indicator_of_mem, mul_one]
    · intro b hne
      have hh : x - (b : Plane) ∉ ({x} : Set Plane) := by
        intro hmem
        apply hne
        apply Subtype.ext
        change (b : Plane) = 0
        exact sub_eq_self.mp (mem_singleton_iff.mp hmem)
      simp only [f, indicator_of_notMem hh, mul_zero]
  have hratio : heatKernel t z / periodize l (heatKernel t) z =
      heatKernel 1 x / periodize L (heatKernel 1) x := by
    have hz' : a • x = z := by dsimp only [x]; rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
    rw [← hz', Contraction.heat_rescale ha ht, Contraction.periodized_heat_rescale l ha ht,
      ha₂, div_self ht.ne', mul_div_mul_left _ _ (inv_ne_zero ht.ne')]
  have hfx : f x = 1 := indicator_of_mem (mem_singleton x) _
  dsimp only at hcomp
  rw [hn, hfx, ← hratio, hL, div_pow, ha₂, ← mul_div_assoc] at hcomp
  exact (le_abs_self _).trans (by
    rw [abs_sub_comm]
    simpa only [mul_one] using hcomp)

private theorem one_sub_prod {ι : Type*} (S : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i ∧ w i ≤ 1) :
    1 - (∏ i ∈ S, w i) ≤ ∑ i ∈ S, (1 - w i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Finset.sum_empty, sub_self, le_refl]
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    have hW := hw j (Finset.mem_insert_self _ _)
    have hWL (i : ι) (hi : i ∈ S) := hw i (Finset.mem_insert_of_mem hi)
    have hp : ∏ i ∈ S, w i ≤ 1 :=
      Finset.prod_le_one₀ (fun i hi => (hWL i hi).1) (fun i hi => (hWL i hi).2)
    calc
      _ = (1 - w j) + w j * (1 - ∏ i ∈ S, w i) := by ring
      _ ≤ _ := add_le_add_right ((mul_le_of_le_one_left (sub_nonneg.mpr hp) hW.2).trans
        (ih hWL)) _

/-- On the central window the error in using the planar backward row of the
endpoint is dominated by the Gaussian weight of the noncentral lifts. -/
public theorem freeTransfer_central_error :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {l : ℝ≥0∞} (_hl : 1 ≤ l) (_hlt : l < ⊤)
      {r t : ℝ} (_hr : 0 < r) (_hrt : r ≤ t) (_hscale : Real.sqrt t ≤ l.toReal)
      {n : ℕ} {f : (Fin n → Plane) → ℝ}, Measurable f → IsPeriodicTest l f →
      (∀ X, |f X| ≤ 1) → ∀ Z : Fin n → Plane, (∀ i, ‖Z i‖ ≤ l.toReal/4) →
      |freeTransfer l r t f Z - freeTransfer ⊤ r t f Z| ≤
        2 * n * C * Real.exp (-c * l.toReal ^ 2 / t) := by
  obtain ⟨c,C,hc,hC,hLift⟩ := singleLiftError
  refine ⟨c,C,hc,hC,?_⟩
  intro l hl hlt r t hr hrt hscale n f hf hp hb Z hZ
  classical
  let w (β : Fin n → lattice l) := ∏ i, heatKernel t (Z i + β i) / periodize l (heatKernel t) (Z i)
  let g (β : Fin n → lattice l) := freeTransfer ⊤ r t f (fun i => Z i + β i)
  let G := freeTransfer ⊤ r t f Z
  let b₀ : Fin n → lattice l := fun _ => ⟨0, by exact ⟨0, by ext i; simp⟩⟩
  have hzero : g b₀ = G := by simp only [g, b₀, add_zero, G]
  have ht := hr.trans_le hrt
  have hpos : 0 < l := zero_lt_one.trans_le hl
  have hs := heatLiftWeights_sum hpos hlt ht Z
  change HasSum w 1 at hs
  have hw (β : Fin n → lattice l) : 0 ≤ w β := by
    apply Finset.prod_nonneg
    intro i _
    exact div_nonneg (resolvent_heatKernel_nonneg ht.le _) (freeHeat_periodized_pos
      (ENNReal.toReal_pos hpos.ne' hlt.ne).ne' ht _).le
  have hg (β) : |g β| ≤ 1 :=
    (freePositionTransfer ⊤ le_top n r r t hr le_rfl hrt f hf (periodic_top f) hb).1 _
  have hhL := (freePositionTransfer l hl n r r t hr le_rfl hrt f hf hp hb).2.2.2.2.2.2 hlt Z
  change Summable (fun β => w β * g β) ∧ freeTransfer l r t f Z = ∑' β, w β * g β at hhL
  obtain ⟨hsg,he⟩ := hhL
  change freeTransfer l r t f Z = ∑' β, w β * g β at he
  let bad (β : Fin n → lattice l) : ℝ := if β = b₀ then 0 else 2 * w β
  have hsingle : Summable (Pi.single b₀ (2 * w b₀)) := by
    refine Summable.of_nonneg_of_le ?_ ?_ (hs.summable.mul_left (2 : ℝ))
    · intro β
      by_cases h : β = b₀
      · subst β; rw [Pi.single_eq_same]; exact mul_nonneg (by norm_num) (hw b₀)
      · rw [Pi.single_eq_of_ne h]
    · intro β
      by_cases h : β = b₀
      · subst β; rw [Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne h]
        exact mul_nonneg (by norm_num) (hw β)
  have hbad : Summable bad := by
    have hh := (hs.summable.mul_left (2 : ℝ)).sub hsingle
    apply hh.congr
    intro β
    by_cases hb₀ : β = b₀
    · subst β
      simp only [bad, ite_true, Pi.single_eq_same, sub_self]
    · simp only [bad, ite_eq_right hb₀, Pi.single_eq_of_ne hb₀, sub_zero]
  have hbad_sum : (∑' β, bad β) = 2 * (1 - w b₀) := by
    have heq : bad = (fun β => 2 * w β) - Pi.single b₀ (2 * w b₀) := by
      funext β
      by_cases hh : β = b₀
      · subst β; simp only [bad, ite_true, Pi.sub_apply, Pi.single_eq_same, sub_self]
      · simp only [bad, ite_eq_right hh, Pi.sub_apply, Pi.single_eq_of_ne hh, sub_zero]
    rw [heq]
    simp only [Pi.sub_apply]
    rw [(hs.summable.mul_left (2 : ℝ)).tsum_sub hsingle,
      tsum_mul_left, hs.tsum_eq]
    have hsum : (∑' β, Pi.single b₀ (2 * w b₀) β) = 2 * w b₀ := by
      rw [tsum_eq_single b₀, Pi.single_eq_same]
      exact fun _ h => Pi.single_eq_of_ne h _
    rw [hsum, mul_sub]
  have hh : Summable (fun β => w β * (g β - G)) := by
    simpa only [Pi.sub_apply, mul_sub] using hsg.sub (hs.summable.mul_right G)
  have heq : (∑' β, w β * (g β - G)) = freeTransfer l r t f Z - G := by
    simp_rw [mul_sub]
    rw [hsg.tsum_sub (hs.summable.mul_right G), ← he, tsum_mul_right, hs.tsum_eq, one_mul]
  have hdom (β) : |w β * (g β - G)| ≤ bad β := by
    by_cases hb₀ : β = b₀
    · subst β
      simp only [hzero, sub_self, mul_zero, abs_zero, bad, ite_true, le_refl]
    · have hG : |G| ≤ 1 := hzero ▸ hg b₀
      rw [abs_mul, abs_of_nonneg (hw β), show bad β = 2 * w β from ite_eq_right hb₀, mul_comm 2]
      exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
        ((add_le_add (hg β) hG).trans_eq (by norm_num))) (hw β)
  rw [← heq, ← Real.norm_eq_abs]
  have hdom' (β) : ‖w β * (g β - G)‖ ≤ bad β := by
    simpa only [Real.norm_eq_abs] using hdom β
  have hn := Summable.of_nonneg_of_le (fun β => norm_nonneg (w β * (g β - G))) hdom' hbad
  refine (norm_tsum_le_tsum_norm hn).trans ((Summable.tsum_le_tsum hdom' hn hbad).trans ?_)
  rw [hbad_sum]
  have hw0 : w b₀ = ∏ i, heatKernel t (Z i) / periodize l (heatKernel t) (Z i) := by
    simp only [w, b₀, add_zero]
  rw [hw0]
  have hprod := one_sub_prod Finset.univ
    (fun i => heatKernel t (Z i) / periodize l (heatKernel t) (Z i))
    (fun i _ => ratio_nonneg_le_one hl hlt ht (Z i))
  have hsum : (∑ i : Fin n, (1 - heatKernel t (Z i) / periodize l (heatKernel t) (Z i))) ≤
      ∑ _ : Fin n, C * Real.exp (-c * l.toReal ^ 2 / t) :=
    Finset.sum_le_sum fun i _ => hLift hl hlt ht hscale (hZ i)
  refine (mul_le_mul_of_nonneg_left (hprod.trans hsum) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end KPZ.Expansion
