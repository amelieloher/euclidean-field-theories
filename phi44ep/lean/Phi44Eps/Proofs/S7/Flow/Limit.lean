module

public import Phi44Eps.Defs.S7.Shapes
public import Phi44Eps.Proofs.S7.Flow.PinnedSums
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Phi44Eps.Proofs.S7.Flow.Box
import Phi44Eps.Proofs.S7.Flow.Signs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The equation on `ℤ³`

Paper `paper/phi44eps.tex`, lines 1740–1744 (Step 3). For a path `t ↦ J t` of interaction kernels with the derivative `q t ≥ 0`, below a kernel `K` for which the norms of the cumulants are finite, every term of the
equation in a box is at most its value for the free state with the kernel `K`, and these values have a finite sum. So the integrated equation passes to the limit, first the functions `V` and then the right side are
continuous, and the equation holds on the whole interval.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.FlowEquations

/-! ### A limit of differentiable functions -/

private theorem hasDerivWithinAt_of_limit {F f : ℕ → ℝ → ℝ} {G h : ℝ → ℝ} {u v L : ℝ} (hF : ∀ k, ∀ t ∈ Set.Icc u v, HasDerivAt (F k) (f k t) t)
    (hfc : ∀ k, ContinuousOn (f k) (Set.Icc u v)) (hb : ∀ k, ∀ t ∈ Set.Icc u v, |f k t| ≤ L)
    (hFG : ∀ t ∈ Set.Icc u v, Tendsto (fun k => F k t) atTop (𝓝 (G t))) (hfh : ∀ t ∈ Set.Icc u v, Tendsto (fun k => f k t) atTop (𝓝 (h t)))
    (hc : ContinuousOn h (Set.Icc u v)) {t : ℝ} (ht : t ∈ Set.Icc u v) : HasDerivWithinAt G (h t) (Set.Icc u v) t := by
  have huv : u ≤ v := ht.1.trans ht.2
  have hu : u ∈ Set.Icc u v := ⟨le_rfl, huv⟩
  have hsub {s : ℝ} (hs : s ∈ Set.Icc u v) : Set.uIcc u s ⊆ Set.Icc u v := by
    rw [Set.uIcc_of_le hs.1]
    exact Set.Icc_subset_Icc le_rfl hs.2
  have hint {s : ℝ} (hs : s ∈ Set.Icc u v) : G s = G u + ∫ r in u..s, h r := by
    have h1 (k : ℕ) : F k s - F k u = ∫ r in u..s, f k r :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r hr => hF k r (hsub hs hr)) ((hfc k).mono (hsub hs)).intervalIntegrable).symm
    have h2 : Tendsto (fun k => ∫ r in u..s, f k r) atTop (𝓝 (∫ r in u..s, h r)) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => L) (Eventually.of_forall fun k => ?_) (Eventually.of_forall fun k => ?_)
        intervalIntegrable_const (ae_of_all _ fun r hr => hfh r (hsub hs (Set.uIoc_subset_uIcc hr)))
      · exact (((hfc k).mono (hsub hs)).intervalIntegrable (μ := volume)).def'.aestronglyMeasurable
      · exact ae_of_all _ fun r hr => hb k r (hsub hs (Set.uIoc_subset_uIcc hr))
    have h3 := tendsto_nhds_unique (((hFG s hs).sub (hFG u hu)).congr h1) h2
    linarith
  let H : ℝ → ℝ := Set.IccExtend huv ((Set.Icc u v).domRestrict h)
  have hH : Continuous H := (continuousOn_iff_continuous_domRestrict.1 hc).Icc_extend'
  have hHh {s : ℝ} (hs : s ∈ Set.Icc u v) : H s = h s := Set.IccExtend_of_mem huv _ hs
  have h4 : HasDerivAt (fun s => G u + ∫ r in u..s, H r) (H t) t := (hH.integral_hasStrictDerivAt u t).hasDerivAt.const_add (G u)
  rw [hHh ht] at h4
  refine h4.hasDerivWithinAt.congr_of_mem (fun s hs => ?_) ht
  rw [hint hs]
  exact congrArg _ (intervalIntegral.integral_congr fun r hr => (hHh (hsub hs hr)).symm)

private theorem continuousOn_of_limit {F f : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {u v L : ℝ} (hF : ∀ k, ∀ t ∈ Set.Icc u v, HasDerivAt (F k) (f k t) t)
    (hb : ∀ k, ∀ t ∈ Set.Icc u v, |f k t| ≤ L) (hFG : ∀ t ∈ Set.Icc u v, Tendsto (fun k => F k t) atTop (𝓝 (G t))) : ContinuousOn G (Set.Icc u v) := by
  refine (LipschitzOnWith.of_dist_le_mul (K := L.toNNReal) fun s hs t ht => ?_).continuousOn
  refine le_of_tendsto' ((hFG s hs).dist (hFG t ht)) fun k => ?_
  rw [dist_eq_norm, dist_eq_norm]
  refine (convex_Icc u v).norm_image_sub_le_of_norm_hasDerivWithin_le (fun r hr => (hF k r hr).hasDerivWithinAt) (fun r hr => ?_) ht hs
  exact (hb k r hr).trans (Real.le_coe_toNNReal L)

/-! ### The majorant -/

private theorem summable_mul_prod {f f' : Site → ℝ} (hf : Summable f) (hf' : Summable f') (h0 : ∀ a, 0 ≤ f a) (h0' : ∀ a, 0 ≤ f' a) :
    Summable fun p : Site × Site => f p.1 * f' p.2 := hf.mul_of_nonneg hf' h0 h0'

variable {ι : Type} [Fintype ι] [DecidableEq ι] {g : ℝ≥0∞} {b : ℝ}

/-- The signed cumulants of `μ` are nonnegative and at most those of `ν`. -/
private def Below (μ ν : Measure Field) : Prop :=
  ∀ (κ : Type) [Fintype κ] [DecidableEq κ], Even (Fintype.card κ) → 0 < Fintype.card κ → ∀ y : κ → Site, 0 ≤ signedCumulant μ y ∧ signedCumulant μ y ≤ signedCumulant ν y

private theorem pairs_le {μ ν : Measure Field} (h : Below μ ν) (h2 : Even (Fintype.card ι)) (x : ι → Site) (a c : Site) :
    0 ≤ insertionPairs μ x a c ∧ insertionPairs μ x a c ≤ insertionPairs ν x a c := by
  have h1 {B : Finset ι} (hB : B ∈ ({B | Odd #B} : Finset (Finset ι))) := h (Option B) (even_card_option (mem_filter.1 hB).2 (Fintype.card_coe B)) (by simp)
  have h3 {B : Finset ι} (hB : B ∈ ({B | Odd #B} : Finset (Finset ι))) :=
    h (Option (Bᶜ : Finset ι)) (even_card_option (odd_compl h2 (mem_filter.1 hB).2) (Fintype.card_coe _)) (by simp)
  exact ⟨sum_nonneg fun B hB => mul_nonneg (h1 hB _).1 (h3 hB _).1,
    sum_le_sum fun B hB => mul_le_mul (h1 hB _).2 (h3 hB _).2 (h3 hB _).1 ((h1 hB _).1.trans (h1 hB _).2)⟩

private theorem term_le {μ ν : Measure Field} (h : Below μ ν) (h2 : Even (Fintype.card ι)) (x : ι → Site) {q C : ℝ} (hq : 0 ≤ q) (hC : q ≤ C) (p : Site × Site) :
    ‖q * (insertionPairs μ x p.1 p.2 - signedCumulant μ (attachSite (attachSite x p.1) p.2))‖ ≤
      C * (insertionPairs ν x p.1 p.2 + signedCumulant ν (attachSite (attachSite x p.1) p.2)) := by
  obtain ⟨h3, h4⟩ := pairs_le h h2 x p.1 p.2
  obtain ⟨h5, h6⟩ := h _ (even_card_option₂ h2) (by simp) (attachSite (attachSite x p.1) p.2)
  rw [norm_mul, Real.norm_of_nonneg hq, Real.norm_eq_abs]
  refine mul_le_mul hC (abs_le.2 ⟨?_, ?_⟩) (abs_nonneg _) (hq.trans hC) <;> linarith

private theorem summable_of_norm {ν : Measure Field} {T : Type} {F : T → ι → Site} (hF : Function.Injective F) (i₀ : ι) {a : Site} (ha : ∀ t, F t i₀ = a) {m : ℕ}
    (hm : Fintype.card ι = m + 1) (hfin : cumulantNorm ν m ≠ ⊤) (h0 : ∀ y : ι → Site, 0 ≤ signedCumulant ν y) : Summable fun t => signedCumulant ν (F t) :=
  (ENNReal.summable_toReal (((tsum_comp_le hF i₀ ha hm).trans_lt hfin.lt_top).ne)).congr fun _ => ENNReal.toReal_ofReal (h0 _)

private theorem summable_majorant {ν : Measure Field} (h : Below ν ν) (hfin : ∀ m, Odd m → cumulantNorm ν m ≠ ⊤) (h2 : Even (Fintype.card ι))
    (h0 : 0 < Fintype.card ι) (x : ι → Site) (C : ℝ) :
    Summable fun p : Site × Site => C * (insertionPairs ν x p.1 p.2 + signedCumulant ν (attachSite (attachSite x p.1) p.2)) := by
  have hone (B : Finset ι) (hB : Odd #B) : Summable (fun a : Site => signedCumulant ν (attachSite (fun i : B => x i) a)) ∧
      ∀ a : Site, 0 ≤ signedCumulant ν (attachSite (fun i : B => x i) a) := by
    have h1 := h (Option B) (even_card_option hB (Fintype.card_coe B)) (by simp)
    obtain ⟨i, hi⟩ := card_pos.1 hB.pos
    refine ⟨summable_of_norm (fun a c hac => congrFun hac none) (some ⟨i, hi⟩) (a := x i) (fun _ => rfl) (by simp) (hfin _ hB) fun y => (h1 y).1, fun a => (h1 _).1⟩
  refine Summable.mul_left C (Summable.add ?_ ?_)
  · unfold insertionPairs
    refine summable_sum fun B hB => ?_
    have hB' := (mem_filter.1 hB).2
    obtain ⟨h3, h4⟩ := hone B hB'
    obtain ⟨h5, h6⟩ := hone Bᶜ (odd_compl h2 hB')
    have h7 := summable_mul_prod h3 h5 h4 h6
    exact h7
  · obtain ⟨i⟩ := Fintype.card_pos_iff.1 h0
    let F : Site × Site → Option (Option ι) → Site := fun p => attachSite (attachSite x p.1) p.2
    have hF : Function.Injective F := fun p p' hp => Prod.ext (congrFun hp (some none)) (congrFun hp none)
    have h3 (y : Option (Option ι) → Site) : 0 ≤ signedCumulant ν y := (h _ (even_card_option₂ h2) (by simp) y).1
    have hm : Fintype.card (Option (Option ι)) = Fintype.card ι + 1 + 1 := by rw [Fintype.card_option, Fintype.card_option]
    exact summable_of_norm hF (some (some i)) (a := x i) (fun _ => rfl) hm (hfin _ h2.add_one) h3

/-! ### The equation -/

/-- **The equation on `ℤ³`** (Step 3, line 1740). -/
theorem free_hasDerivWithinAt (hgb : IsFerroParam g b) {J q : ℝ → Site → ℝ} {K : Site → ℝ} {u v C : ℝ} (hJ : ∀ t ∈ Set.Icc u v, IsInteractionKernel (J t))
    (hd : ∀ t ∈ Set.Icc u v, ∀ z, HasDerivAt (fun t => J t z) (q t z) t) (hq : ∀ t ∈ Set.Icc u v, ∀ z, 0 ≤ q t z) (hqC : ∀ t ∈ Set.Icc u v, ∀ z, q t z ≤ C)
    (hqc : ∀ z, ContinuousOn (fun t => q t z) (Set.Icc u v)) (hK : IsInteractionKernel K) (hle : ∀ t ∈ Set.Icc u v, ∀ z, J t z ≤ K z)
    (hfin : ∀ m, Odd m → cumulantNorm (freeState g b K 0) m ≠ ⊤) (h2 : Even (Fintype.card ι)) (h0 : 0 < Fintype.card ι) (x : ι → Site)
    {t : ℝ} (ht : t ∈ Set.Icc u v) :
    HasDerivWithinAt (fun t => signedCumulant (freeState g b (J t) 0) x) (insertionDeriv (fun a c => q t (a - c)) (freeState g b (J t) 0) x) (Set.Icc u v) t := by
  set ν := freeState g b K 0
  have hν : Below ν ν := fun κ _ _ h2 h0 y => ⟨free_nonneg hgb hK h2 h0 y, le_rfl⟩
  have hbox (k : ℕ) {t : ℝ} (ht : t ∈ Set.Icc u v) : Below (boxLaw g b (J t) (box k) 0) ν := fun κ _ _ h2 h0 y =>
    ⟨box_nonneg hgb (hJ t ht) _ h2 h0 y, box_le_free hgb (hJ t ht) hK (hle t ht) _ h2 h0 y⟩
  have hfree {t : ℝ} (ht : t ∈ Set.Icc u v) : Below (freeState g b (J t) 0) ν := fun κ _ _ h2 h0 y =>
    ⟨free_nonneg hgb (hJ t ht) h2 h0 y, free_mono hgb (hJ t ht) hK (hle t ht) h2 h0 y⟩
  -- the derivatives in the boxes are bounded
  have hbound {κ : Type} [Fintype κ] [DecidableEq κ] (h2 : Even (Fintype.card κ)) (h0 : 0 < Fintype.card κ) (y : κ → Site) (k : ℕ) (t : ℝ) (ht : t ∈ Set.Icc u v) :
      |insertionDeriv (fun a c => q t (a - c)) (boxLaw g b (J t) (box k) 0) y| ≤
        1 / 2 * ∑' p : Site × Site, C * (insertionPairs ν y p.1 p.2 + signedCumulant ν (attachSite (attachSite y p.1) p.2)) := by
    rw [insertionDeriv, abs_mul, abs_of_pos one_half_pos]
    exact mul_le_mul_of_nonneg_left (tsum_of_norm_bounded (summable_majorant hν hfin h2 h0 y C).hasSum fun p => term_le (hbox k ht) h2 y (hq t ht _) (hqC t ht _) p)
      one_half_pos.le
  have hder {κ : Type} [Fintype κ] [DecidableEq κ] (h2 : Even (Fintype.card κ)) (h0 : 0 < Fintype.card κ) (y : κ → Site) (k : ℕ) (t : ℝ) (ht : t ∈ Set.Icc u v) :=
    box_hasDerivAt hgb (hd t ht) (box k) h2 h0 y
  -- the functions `V` are continuous
  have hcont {κ : Type} [Fintype κ] [DecidableEq κ] (h2 : Even (Fintype.card κ)) (h0 : 0 < Fintype.card κ) (y : κ → Site) :
      ContinuousOn (fun t => signedCumulant (freeState g b (J t) 0) y) (Set.Icc u v) :=
    continuousOn_of_limit (hder h2 h0 y) (hbound h2 h0 y) fun t ht => tendsto_box hgb (hJ t ht) y
  -- a right side is continuous if the functions `V` are
  have hright {μ : ℝ → Measure Field} (hμ : ∀ t ∈ Set.Icc u v, Below (μ t) ν)
      (hc : ∀ (κ : Type) [Fintype κ] [DecidableEq κ], Even (Fintype.card κ) → 0 < Fintype.card κ → ∀ y : κ → Site,
        ContinuousOn (fun t => signedCumulant (μ t) y) (Set.Icc u v)) :
      ContinuousOn (fun t => insertionDeriv (fun a c => q t (a - c)) (μ t) x) (Set.Icc u v) := by
    refine continuousOn_const.mul (continuousOn_tsum (fun p => (hqc _).mul (ContinuousOn.sub ?_ ?_)) (summable_majorant hν hfin h2 h0 x C) fun p t ht =>
      term_le (hμ t ht) h2 x (hq t ht _) (hqC t ht _) p)
    · refine continuousOn_finsetSum _ fun B hB => ContinuousOn.mul ?_ ?_
      · exact hc _ (even_card_option (mem_filter.1 hB).2 (Fintype.card_coe B)) (by simp) _
      · exact hc _ (even_card_option (odd_compl h2 (mem_filter.1 hB).2) (Fintype.card_coe _)) (by simp) _
    · exact hc _ (even_card_option₂ h2) (by simp) _
  refine hasDerivWithinAt_of_limit (hder h2 h0 x) (fun k => hright (fun t ht => hbox k ht) fun κ _ _ h2 h0 y t ht => ?_) (hbound h2 h0 x)
    (fun t ht => tendsto_box hgb (hJ t ht) x) (fun t ht => ?_) (hright (fun t ht => hfree ht) fun κ _ _ h2 h0 y => hcont h2 h0 y) ht
  · exact (hder h2 h0 y k t ht).continuousAt.continuousWithinAt
  · refine (tendsto_tsum_of_dominated_convergence (summable_majorant hν hfin h2 h0 x C) (fun p => ?_)
      (Eventually.of_forall fun k p => term_le (hbox k ht) h2 x (hq t ht _) (hqC t ht _) p)).const_mul _
    exact ((tendsto_finsetSum _ fun B _ => (tendsto_box hgb (hJ t ht) _).mul (tendsto_box hgb (hJ t ht) _)).sub (tendsto_box hgb (hJ t ht) _)).const_mul _

end Phi44Eps.Proofs.FlowEquations
