module

public import Phi44Eps.Proofs.S7.Start.Leading
public import Phi44Eps.Defs.S5.Volume
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S5.FreeInequalities.Passage
import Phi44Eps.Proofs.S5.FreeLaws.Increase
import Phi44Eps.Proofs.S5.Sources.Decay
import Phi44Eps.Proofs.S5.Sources.Pair
import Phi44Eps.Proofs.S5.Sources.Test
import Phi44Eps.Proofs.S7.Series.Trees
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# From finite sets to the lattice

Paper `paper/phi44eps.tex`, line 1988 ("Let `t = 1` and `Λ ↑ ℤ³`"). A bound in the weighted norm that holds in all finite sets passes to the limit as a bound of the sum over the families with first point `0`. The trees of the free
laws in finite sets converge to those of the free state, whose two-point function `G` has an exponential moment.
-/

@[expose] public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.FixedLength

/-- The distance of the sites of a finite set. -/
noncomputable def boxDist (Λ : Finset Site) (x y : Λ) : ℝ := siteNorm (x.1 - y.1)

theorem isDist_boxDist (Λ : Finset Site) : IsDist (boxDist Λ) where
  self x := by simp only [boxDist, sub_self, FiniteSet.siteNorm_zero]
  symm x y := Sources.siteNorm_sub_comm _ _
  triangle x y z := by
    have h := Sources.siteNorm_add_le (x.1 - y.1) (y.1 - z.1)
    rwa [sub_add_sub_cancel] at h

/-- `∑_w ∏_i G(x_i - w)`. -/
noncomputable def starInf {m : ℕ} (G : Site → ℝ) (x : Fin m → Site) : ℝ := ∑' w : Site, ∏ i, G (x i - w)

/-- `∑_{a,b} G(b - a) ∏_{i ∈ B} G(x_i - a) ∏_{i ∉ B} G(x_i - b)`. -/
noncomputable def pairInf {m : ℕ} (G : Site → ℝ) (B : Finset (Fin m)) (x : Fin m → Site) : ℝ :=
  ∑' p : Site × Site, G (p.2 - p.1) * ∏ i, G (x i - if i ∈ B then p.1 else p.2)

/-- **The passage to the lattice.** -/
theorem tsum_pinned_le_of_box {m : ℕ} (hm : 1 ≤ m) {c C : ℝ} (hc : 0 ≤ c) {F : Finset Site → (Fin m → Site) → ℝ} {Flim : (Fin m → Site) → ℝ}
    (h : ∀ Λ : Finset Site, PinBound (boxDist Λ) c (fun y : Fin m → Λ => F Λ fun i => (y i : Site)) C)
    (hlim : ∀ x : PinnedFamily Site m, Tendsto (fun Λ => F Λ x.1) atTop (𝓝 (Flim x.1))) :
    ∑' x : PinnedFamily Site m, ENNReal.ofReal (|Flim x.1| * Real.exp (c * familyNorm x.1)) ≤ ENNReal.ofReal C := by
  classical
  let i₀ : Fin m := ⟨0, hm⟩
  have : Nonempty (Fin m) := ⟨i₀⟩
  refine ENNReal.summable.tsum_le_of_sum_le fun s => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => by positivity]
  refine ENNReal.ofReal_le_ofReal ?_
  refine le_of_tendsto (tendsto_finsetSum s fun x _ => ((hlim x).abs.mul_const (Real.exp (c * familyNorm x.1)))) ?_
  have h1 : ∀ᶠ Λ : Finset Site in atTop, ∀ x ∈ s, ∀ i, x.1 i ∈ Λ := (eventually_all_finset s).2 fun x _ => FreeInequalities.eventually_mem x.1
  filter_upwards [h1, eventually_ge_atTop {0}] with Λ hΛ h0
  have h0 : (0 : Site) ∈ Λ := h0 (mem_singleton_self 0)
  obtain ⟨r, hr⟩ := FreeInequalities.exists_retract h0
  let φ (x : PinnedFamily Site m) : Fin m → Λ := fun i => r (x.1 i)
  have hφ {x : PinnedFamily Site m} (hx : x ∈ s) (i : Fin m) : (φ x i : Site) = x.1 i := hr _ (hΛ x hx i)
  let f (y : Fin m → Λ) : ℝ := if y i₀ = ⟨0, h0⟩ then |F Λ fun i => (y i : Site)| * Real.exp (c * diam (boxDist Λ) y) else 0
  have hf (y : Fin m → Λ) : 0 ≤ f y := by simp only [f]; split_ifs <;> positivity
  calc _ ≤ ∑ x ∈ s, f (φ x) := by
        refine sum_le_sum fun x hx => ?_
        have h2 : φ x i₀ = ⟨0, h0⟩ := Subtype.ext ((hφ hx i₀).trans (x.2 i₀ rfl))
        have h3 : (fun i => (φ x i : Site)) = x.1 := funext (hφ hx)
        simp only [f, h2, ite_true, h3]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (ciSup_le fun i => ?_) hc)) (abs_nonneg _)
        have h4 := le_diam (boxDist Λ) (φ x) i i₀
        rwa [boxDist, hφ hx, hφ hx, x.2 i₀ rfl, sub_zero] at h4
    _ = ∑ y ∈ s.image φ, f y := by
        rw [sum_image]
        intro x hx x' hx' he
        refine Subtype.ext (funext fun i => ?_)
        rw [← hφ hx i, ← hφ hx' i, he]
    _ ≤ ∑ y, f y := sum_le_univ_sum_of_nonneg hf
    _ ≤ C := h Λ i₀ ⟨0, h0⟩

section FreeState

variable {g : ℝ≥0∞} {b : ℝ} {K : Site → ℝ}

theorem pairMoment_free (hgb : IsFerroParam g b) (hK : IsInteractionKernel K) (x w : Site) :
    pairMoment (freeState g b K 0) x w = twoPoint (freeState g b K 0) (x - w) := by
  rw [pairMoment_comm, Sources.pairMoment_freeState_eq hgb hK]

theorem pairMoment_box_coe (g : ℝ≥0∞) (b : ℝ) (K : Site → ℝ) {Λ : Finset Site} (x y : Λ) :
    pairMoment (boxLaw g b K Λ 0) x y = pairMoment (ferroLaw g b (kernelMatrix K Λ) 0) x y := by
  have h := FreeLaws.spinMoment_boxLaw_coe g b K univ ![x, y]
  rw [spinMoment_pair, spinMoment_pair] at h
  exact h

private theorem box_le (hgb : IsFerroParam g b) (hK : IsInteractionKernel K) (Λ : Finset Site) (x w : Site) :
    0 ≤ pairMoment (boxLaw g b K Λ 0) x w ∧ pairMoment (boxLaw g b K Λ 0) x w ≤ twoPoint (freeState g b K 0) (x - w) :=
  ⟨Sources.pairMoment_boxLaw_nonneg hgb hK Λ x w, (FreeInequalities.pairMoment_boxLaw_le hgb hK Λ x w).trans_eq (pairMoment_free hgb hK x w)⟩

theorem twoPoint_nonneg (hgb : IsFerroParam g b) (hK : IsInteractionKernel K) (z : Site) : 0 ≤ twoPoint (freeState g b K 0) z :=
  Sources.pairMoment_freeState_nonneg hgb hK 0 z

variable {c C₁ : ℝ}

/-- The two-point functions of the free laws in finite sets are bounded in the weighted norm. -/
theorem kerBound_box (hgb : IsFerroParam g b) (hK : IsInteractionKernel K)
    (h₁ : ∑' z, ENNReal.ofReal (twoPoint (freeState g b K 0) z * Real.exp (c * siteNorm z)) ≤ ENNReal.ofReal C₁) (hC₁ : 0 ≤ C₁) (Λ : Finset Site) :
    KerBound (boxDist Λ) c (pairMoment (ferroLaw g b (kernelMatrix K Λ) 0)) C₁ := by
  have key (o : Λ) : ∑ y : Λ, |pairMoment (ferroLaw g b (kernelMatrix K Λ) 0) y o| * Real.exp (c * boxDist Λ y o) ≤ C₁ := by
    rw [← ENNReal.ofReal_le_ofReal_iff hC₁, ENNReal.ofReal_sum_of_nonneg fun y _ => by positivity]
    refine le_trans ?_ h₁
    have hinj : Function.Injective fun y : Λ => (y : Site) - o := fun y y' h => Subtype.ext (sub_left_injective h)
    refine le_trans (sum_le_sum fun y _ => ?_) ((ENNReal.sum_le_tsum (univ : Finset Λ)).trans (ENNReal.tsum_comp_le_tsum_of_injective hinj
      fun z => ENNReal.ofReal (twoPoint (freeState g b K 0) z * Real.exp (c * siteNorm z))))
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    rw [← pairMoment_box_coe]
    obtain ⟨h0, h1⟩ := box_le hgb hK Λ (y : Site) o
    rwa [abs_of_nonneg h0]
  refine ⟨fun x => ?_, key⟩
  have h := key x
  simpa only [pairMoment_comm _ x, (isDist_boxDist Λ).symm x] using h

private theorem summable_weight (hgb : IsFerroParam g b) (hK : IsInteractionKernel K)
    (h₁ : ∑' z, ENNReal.ofReal (twoPoint (freeState g b K 0) z * Real.exp (c * siteNorm z)) ≤ ENNReal.ofReal C₁) :
    Summable fun z => twoPoint (freeState g b K 0) z * Real.exp (c * siteNorm z) :=
  (ENNReal.summable_toReal (h₁.trans_lt ENNReal.ofReal_lt_top).ne).congr fun z =>
    ENNReal.toReal_ofReal (mul_nonneg (twoPoint_nonneg hgb hK z) (Real.exp_pos _).le)

/-! ### One vertex -/

/-- The star of the free law in `Λ`, with sites in `ℤ³`. -/
noncomputable def boxStar {m : ℕ} (g : ℝ≥0∞) (b : ℝ) (K : Site → ℝ) (Λ : Finset Site) (x : Fin m → Site) : ℝ := ∑' w : Site, ∏ i, pairMoment (boxLaw g b K Λ 0) (x i) w

theorem boxStar_coe {m : ℕ} (hm : 1 ≤ m) (g : ℝ≥0∞) (b : ℝ) (K : Site → ℝ) (Λ : Finset Site) (y : Fin m → Λ) :
    boxStar g b K Λ (fun i => (y i : Site)) = star (pairMoment (ferroLaw g b (kernelMatrix K Λ) 0)) y := by
  rw [boxStar, tsum_eq_sum (s := Λ), ← sum_coe_sort Λ]
  · refine sum_congr rfl fun w _ => prod_congr rfl fun i _ => pairMoment_box_coe g b K _ _
  · exact fun w hw => prod_eq_zero (mem_univ ⟨0, hm⟩) (Sources.pairMoment_boxLaw_of_notMem g b K (.inr hw))

theorem tendsto_boxStar (hgb : IsFerroParam g b) (hK : IsInteractionKernel K) (hc : 0 ≤ c)
    (h₁ : ∑' z, ENNReal.ofReal (twoPoint (freeState g b K 0) z * Real.exp (c * siteNorm z)) ≤ ENNReal.ofReal C₁) {m : ℕ} (hm : 1 ≤ m) (x : PinnedFamily Site m) :
    Tendsto (fun Λ => boxStar g b K Λ x.1) atTop (𝓝 (starInf (twoPoint (freeState g b K 0)) x.1)) := by
  have hs := FlowSeries.summable_star hm hc (f := fun _ => twoPoint (freeState g b K 0)) fun _ => summable_weight hgb hK h₁
  have hs1 := (hs.comp_injective (i := fun w : Site => (x, w)) fun w w' h => (Prod.mk.inj h).2).mul_right (Real.exp (c / 2 * familyNorm x.1))⁻¹
  simp only [Function.comp_def, mul_inv_cancel_right₀ (Real.exp_pos _).ne'] at hs1
  refine tendsto_tsum_of_dominated_convergence hs1 (fun w => tendsto_finsetProd _ fun i _ => ?_) (.of_forall fun Λ w => ?_)
  · rw [← pairMoment_free hgb hK]
    exact FreeInequalities.tendsto_pairMoment hgb hK _ _
  · rw [Real.norm_of_nonneg (prod_nonneg fun i _ => (box_le hgb hK Λ _ _).1)]
    exact prod_le_prod₀ (fun i _ => (box_le hgb hK Λ _ _).1) fun i _ => (box_le hgb hK Λ _ _).2

/-! ### Two vertices -/

/-- The tree with two vertices of the free law in `Λ`, with sites in `ℤ³`. -/
noncomputable def boxPair {m : ℕ} (g : ℝ≥0∞) (b : ℝ) (K : Site → ℝ) (B : Finset (Fin m)) (Λ : Finset Site) (x : Fin m → Site) : ℝ :=
  ∑' p : Site × Site, pairMoment (boxLaw g b K Λ 0) p.1 p.2 * ∏ i, pairMoment (boxLaw g b K Λ 0) (x i) (if i ∈ B then p.1 else p.2)

theorem boxPair_coe {m : ℕ} (g : ℝ≥0∞) (b : ℝ) (K : Site → ℝ) (B : Finset (Fin m)) (Λ : Finset Site) (y : Fin m → Λ) :
    boxPair g b K B Λ (fun i => (y i : Site)) = pairTree (pairMoment (ferroLaw g b (kernelMatrix K Λ) 0)) B y := by
  rw [boxPair, tsum_eq_sum (s := Λ ×ˢ Λ), sum_product, ← sum_coe_sort Λ]
  · refine sum_congr rfl fun a _ => ?_
    rw [← sum_coe_sort Λ]
    refine sum_congr rfl fun d _ => ?_
    rw [pairMoment_box_coe, prodG]
    congr 1
    refine prod_congr rfl fun i _ => ?_
    rw [← pairMoment_box_coe, twoPoints]
    split_ifs <;> rfl
  · intro p hp
    rw [mem_product, not_and_or] at hp
    rw [Sources.pairMoment_boxLaw_of_notMem g b K hp, zero_mul]

theorem tendsto_boxPair (hgb : IsFerroParam g b) (hK : IsInteractionKernel K) (hc : 0 ≤ c)
    (h₁ : ∑' z, ENNReal.ofReal (twoPoint (freeState g b K 0) z * Real.exp (c * siteNorm z)) ≤ ENNReal.ofReal C₁) {m : ℕ} (hm : 1 ≤ m) (B : Finset (Fin m))
    (x : PinnedFamily Site m) : Tendsto (fun Λ => boxPair g b K B Λ x.1) atTop (𝓝 (pairInf (twoPoint (freeState g b K 0)) B x.1)) := by
  have hs := FlowSeries.summable_pair hm hc B (f := fun _ => twoPoint (freeState g b K 0)) (summable_weight hgb hK h₁) fun _ => summable_weight hgb hK h₁
  have hs1 := (hs.comp_injective (i := fun p : Site × Site => (x, p)) fun w w' h => (Prod.mk.inj h).2).mul_right (Real.exp (c / 2 * familyNorm x.1))⁻¹
  simp only [Function.comp_def, mul_inv_cancel_right₀ (Real.exp_pos _).ne'] at hs1
  have e (p : Site × Site) : twoPoint (freeState g b K 0) (p.2 - p.1) = twoPoint (freeState g b K 0) (p.1 - p.2) := by
    rw [← pairMoment_free hgb hK, pairMoment_comm, pairMoment_free hgb hK]
  refine tendsto_tsum_of_dominated_convergence hs1 (fun p => Tendsto.mul ?_ (tendsto_finsetProd _ fun i _ => ?_)) (.of_forall fun Λ p => ?_)
  · rw [e, ← pairMoment_free hgb hK]
    exact FreeInequalities.tendsto_pairMoment hgb hK _ _
  · rw [← pairMoment_free hgb hK]
    exact FreeInequalities.tendsto_pairMoment hgb hK _ _
  · have h0 : 0 ≤ ∏ i, pairMoment (boxLaw g b K Λ 0) (x.1 i) (if i ∈ B then p.1 else p.2) := prod_nonneg fun i _ => (box_le hgb hK Λ _ _).1
    rw [Real.norm_of_nonneg (mul_nonneg (box_le hgb hK Λ _ _).1 h0), e]
    exact mul_le_mul (box_le hgb hK Λ _ _).2 (prod_le_prod₀ (fun i _ => (box_le hgb hK Λ _ _).1) fun i _ => (box_le hgb hK Λ _ _).2) h0 (twoPoint_nonneg hgb hK _)

/-! ### The bounds of the trees -/

theorem starInf_bound (hgb : IsFerroParam g b) (hK : IsInteractionKernel K) (hc : 0 ≤ c)
    (h₁ : ∑' z, ENNReal.ofReal (twoPoint (freeState g b K 0) z * Real.exp (c * siteNorm z)) ≤ ENNReal.ofReal C₁) (hC₁ : 0 ≤ C₁) {m : ℕ} (hm : 1 ≤ m) :
    ∑' x : PinnedFamily Site m, ENNReal.ofReal (|starInf (twoPoint (freeState g b K 0)) x.1| * Real.exp (c * familyNorm x.1)) ≤ ENNReal.ofReal (C₁ ^ m) := by
  refine tsum_pinned_le_of_box hm hc (F := fun Λ => boxStar g b K Λ) (fun Λ => ?_) (tendsto_boxStar hgb hK hc h₁ hm)
  simp only [boxStar_coe hm]
  simpa using star_bound (ι := Fin m) (isDist_boxDist Λ) hc (kerBound_box hgb hK h₁ hC₁ Λ) hC₁

theorem pairInf_bound (hgb : IsFerroParam g b) (hK : IsInteractionKernel K) (hc : 0 ≤ c)
    (h₁ : ∑' z, ENNReal.ofReal (twoPoint (freeState g b K 0) z * Real.exp (c * siteNorm z)) ≤ ENNReal.ofReal C₁) (hC₁ : 0 ≤ C₁) {m : ℕ} (hm : 1 ≤ m)
    (B : Finset (Fin m)) :
    ∑' x : PinnedFamily Site m, ENNReal.ofReal (|pairInf (twoPoint (freeState g b K 0)) B x.1| * Real.exp (c * familyNorm x.1)) ≤ ENNReal.ofReal (C₁ * C₁ ^ m) := by
  refine tsum_pinned_le_of_box hm hc (F := fun Λ => boxPair g b K B Λ) (fun Λ => ?_) (tendsto_boxPair hgb hK hc h₁ hm B)
  simp only [boxPair_coe]
  simpa using pairTree_bound (ι := Fin m) (isDist_boxDist Λ) hc (kerBound_box hgb hK h₁ hC₁ Λ) hC₁ B

end FreeState

end Phi44Eps.Proofs.FixedLength
