module

public import Phi44Eps.Defs.S7.Shapes
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Phi44Eps.Proofs.S5.FreeLaws.Increase
import Phi44Eps.Proofs.S7.FiniteFlow.Proof
import Phi44Eps.Proofs.S7.Flow.Signs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# The equation in a finite box

Paper `paper/phi44eps.tex`, line 1716 (Step 1) and line 1727. The free law in `Λ` is regarded as a law of fields on `ℤ³` that vanish outside `Λ`. Then the equation of finite volume has the same form as on `ℤ³`,
with sums over all sites, of which only finitely many terms are not zero.

* `box_hasDerivAt`: the equation, for a path of kernels.
* `box_step`: the last term is dropped, and the products are at most those at the end of the step, because they increase with the interaction.
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.FlowEquations

variable {ι : Type} [Fintype ι] [DecidableEq ι] {g : ℝ≥0∞} {b : ℝ}

omit [DecidableEq ι] in
theorem even_card_option {n : ℕ} (h : Odd n) (hn : Fintype.card ι = n) : Even (Fintype.card (Option ι)) := by
  rw [Fintype.card_option, hn]
  exact h.add_one

omit [DecidableEq ι] in
theorem even_card_option₂ (h : Even (Fintype.card ι)) : Even (Fintype.card (Option (Option ι))) := by
  rw [Fintype.card_option, Fintype.card_option]
  exact h.add (by decide : Even 2)

theorem odd_compl (h : Even (Fintype.card ι)) {B : Finset ι} (hB : Odd #B) : Odd #Bᶜ := by
  have h1 := card_add_card_compl B
  rw [← h1] at h
  exact Nat.not_even_iff_odd.1 fun h2 => Nat.not_even_iff_odd.2 hB ((Nat.even_add.1 h).2 h2)

/-- The terms of e.flow.insertion with a site outside `Λ` are zero. -/
private theorem box_term_eq_zero (b : ℝ) (J : Site → ℝ) {Λ : Finset Site} {x : ι → Site} {p : Site × Site} (h : (∃ i, x i ∉ Λ) ∨ p.1 ∉ Λ ∨ p.2 ∉ Λ) :
    insertionPairs (boxLaw g b J Λ 0) x p.1 p.2 = 0 ∧ signedCumulant (boxLaw g b J Λ 0) (attachSite (attachSite x p.1) p.2) = 0 := by
  constructor
  · refine sum_eq_zero fun B _ => ?_
    rcases h with ⟨i, hi⟩ | h | h
    · by_cases hB : i ∈ B
      · rw [FreeLaws.signedCumulant_boxLaw_of_notMem g b J (i := some ⟨i, hB⟩) hi, zero_mul]
      · rw [mul_comm, FreeLaws.signedCumulant_boxLaw_of_notMem g b J (i := some ⟨i, mem_compl.2 hB⟩) hi, zero_mul]
    · rw [FreeLaws.signedCumulant_boxLaw_of_notMem g b J (i := none) h, zero_mul]
    · rw [mul_comm, FreeLaws.signedCumulant_boxLaw_of_notMem g b J (i := none) h, zero_mul]
  · rcases h with ⟨i, hi⟩ | h | h
    · exact FreeLaws.signedCumulant_boxLaw_of_notMem g b J (i := some (some i)) hi
    · exact FreeLaws.signedCumulant_boxLaw_of_notMem g b J (i := some none) h
    · exact FreeLaws.signedCumulant_boxLaw_of_notMem g b J (i := none) h

private theorem attach_coe {κ : Type} {Λ : Finset Site} (y : κ → Λ) (a : Λ) :
    attachSite (fun i => (y i : Site)) (a : Site) = fun o => ((attachSite y a o : Λ) : Site) := by
  funext o
  cases o <;> rfl

private theorem insertionDeriv_coe (b : ℝ) (J q : Site → ℝ) {Λ : Finset Site} (y : ι → Λ) :
    insertionDeriv (fun a c => q (a - c)) (boxLaw g b J Λ 0) (fun i => (y i : Site)) =
      insertionDeriv (kernelMatrix q Λ) (ferroLaw g b (kernelMatrix J Λ) 0) y := by
  unfold insertionDeriv
  refine congrArg _ ?_
  have hinj : Function.Injective fun p : Λ × Λ => ((p.1 : Site), (p.2 : Site)) := fun p p' h =>
    Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  rw [← hinj.tsum_eq]
  · refine tsum_congr fun p => ?_
    simp only [insertionPairs, attach_coe, FreeLaws.signedCumulant_boxLaw_coe]
    rfl
  · intro p hp
    by_contra hn
    have h : p.1 ∉ Λ ∨ p.2 ∉ Λ := by
      by_contra h
      push Not at h
      exact hn ⟨(⟨p.1, h.1⟩, ⟨p.2, h.2⟩), rfl⟩
    obtain ⟨h1, h2⟩ := box_term_eq_zero (g := g) b J (x := fun i => (y i : Site)) (Or.inr h)
    exact hp (by simp only [h1, h2, sub_zero, mul_zero])

/-- **The equation in a finite box** (line 1716), for a path `t ↦ J t` of kernels with the derivative `q` at `t₀`. -/
theorem box_hasDerivAt (hgb : IsFerroParam g b) {J : ℝ → Site → ℝ} {q : Site → ℝ} {t₀ : ℝ} (hJ : ∀ z, HasDerivAt (fun t => J t z) (q z) t₀)
    (Λ : Finset Site) (h2 : Even (Fintype.card ι)) (h0 : 0 < Fintype.card ι) (x : ι → Site) :
    HasDerivAt (fun t => signedCumulant (boxLaw g b (J t) Λ 0) x) (insertionDeriv (fun a c => q (a - c)) (boxLaw g b (J t₀) Λ 0) x) t₀ := by
  by_cases hx : ∀ i, x i ∈ Λ
  · lift x to ι → Λ using hx
    rw [insertionDeriv_coe]
    simp only [FreeLaws.signedCumulant_boxLaw_coe]
    exact (finiteInsertionFlow Λ g b hgb (fun t => kernelMatrix (J t) Λ) (kernelMatrix q Λ) t₀ (fun u v => hJ _) ι x h2 h0).2
  · push Not at hx
    obtain ⟨i, hi⟩ := hx
    have h1 : insertionDeriv (fun a c => q (a - c)) (boxLaw g b (J t₀) Λ 0) x = 0 := by
      have h (p : Site × Site) := box_term_eq_zero (g := g) b (J t₀) (p := p) (Or.inl ⟨i, hi⟩)
      simp only [insertionDeriv, (h _).1, (h _).2, sub_zero, mul_zero, tsum_zero]
    rw [h1]
    simp only [FreeLaws.signedCumulant_boxLaw_of_notMem g b _ hi]
    exact hasDerivAt_const _ _

private theorem box_pairs_nonneg (hgb : IsFerroParam g b) {J : Site → ℝ} (hJ : IsInteractionKernel J) (Λ : Finset Site) (h2 : Even (Fintype.card ι))
    (x : ι → Site) (a c : Site) : 0 ≤ insertionPairs (boxLaw g b J Λ 0) x a c := by
  refine sum_nonneg fun B hB => mul_nonneg ?_ ?_
  · exact box_nonneg hgb hJ Λ (even_card_option (mem_filter.1 hB).2 (Fintype.card_coe B)) (by simp) _
  · exact box_nonneg hgb hJ Λ (even_card_option (odd_compl h2 (mem_filter.1 hB).2) (Fintype.card_coe _)) (by simp) _

private theorem box_pairs_mono (hgb : IsFerroParam g b) {J J' : Site → ℝ} (hJ : IsInteractionKernel J) (hJ' : IsInteractionKernel J') (hle : ∀ z, J z ≤ J' z)
    (Λ : Finset Site) (h2 : Even (Fintype.card ι)) (x : ι → Site) (a c : Site) :
    insertionPairs (boxLaw g b J Λ 0) x a c ≤ insertionPairs (boxLaw g b J' Λ 0) x a c := by
  refine sum_le_sum fun B hB => ?_
  have h1 := even_card_option (mem_filter.1 hB).2 (Fintype.card_coe B)
  have h3 := even_card_option (odd_compl h2 (mem_filter.1 hB).2) (Fintype.card_coe _)
  exact mul_le_mul (box_mono hgb hJ hJ' hle Λ h1 (by simp) _) (box_mono hgb hJ hJ' hle Λ h3 (by simp) _) (box_nonneg hgb hJ Λ h3 (by simp) _)
    (box_nonneg hgb hJ' Λ h1 (by simp) _)

private theorem box_summable (b : ℝ) (J q : Site → ℝ) (Λ : Finset Site) (x : ι → Site) (r : ℝ) :
    Summable fun p : Site × Site => q (p.1 - p.2) *
      (insertionPairs (boxLaw g b J Λ 0) x p.1 p.2 - r * signedCumulant (boxLaw g b J Λ 0) (attachSite (attachSite x p.1) p.2)) := by
  refine summable_of_ne_finset_zero (s := Λ ×ˢ Λ) fun p hp => ?_
  have h : p.1 ∉ Λ ∨ p.2 ∉ Λ := by
    by_contra h
    push Not at h
    exact hp (mem_product.2 h)
  obtain ⟨h1, h2⟩ := box_term_eq_zero (g := g) b J (x := x) (Or.inr h)
  rw [h1, h2, mul_zero, sub_zero, mul_zero]

/-- **One step of the inequality e.flow.tree** (line 1729) in a finite box, for the kernels `J + sQ`: the last term of the equation is dropped, and the products are read at the end of the step. -/
theorem box_step (hgb : IsFerroParam g b) {J : ℝ → Site → ℝ} {q : Site → ℝ} (hq : ∀ z, 0 ≤ q z) (hd : ∀ t z, HasDerivAt (fun t => J t z) (q z) t)
    {s t : ℝ} (hst : s ≤ t) (hJ : ∀ r ∈ Set.Icc s t, IsInteractionKernel (J r)) (Λ : Finset Site) (h2 : Even (Fintype.card ι)) (h0 : 0 < Fintype.card ι)
    (x : ι → Site) :
    ENNReal.ofReal (signedCumulant (boxLaw g b (J t) Λ 0) x) ≤ ENNReal.ofReal (signedCumulant (boxLaw g b (J s) Λ 0) x) +
      ENNReal.ofReal ((t - s) / 2) * ∑ B : Finset ι with Odd #B, ∑' p : Site × Site, ENNReal.ofReal (q (p.1 - p.2)) *
        (ENNReal.ofReal (signedCumulant (boxLaw g b (J t) Λ 0) (attachSite (fun i : B => x i) p.1)) *
          ENNReal.ofReal (signedCumulant (boxLaw g b (J t) Λ 0) (attachSite (fun i : (Bᶜ : Finset ι) => x i) p.2))) := by
  have hJt := hJ t ⟨hst, le_rfl⟩
  set D := ∑' p : Site × Site, q (p.1 - p.2) * insertionPairs (boxLaw g b (J t) Λ 0) x p.1 p.2 with hD
  have hDs : Summable fun p : Site × Site => q (p.1 - p.2) * insertionPairs (boxLaw g b (J t) Λ 0) x p.1 p.2 := by
    simpa using box_summable (g := g) b (J t) q Λ x 0
  have hD0 : ∀ p : Site × Site, 0 ≤ q (p.1 - p.2) * insertionPairs (boxLaw g b (J t) Λ 0) x p.1 p.2 := fun p =>
    mul_nonneg (hq _) (box_pairs_nonneg hgb hJt Λ h2 x _ _)
  have hmono {r : ℝ} (hr : r ∈ Set.Icc s t) (z : Site) : J r z ≤ J t z :=
    monotone_of_hasDerivAt_nonneg (fun u => hd u z) (fun _ => hq z) hr.2
  have hder {r : ℝ} (hr : r ∈ Set.Icc s t) : insertionDeriv (fun a c => q (a - c)) (boxLaw g b (J r) Λ 0) x ≤ D / 2 := by
    rw [insertionDeriv, one_div, inv_mul_eq_div]
    refine div_le_div_of_nonneg_right (Summable.tsum_le_tsum (fun p => ?_) (by simpa using box_summable (g := g) b (J r) q Λ x 1) hDs) two_pos.le
    refine mul_le_mul_of_nonneg_left ((sub_le_self _ ?_).trans (box_pairs_mono hgb (hJ r hr) hJt (hmono hr) Λ h2 x _ _)) (hq _)
    exact box_nonneg hgb (hJ r hr) Λ (even_card_option₂ h2) (by simp) _
  have hdiff (r : ℝ) := box_hasDerivAt hgb (hd r) Λ h2 h0 x
  have h1 : signedCumulant (boxLaw g b (J t) Λ 0) x - signedCumulant (boxLaw g b (J s) Λ 0) x ≤ D / 2 * (t - s) := by
    refine (convex_Icc s t).image_sub_le_mul_sub_of_deriv_le (fun r _ => (hdiff r).continuousAt.continuousWithinAt)
      (fun r _ => (hdiff r).differentiableAt.differentiableWithinAt) (fun r hr => ?_) s ⟨le_rfl, hst⟩ t ⟨hst, le_rfl⟩ hst
    rw [(hdiff r).deriv]
    exact hder (interior_subset hr)
  have h3 : ENNReal.ofReal D = ∑ B : Finset ι with Odd #B, ∑' p : Site × Site, ENNReal.ofReal (q (p.1 - p.2)) *
        (ENNReal.ofReal (signedCumulant (boxLaw g b (J t) Λ 0) (attachSite (fun i : B => x i) p.1)) *
          ENNReal.ofReal (signedCumulant (boxLaw g b (J t) Λ 0) (attachSite (fun i : (Bᶜ : Finset ι) => x i) p.2))) := by
    rw [hD, ENNReal.ofReal_tsum_of_nonneg hD0 hDs, ← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
    refine tsum_congr fun p => ?_
    rw [ENNReal.ofReal_mul (hq _), insertionPairs, ENNReal.ofReal_sum_of_nonneg, mul_sum]
    · refine sum_congr rfl fun B hB => ?_
      rw [ENNReal.ofReal_mul (box_nonneg hgb hJt Λ (even_card_option (mem_filter.1 hB).2 (Fintype.card_coe B)) (by simp) _)]
    · intro B hB
      exact mul_nonneg (box_nonneg hgb hJt Λ (even_card_option (mem_filter.1 hB).2 (Fintype.card_coe B)) (by simp) _)
        (box_nonneg hgb hJt Λ (even_card_option (odd_compl h2 (mem_filter.1 hB).2) (Fintype.card_coe _)) (by simp) _)
  rw [← h3, ← ENNReal.ofReal_mul (by linarith)]
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
  linarith

end Phi44Eps.Proofs.FlowEquations
