module

public import Phi44Eps.Defs.S7.Shapes
public import Phi44Eps.Proofs.S7.Series.Decay
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S5.FreeInequalities.Invariant
import Phi44Eps.Proofs.S5.FreeLaws.Embed
import Phi44Eps.Proofs.S5.FreeState.Main
import Phi44Eps.Proofs.S5.Sources.Test
import Phi44Eps.Proofs.S7.Flow.Box
import Phi44Eps.Proofs.S7.Flow.Signs

/-!
# The joins and the contacts, summed with an exponential weight

Paper `paper/phi44eps.tex`, lines 1722–1732 and 1742–1744. "The diameter of `I` is at most `|a-b|` plus the diameters of `B ∪ {a}` and `(I∖B) ∪ {b}`." So the sum of the products in e.flow.insertion over
`x₂,…,x_{2n}`, `a`, `b`, with the weight `e^{c max_i |x_i|}`, is at most `∑_B |q|_c |V_{B ∪ a}|_c |V_{Bᶜ ∪ b}|_c`. The last term of e.flow.insertion is a part of the sum of `V_{n+1}`, for a bounded kernel.

* `weightNorm μ c k₀`: `sup_a ∑_{v : v(k₀) = a} V(v) e^{c max_k |v_k - v_{k₀}|}`, and `weightNorm_le`: for the free state it is at most `cumulantDecaySum`.
* `tsum_pairs_ne_top`, `tsum_contact_ne_top`: the two sums are finite.
-/

@[expose] public noncomputable section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.FlowSeries

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- `max_k |v_k - v_{k₀}|`. -/
def spread (v : κ → Site) (k₀ : κ) : ℝ := ⨆ k, siteNorm (v k - v k₀)

omit [DecidableEq κ] in
theorem le_spread (v : κ → Site) (k₀ k : κ) : siteNorm (v k - v k₀) ≤ spread v k₀ := le_ciSup (Finite.bddAbove_range fun k => siteNorm (v k - v k₀)) k

omit [Fintype κ] [DecidableEq κ] in
theorem spread_nonneg (v : κ → Site) (k₀ : κ) : 0 ≤ spread v k₀ := Real.iSup_nonneg fun _ => FiniteSet.siteNorm_nonneg _

/-- The weighted cumulant `V(v) e^{c max_k |v_k - v_{k₀}|}`, in `[0,∞]`. -/
def weightedCumulant (μ : Measure Field) (c : ℝ) (k₀ : κ) (v : κ → Site) : ℝ≥0∞ :=
  ENNReal.ofReal (signedCumulant μ v) * ENNReal.ofReal (Real.exp (c * spread v k₀))

/-- `sup_a ∑_{v : v(k₀) = a} V(v) e^{c max_k |v_k - v_{k₀}|}` (e.flow.norm, line 1724), in `[0,∞]`. -/
def weightNorm (μ : Measure Field) (c : ℝ) (k₀ : κ) : ℝ≥0∞ := ⨆ a : Site, ∑' v : κ → Site, if v k₀ = a then weightedCumulant μ c k₀ v else 0

theorem tsum_weighted_le (μ : Measure Field) (c : ℝ) (k₀ : κ) (a : Site) :
    ∑' v : κ → Site, (if v k₀ = a then weightedCumulant μ c k₀ v else 0) ≤ weightNorm μ c k₀ :=
  le_iSup (fun a : Site => ∑' v : κ → Site, if v k₀ = a then weightedCumulant μ c k₀ v else 0) a

section FreeState

variable {g : ℝ≥0∞} {b : ℝ} {J : Site → ℝ}

private theorem free_translate (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (x : κ → Site) (a : Site) :
    signedCumulant (freeState g b J 0) (fun i => x i + a) = signedCumulant (freeState g b J 0) x := by
  have h : (freeState g b J 0).map (fun φ x => φ (x + a)) = freeState g b J 0 :=
    (freeStateInvariant.1 g b J 0 hgb hJ le_rfl (freeStateLimit g b J hgb hJ).1).1 a
  have h1 := FreeLaws.signedCumulant_map (freeState g b J 0) (fun z : Site => z + a) x
  rw [h] at h1
  exact h1.symm

/-- By invariance the norm does not depend on the fixed point and on the names of the indices. -/
theorem weightNorm_le (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (c : ℝ) (k₀ : κ) {n : ℕ} (hn : 1 ≤ n) (hκ : Fintype.card κ = 2 * n) :
    weightNorm (freeState g b J 0) c k₀ ≤ cumulantDecaySum (freeState g b J 0) n c := by
  let i₀ : Fin (2 * n) := ⟨0, by omega⟩
  let e₀ : Fin (2 * n) ≃ κ := (Fintype.equivFinOfCardEq hκ).symm
  let e : Fin (2 * n) ≃ κ := e₀.trans (Equiv.swap (e₀ i₀) k₀)
  have he : e i₀ = k₀ := by simp [e]
  refine iSup_le fun a => le_of_eq ?_
  let E : (Fin (2 * n) → Site) ≃ (κ → Site) := (Equiv.addRight fun _ => a).trans (Equiv.arrowCongr e (Equiv.refl Site))
  have hE (x : Fin (2 * n) → Site) (k : κ) : E x k = x (e.symm k) + a := rfl
  rw [← E.tsum_eq]
  let S : Set (Fin (2 * n) → Site) := {x | ∀ i, i.val = 0 → x i = 0}
  have h := tsum_subtype S fun x => ENNReal.ofReal (signedCumulant (freeState g b J 0) x) * ENNReal.ofReal (Real.exp (c * familyNorm x))
  refine Eq.trans (tsum_congr fun x => ?_) h.symm
  have h0 : e.symm k₀ = i₀ := by rw [← he, Equiv.symm_apply_apply]
  have h2 : E x k₀ = a ↔ x ∈ S := by
    rw [hE, h0, add_eq_right]
    refine ⟨fun h i hi => ?_, fun h => h i₀ rfl⟩
    rw [show i = i₀ from Fin.ext hi]
    exact h
  by_cases hx : x ∈ S
  · rw [ite_eq_left (h2.2 hx), Set.indicator_of_mem hx, weightedCumulant]
    have h3 : signedCumulant (freeState g b J 0) (E x) = signedCumulant (freeState g b J 0) x := by
      have h4 : E x = (fun i => x i + a) ∘ e.symm := funext fun k => hE x k
      rw [h4, FlowEquations.signedCumulant_comp_equiv, free_translate hgb hJ]
    have h5 : spread (E x) k₀ = familyNorm x := by
      rw [spread, familyNorm, ← e.symm.iSup_comp]
      refine iSup_congr fun k => ?_
      rw [hE, hE, h0, hx i₀ rfl, zero_add, add_sub_cancel_right]
    rw [h3, h5]
  · rw [ite_eq_right (mt h2.1 hx), Set.indicator_of_notMem hx]

/-- The norms of `Proofs/S7/Flow/PinnedSums.lean` are those with `c = 0`. -/
theorem cumulantNorm_ne_top (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) {c : ℝ} (hc : 0 ≤ c) {n m : ℕ} (hn : 1 ≤ n) (hm : m + 1 = 2 * n)
    (h : cumulantDecaySum (freeState g b J 0) n c ≠ ⊤) : FlowEquations.cumulantNorm (freeState g b J 0) m ≠ ⊤ := by
  refine ne_top_of_le_ne_top h (le_trans (le_of_eq ?_) ((weightNorm_le hgb hJ 0 (none : Option (Fin m)) hn (by simp [hm])).trans (cumulantDecaySum_mono hc)))
  simp [FlowEquations.cumulantNorm, FlowEquations.pinnedSum, weightNorm, weightedCumulant]

end FreeState

/-! ### The join of two groups -/

omit [Fintype κ] [DecidableEq κ] in
/-- `∑_v q(d - v(j)) U(v) ≤ (∑ q) M`. -/
private theorem tsum_kernel_le (q : Site → ℝ≥0∞) (U : (κ → Site) → ℝ≥0∞) (j : κ) {M : ℝ≥0∞} (hU : ∀ d, ∑' v, (if v j = d then U v else 0) ≤ M) (a : Site) :
    ∑' v : κ → Site, q (a - v j) * U v ≤ (∑' z, q z) * M := by
  calc ∑' v : κ → Site, q (a - v j) * U v = ∑' v : κ → Site, ∑' d : Site, q (a - d) * (if v j = d then U v else 0) := by
        refine tsum_congr fun v => ?_
        rw [tsum_eq_single (v j) fun d hd => by rw [ite_eq_right (Ne.symm hd), mul_zero], ite_eq_left rfl]
    _ = ∑' d : Site, q (a - d) * ∑' v : κ → Site, (if v j = d then U v else 0) := by
        rw [ENNReal.tsum_comm]
        exact tsum_congr fun d => ENNReal.tsum_mul_left
    _ ≤ ∑' d : Site, q (a - d) * M := ENNReal.tsum_le_tsum fun d => mul_le_mul_right (hU d) _
    _ = (∑' z, q z) * M := by
        rw [ENNReal.tsum_mul_right]
        exact congrArg (· * _) ((Equiv.subLeft a).tsum_eq q)

omit [Fintype ι] [DecidableEq ι] in
/-- The join of two groups of points by a kernel, for general functions of the two groups. The proof is that of `FlowEquations.tsum_join_le`. -/
private theorem tsum_join_le (q : Site → ℝ≥0∞) (B C : Finset ι) (hBC : ∀ i, i ∈ B ∨ i ∈ C) {i₀ : ι} (h₀ : i₀ ∈ B) (U : (Option B → Site) → ℝ≥0∞)
    (U' : (Option C → Site) → ℝ≥0∞) {M M' : ℝ≥0∞} (hU : ∀ d, ∑' u, (if u (some ⟨i₀, h₀⟩) = d then U u else 0) ≤ M)
    (hU' : ∀ d, ∑' v, (if v none = d then U' v else 0) ≤ M') (a₀ : Site) :
    ∑' t : (ι → Site) × Site × Site, (if t.1 i₀ = a₀ then
      q (t.2.1 - t.2.2) * (U (attachSite (fun i : B => t.1 i) t.2.1) * U' (attachSite (fun i : C => t.1 i) t.2.2)) else 0) ≤ (∑' z, q z) * (M * M') := by
  let Φ : (ι → Site) × Site × Site → (Option B → Site) × (Option C → Site) := fun t =>
    (attachSite (fun i : B => t.1 i) t.2.1, attachSite (fun i : C => t.1 i) t.2.2)
  have hΦ : Function.Injective Φ := by
    rintro ⟨x, a, b⟩ ⟨y, a', b'⟩ h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    refine Prod.ext (funext fun i => ?_) (Prod.ext (congrFun h1 none) (congrFun h2 none))
    rcases hBC i with hi | hi
    · exact congrFun h1 (some ⟨i, hi⟩)
    · exact congrFun h2 (some ⟨i, hi⟩)
  let f : (Option B → Site) × (Option C → Site) → ℝ≥0∞ := fun w =>
    (if w.1 (some ⟨i₀, h₀⟩) = a₀ then U w.1 else 0) * (q (w.1 none - w.2 none) * U' w.2)
  calc _ = ∑' t, f (Φ t) := by
        refine tsum_congr fun t => ?_
        by_cases hx : t.1 i₀ = a₀
        · simp only [f, Φ, attachSite, Option.elim, hx, ite_true]
          ring
        · simp [f, Φ, attachSite, hx]
    _ ≤ ∑' w, f w := ENNReal.tsum_comp_le_tsum_of_injective hΦ f
    _ ≤ ∑' u : Option B → Site, (if u (some ⟨i₀, h₀⟩) = a₀ then U u else 0) * ((∑' z, q z) * M') := by
        rw [ENNReal.tsum_prod']
        refine ENNReal.tsum_le_tsum fun u => ?_
        simp only [f]
        rw [ENNReal.tsum_mul_left]
        exact mul_le_mul_right (tsum_kernel_le q U' none hU' _) _
    _ ≤ M * ((∑' z, q z) * M') := by
        rw [ENNReal.tsum_mul_right]
        exact mul_le_mul_left (hU a₀) _
    _ = _ := by ring

omit [Fintype ι] [DecidableEq ι] in
/-- "The diameter of `I` is at most `|a-b|` plus the diameters of `B ∪ {a}` and `(I∖B) ∪ {b}`" (line 1727). -/
private theorem weight_le {c : ℝ} (hc : 0 ≤ c) {B C : Finset ι} (hBC : ∀ i, i ∈ B ∨ i ∈ C) {i₀ : ι} (h₀ : i₀ ∈ B) {x : ι → Site} (hx : x i₀ = 0) (a b : Site) :
    ENNReal.ofReal (Real.exp (c * ⨆ i, siteNorm (x i))) ≤ expWeight c (a - b) *
      (ENNReal.ofReal (Real.exp (c * spread (attachSite (fun i : B => x i) a) (some ⟨i₀, h₀⟩))) *
        ENNReal.ofReal (Real.exp (c * spread (attachSite (fun i : C => x i) b) none))) := by
  have : Nonempty ι := ⟨i₀⟩
  rw [expWeight_eq, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_add, ← mul_add, ← mul_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (ciSup_le fun i => ?_) hc))
  set u := attachSite (fun i : B => x i) a
  set v := attachSite (fun i : C => x i) b
  have h1 := FiniteSet.siteNorm_nonneg (a - b)
  have h2 := spread_nonneg u (some ⟨i₀, h₀⟩)
  have h3 := spread_nonneg v none
  rcases hBC i with hi | hi
  · have h4 := le_spread u (some ⟨i₀, h₀⟩) (some ⟨i, hi⟩)
    have h5 : u (some ⟨i, hi⟩) - u (some ⟨i₀, h₀⟩) = x i := by
      change x i - x i₀ = x i
      rw [hx, sub_zero]
    rw [h5] at h4
    linarith
  · have h4 := le_spread u (some ⟨i₀, h₀⟩) none
    have h5 : u none - u (some ⟨i₀, h₀⟩) = a := by
      change a - x i₀ = a
      rw [hx, sub_zero]
    rw [h5] at h4
    have h6 : siteNorm (x i - b) ≤ _ := le_spread v none (some ⟨i, hi⟩)
    have h7 := Sources.siteNorm_add_le (x i - b) b
    have h8 := Sources.siteNorm_add_le (b - a) a
    rw [sub_add_cancel] at h7 h8
    rw [Sources.siteNorm_sub_comm] at h8
    linarith

omit [Fintype ι] [DecidableEq ι] in
private theorem mul_weight_le {q V V' W P S S' : ℝ≥0∞} (h : W ≤ P * (S * S')) : q * (V * V') * W ≤ q * P * (V * S * (V' * S')) :=
  (mul_le_mul_right h _).trans_eq (by ring)

private theorem pair_sum_le {μ : Measure Field} {q : Site → ℝ≥0∞} (hq : ∀ z, q (-z) = q z) {c : ℝ} (hc : 0 ≤ c) (B : Finset ι) (i₀ : ι) :
    ∑' t : (ι → Site) × Site × Site, (if t.1 i₀ = 0 then q (t.2.1 - t.2.2) *
      (ENNReal.ofReal (signedCumulant μ (attachSite (fun i : B => t.1 i) t.2.1)) *
        ENNReal.ofReal (signedCumulant μ (attachSite (fun i : (Bᶜ : Finset ι) => t.1 i) t.2.2))) * ENNReal.ofReal (Real.exp (c * ⨆ i, siteNorm (t.1 i))) else 0) ≤
      (∑' z, q z * expWeight c z) * ((⨆ j : Option B, weightNorm μ c j) * ⨆ j : Option (Bᶜ : Finset ι), weightNorm μ c j) := by
  have hU (C : Finset ι) (j : Option C) (d : Site) : ∑' u : Option C → Site, (if u j = d then weightedCumulant μ c j u else 0) ≤ ⨆ j : Option C, weightNorm μ c j :=
    (tsum_weighted_le μ c j d).trans (le_iSup (fun j : Option C => weightNorm μ c j) j)
  by_cases h : i₀ ∈ B
  · refine le_trans (ENNReal.tsum_le_tsum fun t => ?_) (tsum_join_le (fun z => q z * expWeight c z) B Bᶜ (fun i => by simp [em]) h
      (weightedCumulant μ c (some ⟨i₀, h⟩)) (weightedCumulant μ c none) (hU B _) (hU Bᶜ _) 0)
    split_ifs with hx
    · exact mul_weight_le (weight_le hc (fun i => by simp [em]) h hx _ _)
    · exact le_rfl
  · rw [mul_comm (⨆ j : Option B, weightNorm μ c j)]
    refine le_trans (le_of_eq_of_le ((Equiv.prodCongr (Equiv.refl (ι → Site)) (Equiv.prodComm Site Site)).tsum_eq _).symm (ENNReal.tsum_le_tsum fun t => ?_))
      (tsum_join_le (fun z => q z * expWeight c z) Bᶜ B (fun i => by simp [em']) (mem_compl.2 h)
        (weightedCumulant μ c (some ⟨i₀, mem_compl.2 h⟩)) (weightedCumulant μ c none) (hU Bᶜ _) (hU B _) 0)
    simp only [Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_fst, Prod.map_snd, id_eq, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
    split_ifs with hx
    · rw [← hq, neg_sub, mul_comm (ENNReal.ofReal (signedCumulant μ (attachSite (fun i : B => t.1 i) _)))]
      exact mul_weight_le (weight_le hc (fun i => by simp [em']) (mem_compl.2 h) hx _ _)
    · exact le_rfl

private theorem tsum_pinned {T : Type} {m : ℕ} (i₀ : Fin m) (h₀ : i₀.val = 0) (f : (Fin m → Site) × T → ℝ≥0∞) :
    ∑' t : PinnedFamily Site m × T, f (t.1.1, t.2) ≤ ∑' t : (Fin m → Site) × T, if t.1 i₀ = 0 then f t else 0 := by
  refine le_trans (le_of_eq (tsum_congr fun t => ?_)) (ENNReal.tsum_comp_le_tsum_of_injective (f := fun t : PinnedFamily Site m × T => (t.1.1, t.2)) ?_ _)
  · exact (ite_eq_left (t.1.2 i₀ h₀)).symm
  · rintro ⟨x, a⟩ ⟨y, b⟩ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Prod.ext (Subtype.ext h1) h2

section Sums

variable {g : ℝ≥0∞} {b : ℝ} {J : Site → ℝ} {c : ℝ} {n : ℕ}

private theorem weightNorm_ne_top (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) {N : ℕ}
    (hfin : ∀ k, 1 ≤ k → k ≤ N → cumulantDecaySum (freeState g b J 0) k c ≠ ⊤) (hκ : Even (Fintype.card κ)) (h0 : 0 < Fintype.card κ)
    (hN : Fintype.card κ ≤ 2 * N) : ⨆ j : κ, weightNorm (freeState g b J 0) c j ≠ ⊤ := by
  obtain ⟨k, hk⟩ := hκ
  exact ne_top_of_le_ne_top (hfin k (by omega) (by omega)) (iSup_le fun j => weightNorm_le hgb hJ c j (by omega) (by omega))

/-- **The products in e.flow.insertion**, summed over `x₂,…,x_{2n}`, `a`, `b` with the weight `e^{c max_i |x_i|}`. -/
theorem tsum_pairs_ne_top (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (hc : 0 ≤ c) (hn : 1 ≤ n)
    (hfin : ∀ k, 1 ≤ k → k ≤ n + 1 → cumulantDecaySum (freeState g b J 0) k c ≠ ⊤) {q : Site → ℝ≥0∞} (hq : ∀ z, q (-z) = q z)
    (hqs : ∑' z, q z * expWeight c z ≠ ⊤) :
    ∑' t : PinnedFamily Site (2 * n) × Site × Site, q (t.2.1 - t.2.2) * ENNReal.ofReal (insertionPairs (freeState g b J 0) t.1.1 t.2.1 t.2.2) *
      ENNReal.ofReal (Real.exp (c * familyNorm t.1.1)) ≠ ⊤ := by
  set ν := freeState g b J 0
  let i₀ : Fin (2 * n) := ⟨0, by omega⟩
  have h2 : Even (Fintype.card (Fin (2 * n))) := by simp
  have hcard (B : Finset (Fin (2 * n))) : #B ≤ 2 * n := (card_le_univ B).trans_eq (by simp)
  have hodd {B : Finset (Fin (2 * n))} (hB : B ∈ ({B | Odd #B} : Finset (Finset (Fin (2 * n))))) := (mem_filter.1 hB).2
  have hnorm (B : Finset (Fin (2 * n))) (hB : Odd #B) : ⨆ j : Option B, weightNorm ν c j ≠ ⊤ :=
    weightNorm_ne_top hgb hJ hfin (FlowEquations.even_card_option hB (Fintype.card_coe B)) (by simp) (by
      have := hcard B
      rw [Fintype.card_option, Fintype.card_coe]
      omega)
  have hV (B : Finset (Fin (2 * n))) (hB : Odd #B) (x : Option B → Site) : 0 ≤ signedCumulant ν x :=
    FlowEquations.free_nonneg hgb hJ (FlowEquations.even_card_option hB (Fintype.card_coe B)) (by simp) x
  have hterm (B : Finset (Fin (2 * n))) (hB : B ∈ ({B | Odd #B} : Finset (Finset (Fin (2 * n))))) :
      (∑' z, q z * expWeight c z) * ((⨆ j : Option B, weightNorm ν c j) * ⨆ j : Option (Bᶜ : Finset (Fin (2 * n))), weightNorm ν c j) ≠ ⊤ :=
    ENNReal.mul_ne_top hqs (ENNReal.mul_ne_top (hnorm B (hodd hB)) (hnorm Bᶜ (FlowEquations.odd_compl h2 (hodd hB))))
  refine ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 hterm) ?_
  let f (B : Finset (Fin (2 * n))) (t : (Fin (2 * n) → Site) × Site × Site) : ℝ≥0∞ := q (t.2.1 - t.2.2) *
      (ENNReal.ofReal (signedCumulant ν (attachSite (fun i : B => t.1 i) t.2.1)) *
        ENNReal.ofReal (signedCumulant ν (attachSite (fun i : (Bᶜ : Finset (Fin (2 * n))) => t.1 i) t.2.2))) *
          ENNReal.ofReal (Real.exp (c * ⨆ i, siteNorm (t.1 i)))
  calc _ = ∑' t : PinnedFamily Site (2 * n) × Site × Site, ∑ B : Finset (Fin (2 * n)) with Odd #B, f B (t.1.1, t.2) := by
        refine tsum_congr fun t => ?_
        rw [insertionPairs, ENNReal.ofReal_sum_of_nonneg fun B hB =>
          mul_nonneg (hV B (hodd hB) _) (hV Bᶜ (FlowEquations.odd_compl h2 (hodd hB)) _), mul_sum, sum_mul]
        refine sum_congr rfl fun B hB => ?_
        rw [ENNReal.ofReal_mul (hV B (hodd hB) _)]
        rfl
    _ = ∑ B : Finset (Fin (2 * n)) with Odd #B, ∑' t : PinnedFamily Site (2 * n) × Site × Site, f B (t.1.1, t.2) :=
        Summable.tsum_finsetSum fun _ _ => ENNReal.summable
    _ ≤ _ := sum_le_sum fun B _ => (tsum_pinned i₀ rfl (f B)).trans (pair_sum_le hq hc B i₀)

/-- **The last term of e.flow.insertion**, summed in the same way, for a bounded kernel. -/
theorem tsum_contact_ne_top (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (hc : 0 ≤ c) (hn : 1 ≤ n)
    (hfin : cumulantDecaySum (freeState g b J 0) (n + 1) c ≠ ⊤) {q : Site → ℝ≥0∞} {M : ℝ≥0∞} (hM : M ≠ ⊤) (hq : ∀ z, q z ≤ M) :
    ∑' t : PinnedFamily Site (2 * n) × Site × Site, q (t.2.1 - t.2.2) *
      ENNReal.ofReal (signedCumulant (freeState g b J 0) (attachSite (attachSite t.1.1 t.2.1) t.2.2)) * ENNReal.ofReal (Real.exp (c * familyNorm t.1.1)) ≠ ⊤ := by
  set ν := freeState g b J 0
  let i₀ : Fin (2 * n) := ⟨0, by omega⟩
  have : Nonempty (Fin (2 * n)) := ⟨i₀⟩
  let j₀ : Option (Option (Fin (2 * n))) := some (some i₀)
  let Φ : PinnedFamily Site (2 * n) × Site × Site → Option (Option (Fin (2 * n))) → Site := fun t => attachSite (attachSite t.1.1 t.2.1) t.2.2
  have hΦ : Function.Injective Φ := by
    rintro ⟨x, a, b⟩ ⟨y, a', b'⟩ h
    exact Prod.ext (Subtype.ext (funext fun i => congrFun h (some (some i)))) (Prod.ext (congrFun h (some none)) (congrFun h none))
  have h0 (t : PinnedFamily Site (2 * n) × Site × Site) : Φ t j₀ = 0 := t.1.2 i₀ rfl
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hM hfin) ?_
  calc _ ≤ ∑' t, M * (if Φ t j₀ = 0 then weightedCumulant ν c j₀ (Φ t) else 0) := by
        refine ENNReal.tsum_le_tsum fun t => ?_
        rw [ite_eq_left (h0 t), mul_assoc, weightedCumulant]
        refine mul_le_mul' (hq _) (mul_le_mul_right (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (ciSup_le fun i => ?_) hc))) _)
        have h := le_spread (Φ t) j₀ (some (some i))
        rwa [h0 t, sub_zero] at h
    _ ≤ M * ∑' v : Option (Option (Fin (2 * n))) → Site, (if v j₀ = 0 then weightedCumulant ν c j₀ v else 0) := by
        rw [ENNReal.tsum_mul_left]
        exact mul_le_mul_right (ENNReal.tsum_comp_le_tsum_of_injective hΦ fun v => if v j₀ = 0 then weightedCumulant ν c j₀ v else 0) _
    _ ≤ M * cumulantDecaySum ν (n + 1) c := mul_le_mul_right ((tsum_weighted_le ν c j₀ 0).trans (weightNorm_le hgb hJ c j₀ (by omega) (by simp; omega))) _

end Sums

end Phi44Eps.Proofs.FlowSeries
