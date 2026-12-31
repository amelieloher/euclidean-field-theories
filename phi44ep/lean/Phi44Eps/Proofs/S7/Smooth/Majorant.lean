module

public import Phi44Eps.Defs.S7.Shapes
public import Phi44Eps.Proofs.S7.Series.Joins
public import Phi44Eps.Proofs.S7.Series.TwoPoint
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S5.Sources.Decay
import Phi44Eps.Proofs.S5.Sources.Test
import Phi44Eps.Proofs.S7.Flow.Box

/-!
# The norms (e.flow.norm) of majorants, and the right side of e.flow.insertion

Paper `paper/phi44eps.tex`, lines 1722–1732. The sums of `Proofs/S7/Series/Joins.lean`, here for general functions of families of sites with values in `[0,∞]` in place of the cumulants: the derivatives of the
cumulants of all orders need majorants which are not cumulants.

* `majNorm c M k₀`: `sup_a ∑_{v : v(k₀) = a} M(v) e^{c max_k |v_k - v_{k₀}|}`.
* `insertionMajorant`: the right side of e.flow.insertion with all signs positive, for majorants of the kernel and of the cumulants.
* `insertionMajorant_ne_top`: its norms are finite if those of the majorants are.
-/

@[expose] public noncomputable section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.FlowSmooth

open FlowSeries

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {c : ℝ}

/-- `sup_a ∑_{v : v(k₀) = a} M(v) e^{c max_k |v_k - v_{k₀}|}` (e.flow.norm, line 1724), in `[0,∞]`. -/
def majNorm (c : ℝ) (M : (κ → Site) → ℝ≥0∞) (k₀ : κ) : ℝ≥0∞ :=
  ⨆ a : Site, ∑' v : κ → Site, if v k₀ = a then M v * ENNReal.ofReal (Real.exp (c * spread v k₀)) else 0

omit [Fintype κ] [DecidableEq κ] in
theorem tsum_le_majNorm (c : ℝ) (M : (κ → Site) → ℝ≥0∞) (k₀ : κ) (a : Site) :
    ∑' v : κ → Site, (if v k₀ = a then M v * ENNReal.ofReal (Real.exp (c * spread v k₀)) else 0) ≤ majNorm c M k₀ :=
  le_iSup (fun a : Site => ∑' v : κ → Site, if v k₀ = a then M v * ENNReal.ofReal (Real.exp (c * spread v k₀)) else 0) a

omit [Fintype κ] [DecidableEq κ] in
theorem le_majNorm (hc : 0 ≤ c) (M : (κ → Site) → ℝ≥0∞) (k₀ : κ) (v : κ → Site) : M v ≤ majNorm c M k₀ := by
  refine le_trans ?_ ((ENNReal.le_tsum v).trans (tsum_le_majNorm c M k₀ (v k₀)))
  rw [ite_eq_left rfl]
  exact le_mul_of_one_le_right' (ENNReal.one_le_ofReal.2 (Real.one_le_exp (mul_nonneg hc (spread_nonneg v k₀))))

omit [Fintype κ] [DecidableEq κ] in
theorem majNorm_mono {M M' : (κ → Site) → ℝ≥0∞} (h : ∀ v, M v ≤ M' v) (k₀ : κ) : majNorm c M k₀ ≤ majNorm c M' k₀ :=
  iSup_mono fun a => ENNReal.tsum_le_tsum fun v => by
    split_ifs
    · exact mul_le_mul_left (h v) _
    · exact le_rfl

omit [Fintype κ] [DecidableEq κ] in
theorem majNorm_add_le (M M' : (κ → Site) → ℝ≥0∞) (k₀ : κ) : majNorm c (fun v => M v + M' v) k₀ ≤ majNorm c M k₀ + majNorm c M' k₀ := by
  refine iSup_le fun a => le_trans (le_of_eq ?_) (add_le_add (tsum_le_majNorm c M k₀ a) (tsum_le_majNorm c M' k₀ a))
  rw [← ENNReal.tsum_add]
  refine tsum_congr fun v => ?_
  split_ifs
  · rw [add_mul]
  · rw [add_zero]

omit [Fintype κ] [DecidableEq κ] in
theorem majNorm_const_mul_le (C : ℝ≥0∞) (M : (κ → Site) → ℝ≥0∞) (k₀ : κ) : majNorm c (fun v => C * M v) k₀ ≤ C * majNorm c M k₀ := by
  refine iSup_le fun a => le_trans (le_of_eq ?_) (mul_le_mul_right (tsum_le_majNorm c M k₀ a) C)
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun v => ?_
  split_ifs
  · rw [mul_assoc]
  · rw [mul_zero]

omit [Fintype κ] [DecidableEq κ] in
theorem majNorm_sum_ne_top {σ : Type*} (s : Finset σ) {M : σ → (κ → Site) → ℝ≥0∞} (k₀ : κ) (h : ∀ i ∈ s, majNorm c (M i) k₀ ≠ ⊤) :
    majNorm c (fun v => ∑ i ∈ s, M i v) k₀ ≠ ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [majNorm]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h i (mem_insert_self i s), ih fun j hj => h j (mem_insert_of_mem hj)⟩) (majNorm_add_le _ _ _)

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- The names of the indices do not matter. -/
theorem majNorm_comp_equiv (e : ι ≃ κ) (M : (ι → Site) → ℝ≥0∞) (k₀ : κ) : majNorm c (fun v : κ → Site => M (v ∘ e)) k₀ = majNorm c M (e.symm k₀) := by
  refine iSup_congr fun a => ?_
  rw [← (Equiv.arrowCongr e (Equiv.refl Site)).tsum_eq]
  refine tsum_congr fun x => ?_
  have h1 (k : κ) : (Equiv.arrowCongr e (Equiv.refl Site)) x k = x (e.symm k) := rfl
  have h2 : (Equiv.arrowCongr e (Equiv.refl Site)) x ∘ e = x := funext fun i => by rw [Function.comp_apply, h1, e.symm_apply_apply]
  have h3 : spread ((Equiv.arrowCongr e (Equiv.refl Site)) x) k₀ = spread x (e.symm k₀) := by
    rw [spread, spread, ← e.symm.iSup_comp]
    simp only [h1]
  simp only [h1, h2, h3]

/-! ### The join of two groups -/

omit [Fintype κ] [DecidableEq κ] in
/-- `∑_v q(d - v(j)) U(v) ≤ (∑ q) M`. The proof is that of `Proofs/S7/Series/Joins.lean`. -/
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
/-- The join of two groups of points by a kernel. The proof is that of `Proofs/S7/Series/Joins.lean`. -/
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
private theorem weight_le (hc : 0 ≤ c) {B C : Finset ι} (hBC : ∀ i, i ∈ B ∨ i ∈ C) {i₀ : ι} (h₀ : i₀ ∈ B) (x : ι → Site) (a b : Site) :
    ENNReal.ofReal (Real.exp (c * spread x i₀)) ≤ expWeight c (a - b) *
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
  · have h4 : siteNorm (x i - x i₀) ≤ _ := le_spread u (some ⟨i₀, h₀⟩) (some ⟨i, hi⟩)
    linarith
  · have h4 : siteNorm (a - x i₀) ≤ _ := le_spread u (some ⟨i₀, h₀⟩) none
    have h6 : siteNorm (x i - b) ≤ _ := le_spread v none (some ⟨i, hi⟩)
    have h7 := Sources.siteNorm_add_le (x i - b) (b - x i₀)
    have h8 := Sources.siteNorm_add_le (b - a) (a - x i₀)
    rw [sub_add_sub_cancel] at h7 h8
    rw [Sources.siteNorm_sub_comm b a] at h8
    linarith

private theorem expWeight_neg (c : ℝ) (z : Site) : expWeight c (-z) = expWeight c z := by
  have h := Sources.siteNorm_sub_comm 0 z
  rw [zero_sub, sub_zero] at h
  rw [expWeight_eq, expWeight_eq, h]

omit [Fintype ι] [DecidableEq ι] in
private theorem majNorm_join_le_of_mem (hc : 0 ≤ c) (u : Site → ℝ≥0∞) (B C : Finset ι) (hBC : ∀ i, i ∈ B ∨ i ∈ C) {i₀ : ι} (h₀ : i₀ ∈ B)
    (M : (Option B → Site) → ℝ≥0∞) (M' : (Option C → Site) → ℝ≥0∞) :
    majNorm c (fun x : ι → Site => ∑' p : Site × Site, u (p.1 - p.2) * (M (attachSite (fun i : B => x i) p.1) * M' (attachSite (fun i : C => x i) p.2))) i₀ ≤
      (∑' z, u z * expWeight c z) * (majNorm c M (some ⟨i₀, h₀⟩) * majNorm c M' none) := by
  refine iSup_le fun a₀ => le_trans ?_ (tsum_join_le (fun z => u z * expWeight c z) B C hBC h₀ (fun v => M v * ENNReal.ofReal (Real.exp (c * spread v (some ⟨i₀, h₀⟩))))
    (fun v => M' v * ENNReal.ofReal (Real.exp (c * spread v none))) (tsum_le_majNorm c M _) (tsum_le_majNorm c M' _) a₀)
  rw [ENNReal.tsum_prod']
  refine ENNReal.tsum_le_tsum fun x => ?_
  by_cases hx : x i₀ = a₀
  · simp only [hx, ite_true]
    rw [← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun p => (mul_le_mul_right (weight_le hc hBC h₀ x p.1 p.2) _).trans_eq ?_
    ring
  · simp [hx]

theorem majNorm_join_ne_top (hc : 0 ≤ c) {u : Site → ℝ≥0∞} (hu : ∑' z, u z * expWeight c z ≠ ⊤) (B : Finset ι) {M : (Option B → Site) → ℝ≥0∞}
    {M' : (Option (Bᶜ : Finset ι) → Site) → ℝ≥0∞} (hM : ∀ j, majNorm c M j ≠ ⊤) (hM' : ∀ j, majNorm c M' j ≠ ⊤) (i₀ : ι) :
    majNorm c (fun x : ι → Site => ∑' p : Site × Site, u (p.1 - p.2) *
      (M (attachSite (fun i : B => x i) p.1) * M' (attachSite (fun i : (Bᶜ : Finset ι) => x i) p.2))) i₀ ≠ ⊤ := by
  by_cases h : i₀ ∈ B
  · exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hu (ENNReal.mul_ne_top (hM _) (hM' _))) (majNorm_join_le_of_mem hc u B Bᶜ (fun i => by simp [em]) h M M')
  · have hu' : ∑' z, u (-z) * expWeight c z ≠ ⊤ := by
      rw [← (Equiv.neg Site).tsum_eq]
      simpa only [Equiv.neg_apply, neg_neg, expWeight_neg] using hu
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hu' (ENNReal.mul_ne_top (hM' (some ⟨i₀, mem_compl.2 h⟩)) (hM none)))
      (le_trans (majNorm_mono (fun x => le_of_eq ?_) i₀) (majNorm_join_le_of_mem hc (fun z => u (-z)) Bᶜ B (fun i => by simp [em']) (mem_compl.2 h) M' M))
    rw [← (Equiv.prodComm Site Site).tsum_eq]
    refine tsum_congr fun p => ?_
    simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, neg_sub]
    ring

omit [DecidableEq ι] in
theorem majNorm_contact_ne_top (hc : 0 ≤ c) {u : Site → ℝ≥0∞} (hu : ∑' z, u z * expWeight c z ≠ ⊤) {M : (Option (Option ι) → Site) → ℝ≥0∞}
    (hM : ∀ j, majNorm c M j ≠ ⊤) (i₀ : ι) :
    majNorm c (fun x : ι → Site => ∑' p : Site × Site, u (p.1 - p.2) * M (attachSite (attachSite x p.1) p.2)) i₀ ≠ ⊤ := by
  have : Nonempty ι := ⟨i₀⟩
  let j₀ : Option (Option ι) := some (some i₀)
  let Φ : (ι → Site) × Site × Site → Option (Option ι) → Site := fun t => attachSite (attachSite t.1 t.2.1) t.2.2
  have hΦ : Function.Injective Φ := by
    rintro ⟨x, a, b⟩ ⟨y, a', b'⟩ h
    exact Prod.ext (funext fun i => congrFun h (some (some i))) (Prod.ext (congrFun h (some none)) (congrFun h none))
  have hle (z : Site) : u z ≤ ∑' z, u z * expWeight c z := by
    refine le_trans (le_mul_of_one_le_right' ?_) (ENNReal.le_tsum (f := fun z => u z * expWeight c z) z)
    rw [expWeight_eq, ENNReal.one_le_ofReal]
    exact Real.one_le_exp (mul_nonneg hc (FiniteSet.siteNorm_nonneg z))
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hu (hM j₀)) (iSup_le fun a₀ => ?_)
  let f : (Option (Option ι) → Site) → ℝ≥0∞ := fun v => if v j₀ = a₀ then M v * ENNReal.ofReal (Real.exp (c * spread v j₀)) else 0
  calc _ ≤ ∑' t : (ι → Site) × Site × Site, (∑' z, u z * expWeight c z) * f (Φ t) := by
        rw [ENNReal.tsum_prod']
        refine ENNReal.tsum_le_tsum fun x => ?_
        by_cases hx : x i₀ = a₀
        · rw [ite_eq_left hx, ← ENNReal.tsum_mul_right]
          refine ENNReal.tsum_le_tsum fun p => ?_
          have h1 : f (Φ (x, p)) = M (Φ (x, p)) * ENNReal.ofReal (Real.exp (c * spread (Φ (x, p)) j₀)) := ite_eq_left hx
          rw [h1, mul_assoc]
          refine mul_le_mul' (hle _) (mul_le_mul_right (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (ciSup_le fun i => ?_) hc))) _)
          exact le_spread (Φ (x, p)) j₀ (some (some i))
        · rw [ite_eq_right hx]
          exact zero_le
    _ ≤ _ := by
        rw [ENNReal.tsum_mul_left]
        exact mul_le_mul_right ((ENNReal.tsum_comp_le_tsum_of_injective hΦ f).trans (tsum_le_majNorm c M j₀ a₀)) _

/-! ### The right side of e.flow.insertion -/

/-- One term of the right side of e.flow.insertion (line 1698) with positive signs, for majorants `u` of the kernel, `M B` of `V(B ∪ {a})` and `L` of `V(I ∪ {a,b})`. -/
def insertionTerm (u : Site → ℝ≥0∞) (M : ∀ B : Finset ι, (Option B → Site) → ℝ≥0∞) (L : (Option (Option ι) → Site) → ℝ≥0∞) (x : ι → Site) (p : Site × Site) : ℝ≥0∞ :=
  u (p.1 - p.2) * ((∑ B : Finset ι with Odd #B, M B (attachSite (fun i : B => x i) p.1) * M Bᶜ (attachSite (fun i : (Bᶜ : Finset ι) => x i) p.2)) +
    L (attachSite (attachSite x p.1) p.2))

/-- The sum of these terms. -/
def insertionMajorant (u : Site → ℝ≥0∞) (M : ∀ B : Finset ι, (Option B → Site) → ℝ≥0∞) (L : (Option (Option ι) → Site) → ℝ≥0∞) (x : ι → Site) : ℝ≥0∞ :=
  ∑' p : Site × Site, insertionTerm u M L x p

/-- The norms of the right side of e.flow.insertion are finite (Step 2, lines 1722–1732). -/
theorem insertionMajorant_ne_top (hc : 0 ≤ c) (h2 : Even (Fintype.card ι)) {u : Site → ℝ≥0∞} (hu : ∑' z, u z * expWeight c z ≠ ⊤) {M : ∀ B : Finset ι, (Option B → Site) → ℝ≥0∞}
    {L : (Option (Option ι) → Site) → ℝ≥0∞} (hM : ∀ B, Odd #B → ∀ j, majNorm c (M B) j ≠ ⊤) (hL : ∀ j, majNorm c L j ≠ ⊤) (i₀ : ι) :
    majNorm c (insertionMajorant u M L) i₀ ≠ ⊤ := by
  have h1 := majNorm_sum_ne_top ({B | Odd #B} : Finset (Finset ι)) i₀ fun B hB =>
    majNorm_join_ne_top hc hu B (hM B (mem_filter.1 hB).2) (hM Bᶜ (FlowEquations.odd_compl h2 (mem_filter.1 hB).2)) i₀
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h1, majNorm_contact_ne_top hc hu hL i₀⟩) (le_trans (majNorm_mono (fun x => le_of_eq ?_) i₀) (majNorm_add_le _ _ i₀))
  rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable, ← ENNReal.tsum_add]
  refine tsum_congr fun p => ?_
  rw [insertionTerm, mul_add, mul_sum]

end Phi44Eps.Proofs.FlowSmooth
