module

public import Phi44Eps.Statements.S7.FlowStatements
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S7.Flow.Box
import Phi44Eps.Proofs.S7.Flow.Proof
import Phi44Eps.Proofs.S7.Flow.Signs
import Phi44Eps.Proofs.S7.Flow.Uniform
import Phi44Eps.Proofs.S7.Series.Joins
import Phi44Eps.Proofs.S7.Series.Kernel
import Phi44Eps.Proofs.S7.Smooth.Families
import Phi44Eps.Proofs.S7.Smooth.Kernel
import Phi44Eps.Proofs.S7.Smooth.Rate
import Phi44Eps.Proofs.S7.Smooth.Rectangle

/-!
# The flow: the smoothness of Proposition 7.1

Paper `paper/phi44eps.tex`, `p.flow`, line 1694; proof lines 1742–1744. On the rectangle `[r₀,R₁] × [0,s₁]`, `0 < r₀ < R₁`, all cumulants up to the order `2(N+1)` are at most their values at `(R₁,s₁)`, whose norms
(e.flow.norm) are finite with one weight. By (e.flow.insertion) the partial derivatives are bounded, so the cumulants are continuous in `(R,s)`. If the cumulants of the orders `2m`, `m ≤ N - k`, are of class
`C^k` with summable bounds, then so is the right side of (e.flow.insertion) for `m ≤ N - k - 1`, and the cumulants of these orders are of class `C^{k+1}`, with summable bounds.

* `flowEquationSmooth`: the target.
-/

public section

open Finset MeasureTheory
open scoped ENNReal ContDiff Topology

namespace Phi44Eps.Proofs

namespace FlowSmooth

open FlowSeries

variable {ε : ℝ} {g : ℝ≥0∞} {lam : ℝ} {Q : Site → ℝ} {R₁ s₁ : ℝ}

/-- All cumulants of the window are at most those at `(R₁,s₁)`. -/
private theorem enorm_cumulant_le (hw : IsFlowWindow ε g lam Q R₁ s₁) {R s : ℝ} (hR : R ∈ Set.Ioc 0 R₁) (hs : s ∈ Set.Icc 0 s₁) {κ : Type} [Fintype κ] [DecidableEq κ]
    (h2 : Even (Fintype.card κ)) (h0 : 0 < Fintype.card κ) (v : κ → Site) :
    ‖signedCumulant (insertedLaw ε g lam R s Q) v‖ₑ ≤ ENNReal.ofReal (signedCumulant (insertedLaw ε g lam R₁ s₁ Q) v) := by
  obtain ⟨⟨hε0, hε1, hgb⟩, ⟨hQ0, hQe, hQs⟩, hR₁, -, hs₁, -⟩ := hw
  have hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨hε0, by linarith⟩
  have hJ := FlowEquations.isInteractionKernel_add (isInteractionKernel_cutKernel hε lam hR.1) hQ0 hQe hQs hs.1
  have hK := FlowEquations.isInteractionKernel_add (isInteractionKernel_cutKernel hε lam hR₁) hQ0 hQe hQs hs₁
  simp only [insertedLaw, latticeLaw, interactionKernel_inserted]
  rw [← ofReal_norm, Real.norm_of_nonneg (FlowEquations.free_nonneg hgb hJ h2 h0 v)]
  exact ENNReal.ofReal_le_ofReal (FlowEquations.free_mono hgb hJ hK
    (fun z => add_le_add (interactionKernel_mono hε lam hR.1 hR.2 z) (mul_le_mul_of_nonneg_right hs.2 (hQ0 z))) h2 h0 v)

/-- The norms of the cumulants at `(R₁,s₁)` are finite. -/
private theorem majNorm_corner_ne_top (hw : IsFlowWindow ε g lam Q R₁ s₁) {c : ℝ} {N : ℕ}
    (hfin : ∀ k, 1 ≤ k → k ≤ N → cumulantDecaySum (freeState g (-lam) (fun z => interactionKernel ε lam (cutKernel ε R₁) z + s₁ * Q z) 0) k c ≠ ⊤)
    {κ : Type} [Fintype κ] [DecidableEq κ] {m : ℕ} (hκ : Fintype.card κ = 2 * m) (hm : 1 ≤ m) (hmN : m ≤ N) (k₀ : κ) :
    majNorm c (fun v : κ → Site => ENNReal.ofReal (signedCumulant (insertedLaw ε g lam R₁ s₁ Q) v)) k₀ ≠ ⊤ := by
  obtain ⟨⟨hε0, hε1, hgb⟩, ⟨hQ0, hQe, hQs⟩, hR₁, -, hs₁, -⟩ := hw
  have hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨hε0, by linarith⟩
  have hK := FlowEquations.isInteractionKernel_add (isInteractionKernel_cutKernel hε lam hR₁) hQ0 hQe hQs hs₁
  simp only [insertedLaw, latticeLaw, interactionKernel_inserted]
  exact ne_top_of_le_ne_top (hfin m hm hmN) (weightNorm_le hgb hK c k₀ hm hκ)

private theorem card_group {m : ℕ} {B : Finset (Fin (2 * m))} (hB : Odd #B) : ∃ r, 1 ≤ r ∧ r ≤ m ∧ Fintype.card (Option B) = 2 * r := by
  obtain ⟨r, hr⟩ := hB
  have h : #B ≤ 2 * m := (card_le_univ B).trans_eq (by simp)
  exact ⟨r + 1, by omega, by omega, by rw [Fintype.card_option, Fintype.card_coe]; omega⟩

section Induction

variable {r₀ c : ℝ}

/-- **The induction over the order of the derivative.** -/
private theorem smoothFamily_cumulant (hw : IsFlowWindow ε g lam Q R₁ s₁) (hr₀ : 0 < r₀) (hr : r₀ < R₁) (hs₁ : 0 < s₁) (hc : 0 ≤ c) (hc1 : c < 1)
    (hQc : ∑' z, ENNReal.ofReal (Q z) * expWeight c z ≠ ⊤) {N : ℕ}
    (hfin : ∀ k, 1 ≤ k → k ≤ N + 1 → cumulantDecaySum (freeState g (-lam) (fun z => interactionKernel ε lam (cutKernel ε R₁) z + s₁ * Q z) 0) k c ≠ ⊤) (k : ℕ) :
    ∀ m, 1 ≤ m → m + k ≤ N → ∀ (κ : Type) [Fintype κ] [DecidableEq κ], Fintype.card κ = 2 * m →
      SmoothFamily (Set.Icc r₀ R₁ ×ˢ Set.Icc 0 s₁) c k fun (v : κ → Site) p => signedCumulant (insertedLaw ε g lam p.1 p.2 Q) v := by
  have hd := uniqueDiffOn_rect hr hs₁
  have hconv : Convex ℝ (Set.Icc r₀ R₁ ×ˢ Set.Icc 0 s₁) := (convex_Icc r₀ R₁).prod (convex_Icc 0 s₁)
  have hsub {p : ℝ × ℝ} (hp : p ∈ Set.Icc r₀ R₁ ×ˢ Set.Icc 0 s₁) : p.1 ∈ Set.Ioc 0 R₁ := ⟨hr₀.trans_le hp.1.1, hp.1.2⟩
  have hQc' : ∑' z, ‖Q z‖ₑ * expWeight c z ≠ ⊤ := by
    simpa only [← ofReal_norm, Real.norm_of_nonneg (hw.2.1.1 _)] using hQc
  -- the equations
  have hR {m : ℕ} (hm : 1 ≤ m) (x : Fin (2 * m) → Site) (p : ℝ × ℝ) (hp : p ∈ Set.Icc r₀ R₁ ×ˢ Set.Icc 0 s₁) :
      HasDerivWithinAt (fun r => signedCumulant (insertedLaw ε g lam r p.2 Q) x)
        (p.1⁻¹ * insertionDeriv (fun a b => flowKernel ε p.1 (a - b)) (insertedLaw ε g lam p.1 p.2 Q) x) (Set.Icc r₀ R₁) p.1 :=
    ((flowEquationInsertion ε g lam Q R₁ s₁ hw p.1 (hsub hp) p.2 hp.2).2 m hm x).2.2.mono fun _ h => ⟨hr₀.trans_le h.1, h.2⟩
  have hS {m : ℕ} (hm : 1 ≤ m) (x : Fin (2 * m) → Site) (p : ℝ × ℝ) (hp : p ∈ Set.Icc r₀ R₁ ×ˢ Set.Icc 0 s₁) :
      HasDerivWithinAt (fun s => signedCumulant (insertedLaw ε g lam p.1 s Q) x)
        (insertionDeriv (fun a b => Q (a - b)) (insertedLaw ε g lam p.1 p.2 Q) x) (Set.Icc 0 s₁) p.2 :=
    ((flowEquationInsertion ε g lam Q R₁ s₁ hw p.1 (hsub hp) p.2 hp.2).2 m hm x).2.1
  -- the names of the indices
  have key {k m : ℕ} (h : SmoothFamily (Set.Icc r₀ R₁ ×ˢ Set.Icc 0 s₁) c k fun (v : Fin (2 * m) → Site) p => signedCumulant (insertedLaw ε g lam p.1 p.2 Q) v)
      (κ : Type) [Fintype κ] [DecidableEq κ] (hκ : Fintype.card κ = 2 * m) :
      SmoothFamily (Set.Icc r₀ R₁ ×ˢ Set.Icc 0 s₁) c k fun (v : κ → Site) p => signedCumulant (insertedLaw ε g lam p.1 p.2 Q) v := by
    simpa only [FlowEquations.signedCumulant_comp_equiv] using h.comp_equiv (Fintype.equivFinOfCardEq hκ).symm
  have h2 (m : ℕ) : Even (Fintype.card (Fin (2 * m))) := by simp
  have hcard {m : ℕ} : Fintype.card (Option (Option (Fin (2 * m)))) = 2 * (m + 1) := by
    simp only [Fintype.card_option, Fintype.card_fin]
    omega
  induction k with
  | zero =>
    intro m hm hmN κ _ _ hκ
    refine key ?_ κ hκ
    have : Nonempty (Fin (2 * m)) := ⟨⟨0, by omega⟩⟩
    refine ⟨_, majNorm_corner_ne_top hw hfin (κ := Fin (2 * m)) (by simp) hm (by omega), fun x => boundedSmooth_zero ?_ fun p hp =>
      enorm_cumulant_le hw (hsub hp) hp.2 (h2 m) (by simp; omega) x⟩
    -- the partial derivatives are bounded
    obtain ⟨u, hu, hq⟩ := smoothKernel_flowKernel ε hr₀ hr hs₁ hc hc1 0
    obtain ⟨C, hC, hinv⟩ := exists_boundedSmooth_inv hr₀ hr hs₁ 0
    let M (B : Finset (Fin (2 * m))) (v : Option B → Site) : ℝ≥0∞ := ENNReal.ofReal (signedCumulant (insertedLaw ε g lam R₁ s₁ Q) v)
    let L (v : Option (Option (Fin (2 * m))) → Site) : ℝ≥0∞ := ENNReal.ofReal (signedCumulant (insertedLaw ε g lam R₁ s₁ Q) v)
    have hM (B : Finset (Fin (2 * m))) (hB : Odd #B) (j) : majNorm c (M B) j ≠ ⊤ := by
      obtain ⟨r, hr1, hrm, hr⟩ := card_group hB
      exact majNorm_corner_ne_top hw hfin hr hr1 (by omega) j
    have hL (j) : majNorm c L j ≠ ⊤ := majNorm_corner_ne_top hw hfin hcard (by omega) (by omega) j
    have hmaj {w : Site → ℝ≥0∞} (hw : ∑' z, w z * expWeight c z ≠ ⊤) : insertionMajorant w M L x ≠ ⊤ :=
      ne_top_of_le_ne_top (insertionMajorant_ne_top hc (h2 m) hw hM hL ⟨0, by omega⟩) (le_majNorm hc _ _ x)
    have hle {P : Site → ℝ} {w : Site → ℝ≥0∞} (hP : ∀ z, ‖P z‖ₑ ≤ w z) {p : ℝ × ℝ} (hp : p ∈ Set.Icc r₀ R₁ ×ˢ Set.Icc 0 s₁) :
        ‖insertionDeriv (fun a b => P (a - b)) (insertedLaw ε g lam p.1 p.2 Q) x‖ₑ ≤ insertionMajorant w M L x :=
      enorm_insertionDeriv_le (h2 m) hP
        (fun B hB v => enorm_cumulant_le hw (hsub hp) hp.2 (FlowEquations.even_card_option hB (Fintype.card_coe B)) (by simp) v)
        (fun v => enorm_cumulant_le hw (hsub hp) hp.2 (FlowEquations.even_card_option₂ (h2 m)) (by simp) v) x
    set D : ℝ≥0∞ := C * insertionMajorant u M L x + insertionMajorant (fun z => ‖Q z‖ₑ) M L x
    have hD : D ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top hC (hmaj hu), hmaj hQc'⟩
    have habs {r : ℝ} (h : ‖r‖ₑ ≤ D) : |r| ≤ D.toReal := by
      rw [← Real.norm_eq_abs, ← toReal_enorm]
      exact ENNReal.toReal_mono hD h
    refine continuousOn_of_partial (C := D.toReal) (hR hm x) (hS hm x) (fun p hp => habs ?_) fun p hp => habs ?_
    · rw [enorm_mul]
      exact (mul_le_mul' (hinv.bound hp) (hle (fun z => (hq z).bound hp) hp)).trans le_self_add
    · exact (hle (fun z => le_rfl) hp).trans le_add_self
  | succ k ih =>
    intro m hm hmN κ _ _ hκ
    refine key ?_ κ hκ
    have : Nonempty (Fin (2 * m)) := ⟨⟨0, by omega⟩⟩
    have hB (B : Finset (Fin (2 * m))) (hB : Odd #B) : SmoothFamily (Set.Icc r₀ R₁ ×ˢ Set.Icc 0 s₁) c k
        fun (v : Option B → Site) p => signedCumulant (insertedLaw ε g lam p.1 p.2 Q) v := by
      obtain ⟨r, hr1, hrm, hr⟩ := card_group hB
      exact ih r hr1 (by omega) (Option B) hr
    have hL := ih (m + 1) (by omega) (by omega) (Option (Option (Fin (2 * m)))) hcard
    obtain ⟨C, hC, hinv⟩ := exists_boundedSmooth_inv hr₀ hr hs₁ k
    obtain ⟨M₁, hM₁, h₁⟩ := (smoothFamily_insertionDeriv hconv hd hc (h2 m) (smoothKernel_flowKernel ε hr₀ hr hs₁ hc hc1 k) hB hL).mul_fun hd hC hinv
    obtain ⟨M₂, hM₂, h₂⟩ := smoothFamily_insertionDeriv hconv hd hc (h2 m) (smoothKernel_const hQc') hB hL
    refine ⟨fun x => ENNReal.ofReal (signedCumulant (insertedLaw ε g lam R₁ s₁ Q) x) + (M₁ x + M₂ x), fun k₀ => ?_, fun x => ?_⟩
    · exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨majNorm_corner_ne_top hw hfin (by simp) hm (by omega) k₀, ENNReal.add_ne_top.2 ⟨hM₁ k₀, hM₂ k₀⟩⟩)
        ((majNorm_add_le _ _ _).trans (add_le_add le_rfl (majNorm_add_le _ _ _)))
    · exact .succ hr hs₁ (hR hm x) (hS hm x) (fun p hp => enorm_cumulant_le hw (hsub hp) hp.2 (h2 m) (by simp; omega) x) (h₁ x) (h₂ x)

end Induction

/-- The norm contains the sum over the families with first point `0`. -/
private theorem tsum_pinned_ne_top {c : ℝ} {n : ℕ} (hn : 1 ≤ n) {M : (Fin (2 * n) → Site) → ℝ≥0∞} (hM : ∀ k₀, majNorm c M k₀ ≠ ⊤) :
    ∑' x : PinnedFamily Site (2 * n), M x.1 * ENNReal.ofReal (Real.exp (c * familyNorm x.1)) ≠ ⊤ := by
  let i₀ : Fin (2 * n) := ⟨0, by omega⟩
  refine ne_top_of_le_ne_top (hM i₀) (le_trans (le_of_eq (tsum_congr fun x => ?_)) ((ENNReal.tsum_comp_le_tsum_of_injective
    (f := fun x : PinnedFamily Site (2 * n) => x.1) Subtype.val_injective _).trans (tsum_le_majNorm c M i₀ 0)))
  have h : x.1 i₀ = 0 := x.2 i₀ rfl
  simp only [h, ite_true, spread, sub_zero, familyNorm]

end FlowSmooth

open FlowSmooth

/-- **Proposition 7.1** (`p.flow`, line 1694), smoothness. -/
theorem flowEquationSmooth : Phi44Eps.FlowEquation.partSmooth.Stmt := by
  intro ε g lam Q R₁ s₁ hw hs₁ n hn V window
  have hR₁ : 0 < R₁ := hw.2.2.1
  have hsub {r₀ : ℝ} (h : 0 < r₀) : Set.Icc r₀ R₁ ×ˢ Set.Icc 0 s₁ ⊆ window := Set.prod_mono (fun _ ht => ⟨h.trans_le ht.1, ht.2⟩) subset_rfl
  have hsmooth (k : ℕ) : ∃ c ≥ 0, (DecaysExponentially Q → 0 < c) ∧ ∀ r₀, 0 < r₀ → r₀ < R₁ → SmoothFamily (Set.Icc r₀ R₁ ×ˢ Set.Icc 0 s₁) c k V := by
    obtain ⟨c, hc, hc2, hcQ, hQc, hfin⟩ := exists_window_rate hw (n + k + 1)
    exact ⟨c, hc, hcQ, fun r₀ h0 h => smoothFamily_cumulant hw h0 h hs₁ hc (by linarith) hQc hfin k n hn le_rfl (Fin (2 * n)) (by simp)⟩
  have hcont (x : Fin (2 * n) → Site) : ContDiffOn ℝ ∞ (V x) window := by
    refine contDiffOn_infty.2 fun k p hp => ?_
    obtain ⟨c, -, -, h⟩ := hsmooth k
    have h0 : 0 < p.1 := hp.1.1
    obtain ⟨M, -, hM⟩ := h (p.1 / 2) (half_pos h0) ((half_lt_self h0).trans_le hp.1.2)
    refine ((hM x).1 p ⟨⟨(half_lt_self h0).le, hp.1.2⟩, hp.2⟩).mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const continuous_fst).mem_nhds (half_lt_self h0 : p.1 / 2 < p.1))] with q hq hq'
    exact ⟨⟨le_of_lt hq', hq.1.2⟩, hq.2⟩
  refine ⟨hcont, fun k R₀ hR₀ => ?_⟩
  obtain ⟨c, hc, hcQ, h⟩ := hsmooth k
  have h0 : 0 < R₀ / 2 := half_pos hR₀.1
  have h1 : R₀ / 2 < R₁ := (half_lt_self hR₀.1).trans_le hR₀.2
  obtain ⟨M, hMn, hM⟩ := h (R₀ / 2) h0 h1
  have hs := tsum_pinned_ne_top hn hMn
  refine ⟨c, hc, hcQ, _, ENNReal.summable_toReal hs, fun p hp x => ?_⟩
  have hp' : p ∈ Set.Icc (R₀ / 2) R₁ ×ˢ Set.Icc 0 s₁ := ⟨⟨(half_lt_self hR₀.1).le.trans hp.1.1, hp.1.2⟩, hp.2⟩
  have hd : UniqueDiffOn ℝ window := UniqueDiffOn.prod (uniqueDiffOn_Ioc 0 R₁) (uniqueDiffOn_Icc hs₁)
  rw [← iteratedFDerivWithin_subset (hsub h0) (uniqueDiffOn_rect h1 hs₁) hd ((hcont x.1).of_le (by exact_mod_cast le_top)) hp', ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, ← toReal_enorm]
  have hx : M x.1 ≠ ⊤ := ne_top_of_le_ne_top (hMn ⟨0, by omega⟩) (le_majNorm hc M _ x.1)
  exact mul_le_mul_of_nonneg_right (ENNReal.toReal_mono hx ((hM x.1).2 k le_rfl p hp')) (Real.exp_pos _).le

end Phi44Eps.Proofs
