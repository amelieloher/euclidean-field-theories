module

public import Phi44Eps.Statements.S7.FlowStatements
import Phi44Eps.Proofs.S5.FiniteSet.Decay
import Phi44Eps.Proofs.S5.FiniteSet.Groups
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S5.FreeState.Main
import Phi44Eps.Proofs.S5.Interaction.Monotone
import Phi44Eps.Proofs.S5.Sources.Decay
import Phi44Eps.Proofs.S5.Sources.Test
import Phi44Eps.Proofs.S7.Flow.Box
import Phi44Eps.Proofs.S7.Flow.Signs
import Phi44Eps.Proofs.S7.Flow.TwoPoint
import Phi44Eps.Proofs.S7.Flow.Uniform
import Phi44Eps.Proofs.S7.Series.Decay
import Phi44Eps.Proofs.S7.Series.Joins
import Phi44Eps.Proofs.S7.Series.Kernel
import Phi44Eps.Proofs.S7.Series.TwoPoint

/-!
# The flow: the sums of Proposition 7.1

Paper `paper/phi44eps.tex`, `p.flow`, line 1694, with line 1704; proof lines 1722–1744. On the right of e.flow.insertion every term is at most its value at `(R₁, s₁)`, and both kernels are at most
`Q(x) + C e^{-|x|}` for `R₀ ≤ R ≤ R₁`. At `(R₁, s₁)` the sums of all `V_n` converge, with an exponential weight if `Q` decays exponentially (`exists_window_rate`). The products and the last term are summed in
`Joins.lean`.

* `flowEquationSeries`: the target.
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs

namespace FlowSeries

/-! ### The kernels -/

private theorem interactionKernel_inserted (ε lam R s : ℝ) (Q : Site → ℝ) :
    interactionKernel ε lam (insertedCutoff ε R s Q) = fun z => interactionKernel ε lam (cutKernel ε R) z + s * Q z := by
  funext z
  simp only [interactionKernel, insertedCutoff]
  ring

private theorem interactionKernel_mono {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (lam : ℝ) {R R' : ℝ} (hR : 0 < R) (h : R ≤ R') (z : Site) :
    interactionKernel ε lam (cutKernel ε R) z ≤ interactionKernel ε lam (cutKernel ε R') z := by
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  have h1 := (interactionIncreases ε hε lam).2.1 _ _ (ENNReal.ofReal_pos.2 hR) ((ENNReal.ofReal_lt_ofReal_iff (hR.trans h)).2 h) z
  simpa [cutInteraction, cutKernelTop, ENNReal.toReal_ofReal hR.le, ENNReal.toReal_ofReal (hR.trans h).le] using h1.le

private theorem siteNorm_neg (z : Site) : siteNorm (-z) = siteNorm z := by
  have h := Sources.siteNorm_sub_comm 0 z
  rwa [zero_sub, sub_zero] at h

/-! ### The majorant -/

/-- The signed cumulants of `μ` are nonnegative and at most those of `ν`. -/
private def Below (μ ν : Measure Field) : Prop :=
  ∀ (κ : Type) [Fintype κ] [DecidableEq κ], Even (Fintype.card κ) → 0 < Fintype.card κ → ∀ x : κ → Site, 0 ≤ signedCumulant μ x ∧ signedCumulant μ x ≤ signedCumulant ν x

private theorem pairs_le {ι : Type} [Fintype ι] [DecidableEq ι] {μ ν : Measure Field} (h : Below μ ν) (h2 : Even (Fintype.card ι)) (x : ι → Site) (a c : Site) :
    0 ≤ insertionPairs μ x a c ∧ insertionPairs μ x a c ≤ insertionPairs ν x a c := by
  have h1 {B : Finset ι} (hB : B ∈ ({B | Odd #B} : Finset (Finset ι))) := h (Option B) (FlowEquations.even_card_option (mem_filter.1 hB).2 (Fintype.card_coe B)) (by simp)
  have h3 {B : Finset ι} (hB : B ∈ ({B | Odd #B} : Finset (Finset ι))) :=
    h (Option (Bᶜ : Finset ι)) (FlowEquations.even_card_option (FlowEquations.odd_compl h2 (mem_filter.1 hB).2) (Fintype.card_coe _)) (by simp)
  exact ⟨sum_nonneg fun B hB => mul_nonneg (h1 hB _).1 (h3 hB _).1,
    sum_le_sum fun B hB => mul_le_mul (h1 hB _).2 (h3 hB _).2 (h3 hB _).1 ((h1 hB _).1.trans (h1 hB _).2)⟩

private theorem summable_of_nonneg {T : Type} {f : T → ℝ} (h0 : ∀ t, 0 ≤ f t) (h : ∑' t, ENNReal.ofReal (f t) ≠ ⊤) : Summable f :=
  (ENNReal.summable_toReal h).congr fun t => ENNReal.toReal_ofReal (h0 t)

/-- The convergent series, for the free state with the kernel `K` and a kernel `q ≥ 0`. -/
private theorem summable_majorant {g : ℝ≥0∞} {b : ℝ} (hgb : IsFerroParam g b) {K : Site → ℝ} (hK : IsInteractionKernel K) {c : ℝ} (hc : 0 ≤ c) {n : ℕ} (hn : 1 ≤ n)
    (hfin : ∀ k, 1 ≤ k → k ≤ n + 1 → cumulantDecaySum (freeState g b K 0) k c ≠ ⊤) {q : Site → ℝ} (hq : ∀ z, 0 ≤ q z) (hqe : ∀ z, q (-z) = q z)
    (hqs : ∑' z, ENNReal.ofReal (q z) * expWeight c z ≠ ⊤) :
    Summable fun t : PinnedFamily Site (2 * n) × Site × Site => q (t.2.1 - t.2.2) *
      (insertionPairs (freeState g b K 0) t.1.1 t.2.1 t.2.2 + signedCumulant (freeState g b K 0) (attachSite (attachSite t.1.1 t.2.1) t.2.2)) *
        Real.exp (c * familyNorm t.1.1) := by
  set ν := freeState g b K 0
  have h2 : Even (Fintype.card (Fin (2 * n))) := by simp
  have hB : Below ν ν := fun κ _ _ h h0 x => ⟨FlowEquations.free_nonneg hgb hK h h0 x, le_rfl⟩
  have h1 (t : PinnedFamily Site (2 * n) × Site × Site) := (pairs_le hB h2 t.1.1 t.2.1 t.2.2).1
  have h3 (t : PinnedFamily Site (2 * n) × Site × Site) := (hB _ (FlowEquations.even_card_option₂ h2) (by simp) (attachSite (attachSite t.1.1 t.2.1) t.2.2)).1
  have hs := tsum_pairs_ne_top hgb hK hc hn hfin (q := fun z => ENNReal.ofReal (q z)) (fun z => by rw [hqe]) hqs
  have hw (z : Site) : 1 ≤ expWeight c z := by
    rw [expWeight_eq, ENNReal.one_le_ofReal]
    exact Real.one_le_exp (mul_nonneg hc (FiniteSet.siteNorm_nonneg z))
  have hs' := tsum_contact_ne_top hgb hK hc hn (hfin (n + 1) (by omega) le_rfl) (q := fun z => ENNReal.ofReal (q z)) hqs fun z =>
    (le_mul_of_one_le_right' (hw z)).trans (ENNReal.le_tsum (f := fun z => ENNReal.ofReal (q z) * expWeight c z) z)
  have e (p u r : ℝ) (hp : 0 ≤ p) (hu : 0 ≤ u) : ENNReal.ofReal p * ENNReal.ofReal u * ENNReal.ofReal (Real.exp r) = ENNReal.ofReal (p * u * Real.exp r) := by
    rw [ENNReal.ofReal_mul (mul_nonneg hp hu), ENNReal.ofReal_mul hp]
  have hs1 := summable_of_nonneg (fun t => mul_nonneg (mul_nonneg (hq _) (h1 t)) (Real.exp_pos _).le)
    (ne_of_eq_of_ne (tsum_congr fun t => (e _ _ (c * familyNorm t.1.1) (hq _) (h1 t)).symm) hs)
  have hs2 := summable_of_nonneg (fun t => mul_nonneg (mul_nonneg (hq _) (h3 t)) (Real.exp_pos _).le)
    (ne_of_eq_of_ne (tsum_congr fun t => (e _ _ (c * familyNorm t.1.1) (hq _) (h3 t)).symm) hs')
  exact (hs1.add hs2).congr fun t => by ring

/-! ### The sums at `(R₁, s₁)` -/

private theorem tsum_cut_le {g : ℝ≥0∞} {ε lam R : ℝ} (hgb : IsFerroParam g (-lam)) (hJ : IsInteractionKernel (interactionKernel ε lam (cutKernel ε R))) :
    FlowEquations.cumulantNorm (freeState g (-lam) (interactionKernel ε lam (cutKernel ε R)) 0) 1 ≤ cutSusceptibility ε g lam R := by
  rw [FlowEquations.cumulantNorm_one (FlowEquations.free_pair hgb hJ)]
  refine iSup_le fun a => le_of_eq ?_
  simp only [Sources.pairMoment_freeState_eq hgb hJ]
  exact (Equiv.subRight a).tsum_eq fun z => ENNReal.ofReal (twoPoint (cutLaw ε g lam R 0) z)

/-- **The sums of `V_k` at `(R₁, s₁)`**, `k ≤ N`, with the weight `e^{c max_i |x_i|}`, `0 ≤ c ≤ 1/2`; `c > 0` if `Q` decays exponentially (Step 2, lines 1734–1738). -/
private theorem exists_window_rate {ε : ℝ} {g : ℝ≥0∞} {lam : ℝ} {Q : Site → ℝ} {R₁ s₁ : ℝ} (hw : IsFlowWindow ε g lam Q R₁ s₁) (N : ℕ) :
    ∃ c ≥ 0, c ≤ 1 / 2 ∧ (DecaysExponentially Q → 0 < c) ∧ ∑' z, ENNReal.ofReal (Q z) * expWeight c z ≠ ⊤ ∧
      ∀ k, 1 ≤ k → k ≤ N → cumulantDecaySum (freeState g (-lam) (fun z => interactionKernel ε lam (cutKernel ε R₁) z + s₁ * Q z) 0) k c ≠ ⊤ := by
  obtain ⟨⟨hε0, hε1, hgb⟩, ⟨hQ0, hQe, hQs⟩, hR₁, hχ, hs₁, hwin⟩ := hw
  have hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨hε0, by linarith⟩
  have hJ₁ := isInteractionKernel_cutKernel hε lam hR₁
  have hK := FlowEquations.isInteractionKernel_add hJ₁ hQ0 hQe hQs hs₁
  -- the law `E_{R₁}`
  have hdec (k : ℕ) (hk : 1 ≤ k) : ∃ c > 0, cumulantDecaySum (freeState g (-lam) (interactionKernel ε lam (cutKernel ε R₁)) 0) k c ≠ ⊤ := by
    obtain ⟨c, hc, C, h⟩ := finiteSetTestDecay R₁ (cutSusceptibility ε g lam R₁).toReal k hk
    exact ⟨c, hc, ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h ε hε g lam R₁ hgb hR₁ le_rfl (ENNReal.ofReal_toReal hχ.ne).ge).2.1⟩
  have hfin₁ (m : ℕ) (hm : Odd m) : FlowEquations.cumulantNorm (freeState g (-lam) (interactionKernel ε lam (cutKernel ε R₁)) 0) m ≠ ⊤ := by
    obtain ⟨k, hk⟩ := hm
    obtain ⟨c, hc, h⟩ := hdec (k + 1) (by omega)
    exact cumulantNorm_ne_top hgb hJ₁ hc.le (n := k + 1) (by omega) (by omega) h
  have hθ : cutSusceptibility ε g lam R₁ * (ENNReal.ofReal s₁ * ∑' z, ENNReal.ofReal (Q z)) < 1 := by
    rw [← ENNReal.ofReal_toReal hχ.ne, ← ENNReal.ofReal_tsum_of_nonneg hQ0 hQs, ← ENNReal.ofReal_mul hs₁, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_lt_one]
    calc _ = s₁ * cutChi ε g lam R₁ * ∑' x, Q x := by
          rw [cutChi]
          ring
      _ < 1 := hwin
  -- without a weight
  have hfin (m : ℕ) (hm : Odd m) := FlowEquations.free_norm_ne_top hgb hJ₁ hQ0 hQe hQs hs₁ hfin₁ ((mul_le_mul_left (tsum_cut_le hgb hJ₁) _).trans_lt hθ) hm
  by_cases hQd : DecaysExponentially Q
  swap
  · refine ⟨0, le_rfl, by norm_num, fun h => absurd h hQd, ?_, fun k hk _ => cumulantDecaySum_zero_ne_top hfin hk⟩
    simpa only [expWeight_zero, mul_one] using hQs.tsum_ofReal_ne_top
  -- with a weight
  obtain ⟨c₁, hc₁, hQc⟩ := hQd
  obtain ⟨c₂, hc₂, hGc⟩ := hdec 1 le_rfl
  have hG := tsum_twoPoint_ne_top hgb hJ₁ hGc
  set c₀ := min (min c₁ c₂) (1 / 2) with hc₀
  have hc₀0 : 0 < c₀ := lt_min (lt_min hc₁ hc₂) (by norm_num)
  have hQc₁ : ∑' z, ENNReal.ofReal (Q z) * expWeight c₁ z ≠ ⊤ := by
    simp only [ofReal_mul_expWeight]
    exact hQc.tsum_ofReal_ne_top
  have hQ₀ {c : ℝ} (hc : c ≤ c₀) : ∑' z, ENNReal.ofReal (Q z) * expWeight c z ≠ ⊤ := ne_top_of_le_ne_top hQc₁ (ENNReal.tsum_le_tsum fun z =>
    mul_le_mul_right (expWeight_mono (hc.trans ((min_le_left _ _).trans (min_le_left _ _))) z) _)
  have hG₀ := ne_top_of_le_ne_top hG (ENNReal.tsum_le_tsum fun z => mul_le_mul_right (expWeight_mono (((min_le_left _ _).trans (min_le_right _ _) : c₀ ≤ c₂)) z) _)
  have hs₁Q (z : Site) : 0 ≤ s₁ * Q z := mul_nonneg hs₁ (hQ0 z)
  have hmul (c : ℝ) : ∑' z, ENNReal.ofReal (s₁ * Q z) * expWeight c z = ENNReal.ofReal s₁ * ∑' z, ENNReal.ofReal (Q z) * expWeight c z := by
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun z => by rw [ENNReal.ofReal_mul hs₁, mul_assoc]
  have hG0 (z : Site) : 0 ≤ twoPoint (freeState g (-lam) (interactionKernel ε lam (cutKernel ε R₁)) 0) z := by
    have h := FlowEquations.free_nonneg (ι := Fin 2) hgb hJ₁ (by simp) (by simp) ![0, z]
    rwa [FlowEquations.free_pair hgb hJ₁] at h
  obtain ⟨s, hs, hsc, hlt⟩ := exists_small_rate hG0 hs₁Q hc₀0 hG₀ (by
    rw [hmul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hQ₀ le_rfl)) (by
    have h : ∑' z, ENNReal.ofReal (s₁ * Q z) = ENNReal.ofReal s₁ * ∑' z, ENNReal.ofReal (Q z) := by
      simpa only [expWeight_zero, mul_one] using hmul 0
    rw [h]
    exact hθ)
  have hGs := ne_top_of_le_ne_top hG₀ (ENNReal.tsum_le_tsum fun z => mul_le_mul_right (expWeight_mono hsc z) _)
  have hχ₁ : ∑' z, ENNReal.ofReal (twoPoint (freeState g (-lam) (fun z => interactionKernel ε lam (cutKernel ε R₁) z + s₁ * Q z) 0) z) ≠ ⊤ := by
    have h := tsum_twoPoint_ne_top hgb hK (cumulantDecaySum_zero_ne_top hfin le_rfl)
    simpa only [expWeight_zero, mul_one] using h
  have hdiff (z : Site) : interactionKernel ε lam (cutKernel ε R₁) z + s₁ * Q z - interactionKernel ε lam (cutKernel ε R₁) z = s₁ * Q z := add_sub_cancel_left _ _
  have hν := tsum_weight_le hgb hK hJ₁ (fun z => le_add_of_nonneg_right (hs₁Q z)) hs.le hχ₁ (by simpa only [hdiff] using hlt)
  obtain ⟨c, hc, hcs, h⟩ := exists_rate hgb hK hs (ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (tsub_pos_of_lt (by simpa only [hdiff] using hlt)).ne') hGs) hν) N
  exact ⟨c, hc.le, (hcs.trans hsc).trans (min_le_right _ _), fun _ => hc, hQ₀ (hcs.trans hsc), h⟩

end FlowSeries

open FlowSeries

/-- **Proposition 7.1** (`p.flow`, line 1694), the sums. -/
theorem flowEquationSeries : Phi44Eps.FlowEquation.partSeries.Stmt := by
  intro ε g lam Q R₁ s₁ hw R₀ hR₀ n hn
  obtain ⟨c, hc, hc2, hcQ, hQc, hfin⟩ := exists_window_rate hw (n + 1)
  obtain ⟨⟨hε0, hε1, hgb⟩, ⟨hQ0, hQe, hQs⟩, hR₁, hχ, hs₁, hwin⟩ := hw
  have hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨hε0, by linarith⟩
  have hK := FlowEquations.isInteractionKernel_add (isInteractionKernel_cutKernel hε lam hR₁) hQ0 hQe hQs hs₁
  obtain ⟨C, hC0, hC⟩ := exists_flowKernel_le hε hR₀.1 R₁
  -- the kernel `Q + C e^{-|x|}`
  let q : Site → ℝ := fun z => Q z + C * Real.exp (-siteNorm z)
  have hE (z : Site) : 0 ≤ C * Real.exp (-siteNorm z) := mul_nonneg hC0 (Real.exp_pos _).le
  have hq0 (z : Site) : 0 ≤ q z := add_nonneg (hQ0 z) (hE z)
  have hqe (z : Site) : q (-z) = q z := by simp only [q, hQe, siteNorm_neg]
  have hqs : ∑' z, ENNReal.ofReal (q z) * expWeight c z ≠ ⊤ := by
    have h1 (z : Site) : ENNReal.ofReal (q z) * expWeight c z ≤
        ENNReal.ofReal (Q z) * expWeight c z + ENNReal.ofReal C * ENNReal.ofReal (Real.exp (-(1 / 2 * siteNorm z))) := by
      rw [ENNReal.ofReal_add (hQ0 z) (hE z), add_mul]
      refine add_le_add le_rfl ?_
      rw [ofReal_mul_expWeight, ← ENNReal.ofReal_mul hC0, mul_assoc, ← Real.exp_add]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC0)
      have h2 := mul_le_mul_of_nonneg_right hc2 (FiniteSet.siteNorm_nonneg z)
      linarith
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum h1)
    rw [ENNReal.tsum_add, ENNReal.tsum_mul_left]
    exact ENNReal.add_ne_top.2 ⟨hQc, ENNReal.mul_ne_top ENNReal.ofReal_ne_top (FiniteSet.tsum_exp_siteNorm_lt_top (by norm_num)).ne⟩
  refine ⟨c, hc, hcQ, _, summable_majorant hgb hK hc hn hfin hq0 hqe hqs, fun R hR s hs P hP x a b => ?_⟩
  have hR0 : 0 < R := hR₀.1.trans_le hR.1
  have hJ := FlowEquations.isInteractionKernel_add (isInteractionKernel_cutKernel hε lam hR0) hQ0 hQe hQs hs.1
  have hB : Below (freeState g (-lam) (fun z => interactionKernel ε lam (cutKernel ε R) z + s * Q z) 0)
      (freeState g (-lam) (fun z => interactionKernel ε lam (cutKernel ε R₁) z + s₁ * Q z) 0) := fun κ _ _ h h0 x =>
    ⟨FlowEquations.free_nonneg hgb hJ h h0 x, FlowEquations.free_mono hgb hJ hK (fun z =>
      add_le_add (interactionKernel_mono hε lam hR0 hR.2 z) (mul_le_mul_of_nonneg_right hs.2 (hQ0 z))) h h0 x⟩
  have h2 : Even (Fintype.card (Fin (2 * n))) := by simp
  obtain ⟨h3, h4⟩ := pairs_le hB h2 x.1 a b
  obtain ⟨h5, h6⟩ := hB _ (FlowEquations.even_card_option₂ h2) (by simp) (attachSite (attachSite x.1 a) b)
  have hPq (z : Site) : |P z| ≤ q z := by
    rcases hP with rfl | rfl
    · rw [abs_of_nonneg (hQ0 z)]
      exact le_add_of_nonneg_right (hE z)
    · rw [abs_of_nonneg (flowKernel_nonneg hε hR0 z)]
      exact (hC R hR z).trans (le_add_of_nonneg_left (hQ0 z))
  simp only [insertedLaw, latticeLaw, interactionKernel_inserted]
  rw [abs_of_nonneg h3, abs_of_nonneg h5]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (hPq _) (add_le_add h4 h6) (add_nonneg h3 h5) (hq0 _)) (Real.exp_pos _).le

end Phi44Eps.Proofs
