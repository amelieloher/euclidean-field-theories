module

public import Phi44Eps.Statements.S7.FlowStatements
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.S5.FreeInequalities.Inequalities
import Phi44Eps.Proofs.S5.FreeInequalities.Invariant
import Phi44Eps.Proofs.S5.FreeLaws.Embed
import Phi44Eps.Proofs.S5.FreeState.Main
import Phi44Eps.Proofs.S5.Sources.Decay
import Phi44Eps.Proofs.S7.Flow.Box
import Phi44Eps.Proofs.S7.Flow.PinnedSums
import Phi44Eps.Proofs.S7.Flow.Signs
import Phi44Eps.Proofs.S7.Flow.TwoPoint
import Phi44Eps.Proofs.S7.Running.Joins
import Phi44Eps.Proofs.S7.Series.Kernel

/-!
# The sums of the cumulants of `E_R`

Paper `paper/phi44eps.tex`, lines 1748–1758. For `n = 1` the products in e.flow.insertion are `G(x₁-a) G(x₂-b)` and `G(x₂-a) G(x₁-b)`, and `V₂(x₁,x₂,a,b)` is at most their sum by e.ferro.leb. Summed over the
configurations and against `K_R`, the products give `2χ_R²` for `n = 1` and `8 χ_R ∑ V₂` for `n = 2`. No susceptibility has to be finite here: a real sum of nonnegative numbers is `ENNReal.toReal` of their sum.
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.FlowRunning

open FlowEquations

variable {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}

theorem smoothingKernel_neg (R : ℝ) (x : Site) : smoothingKernel R (-x) = smoothingKernel R x := by
  have h (p : Space) : momentumDot p (-x) = -momentumDot p x := by simp [momentumDot]
  simp only [smoothingKernel, heatKernel, laplaceKernel, h, Real.cos_neg]

theorem smoothingKernel_nonneg (R : ℝ) (x : Site) : 0 ≤ smoothingKernel R x := FlowSeries.smoothingKernel_nonneg R x

private theorem kernel (hp : IsFlowParam ε g lam) (hR : 0 < R) : IsInteractionKernel (interactionKernel ε lam (cutKernel ε R)) :=
  FlowSeries.isInteractionKernel_cutKernel ⟨hp.1, hp.2.1.trans (by norm_num)⟩ lam hR

theorem cumulant_nonneg (hp : IsFlowParam ε g lam) (hR : 0 < R) (κ : Type) [Fintype κ] [DecidableEq κ] (h2 : Even (Fintype.card κ)) (h0 : 0 < Fintype.card κ)
    (x : κ → Site) : 0 ≤ signedCumulant (cutLaw ε g lam R 0) x := free_nonneg hp.2.2 (kernel hp hR) h2 h0 x

private theorem invariant (hp : IsFlowParam ε g lam) (hR : 0 < R) : IsInvariant (cutLaw ε g lam R 0) := by
  intro κ _ _ x a
  have hJ := kernel hp hR
  have h : (cutLaw ε g lam R 0).map (fun φ x => φ (x + a)) = cutLaw ε g lam R 0 :=
    (freeStateInvariant.1 g (-lam) _ 0 hp.2.2 hJ le_rfl (freeStateLimit g (-lam) _ hp.2.2 hJ).1).1 a
  have h1 := FreeLaws.signedCumulant_map (cutLaw ε g lam R 0) (fun z : Site => z + a) x
  rw [h] at h1
  exact h1.symm

theorem pairMoment_cut (hp : IsFlowParam ε g lam) (hR : 0 < R) (x y : Site) : pairMoment (cutLaw ε g lam R 0) x y = twoPoint (cutLaw ε g lam R 0) (y - x) :=
  Sources.pairMoment_freeState_eq hp.2.2 (kernel hp hR) x y

theorem cumulant_pair (hp : IsFlowParam ε g lam) (hR : 0 < R) (x : Fin 2 → Site) :
    signedCumulant (cutLaw ε g lam R 0) x = pairMoment (cutLaw ε g lam R 0) (x 0) (x 1) := free_pair hp.2.2 (kernel hp hR) x

theorem twoPoint_nonneg (hp : IsFlowParam ε g lam) (hR : 0 < R) (x : Site) : 0 ≤ twoPoint (cutLaw ε g lam R 0) x :=
  Sources.pairMoment_freeState_nonneg hp.2.2 (kernel hp hR) 0 x

theorem insertionPairs_nonneg (hp : IsFlowParam ε g lam) (hR : 0 < R) {ι : Type} [Fintype ι] [DecidableEq ι] (h2 : Even (Fintype.card ι)) (x : ι → Site) (a b : Site) :
    0 ≤ insertionPairs (cutLaw ε g lam R 0) x a b :=
  sum_nonneg fun B hB => mul_nonneg (cumulant_nonneg hp hR (Option B) (even_card_option (mem_filter.1 hB).2 (Fintype.card_coe B)) (by simp) _)
    (cumulant_nonneg hp hR (Option (Bᶜ : Finset ι)) (even_card_option (odd_compl h2 (mem_filter.1 hB).2) (Fintype.card_coe _)) (by simp) _)

/-! ### The configurations of two points -/

private theorem pair_of_bijective (hp : IsFlowParam ε g lam) (hR : 0 < R) {κ : Type} [Fintype κ] [DecidableEq κ] {e : Fin 2 → κ} (he : Function.Bijective e) (v : κ → Site) :
    signedCumulant (cutLaw ε g lam R 0) v = pairMoment (cutLaw ε g lam R 0) (v (e 0)) (v (e 1)) := by
  rw [← signedCumulant_comp_equiv _ (Equiv.ofBijective e he), cumulant_pair hp hR]
  rfl

private theorem odd_two : ({B : Finset (Fin 2) | Odd #B} : Finset (Finset (Fin 2))) = {{0}, {1}} := by decide

/-- The products in e.flow.insertion for `n = 1`. -/
theorem insertionPairs_two (hp : IsFlowParam ε g lam) (hR : 0 < R) (x : Fin 2 → Site) (a b : Site) :
    insertionPairs (cutLaw ε g lam R 0) x a b = pairMoment (cutLaw ε g lam R 0) (x 0) a * pairMoment (cutLaw ε g lam R 0) (x 1) b +
      pairMoment (cutLaw ε g lam R 0) (x 1) a * pairMoment (cutLaw ε g lam R 0) (x 0) b := by
  have h01 : ({0} : Finset (Fin 2)) ≠ {1} := by decide
  rw [insertionPairs, odd_two, sum_pair h01,
    pair_of_bijective hp hR (e := (![some ⟨0, by decide⟩, none] : Fin 2 → Option ({0} : Finset (Fin 2)))) (by decide),
    pair_of_bijective hp hR (e := (![some ⟨1, by decide⟩, none] : Fin 2 → Option (({0} : Finset (Fin 2))ᶜ : Finset (Fin 2)))) (by decide),
    pair_of_bijective hp hR (e := (![some ⟨1, by decide⟩, none] : Fin 2 → Option ({1} : Finset (Fin 2)))) (by decide),
    pair_of_bijective hp hR (e := (![some ⟨0, by decide⟩, none] : Fin 2 → Option (({1} : Finset (Fin 2))ᶜ : Finset (Fin 2)))) (by decide)]
  rfl

theorem cumulant_four (μ : Measure Field) (x : Fin 2 → Site) (a b : Site) :
    signedCumulant μ (attachSite (attachSite x a) b) = signedCumulant μ ![x 0, x 1, a, b] := by
  have he : Function.Bijective (![some (some 0), some (some 1), some none, none] : Fin 4 → Option (Option (Fin 2))) := by decide
  rw [← signedCumulant_comp_equiv μ (Equiv.ofBijective _ he)]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- e.ferro.leb: `V₂(x₁,x₂,a,b)` is at most the sum of the products. -/
theorem cumulant_four_le (hp : IsFlowParam ε g lam) (hR : 0 < R) (x : Fin 2 → Site) (a b : Site) :
    signedCumulant (cutLaw ε g lam R 0) (attachSite (attachSite x a) b) ≤ insertionPairs (cutLaw ε g lam R 0) x a b := by
  rw [cumulant_four, insertionPairs_two hp hR]
  refine (((freeStateInequalities g (-lam) _ hp.2.2 (kernel hp hR)).2.lebowitz ![x 0, x 1, a, b]).2).trans_eq ?_
  change pairMoment (cutLaw ε g lam R 0) (x 0) a * pairMoment (cutLaw ε g lam R 0) (x 1) b +
    pairMoment (cutLaw ε g lam R 0) (x 0) b * pairMoment (cutLaw ε g lam R 0) (x 1) a = _
  rw [mul_comm (pairMoment _ (x 0) b)]

/-! ### The sums -/

/-- `∑_{x₂,…,x_{2n}} V_n(0,x₂,…,x_{2n})`. -/
@[expose] noncomputable def cumulantSum (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) (n : ℕ) (R : ℝ) : ℝ := ∑' x : PinnedFamily Site (2 * n), signedCumulant (cutLaw ε g lam R 0) x.1

/-- `∑_{x₂,…,x_{2n}} ∑_{a,b} K_R(a-b) ∑_B V(B ∪ {a}) V(Bᶜ ∪ {b})`. -/
@[expose] noncomputable def pairSum (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) (n : ℕ) (R : ℝ) : ℝ :=
  ∑' t : PinnedFamily Site (2 * n) × Site × Site, smoothingKernel R (t.2.1 - t.2.2) * insertionPairs (cutLaw ε g lam R 0) t.1.1 t.2.1 t.2.2

private theorem tsum_eq_toReal {T : Type} {f : T → ℝ} (h : ∀ t, 0 ≤ f t) : ∑' t, f t = (∑' t, ENNReal.ofReal (f t)).toReal := by
  rw [ENNReal.tsum_toReal_eq fun _ => ENNReal.ofReal_ne_top]
  exact tsum_congr fun t => (ENNReal.toReal_ofReal (h t)).symm

private theorem cumulantSum_eq (hp : IsFlowParam ε g lam) (hR : 0 < R) {n m : ℕ} (hn : 1 ≤ n) (hm : 2 * n = m + 1) :
    cumulantSum ε g lam n R = (cumulantNorm (cutLaw ε g lam R 0) m).toReal := by
  rw [cumulantSum, tsum_eq_toReal fun x => cumulant_nonneg hp hR _ (by simp) (by simp; omega) _,
    tsum_pinnedFamily (by omega) fun x : Fin (2 * n) → Site => ENNReal.ofReal (signedCumulant (cutLaw ε g lam R 0) x), tsum_fixed (invariant hp hR) _ (m := m) (by simp [hm])]

private theorem norm_one (hp : IsFlowParam ε g lam) (hR : 0 < R) : cumulantNorm (cutLaw ε g lam R 0) 1 = cutSusceptibility ε g lam R := by
  rw [cumulantNorm_one (cumulant_pair hp hR)]
  have h (a : Site) : ∑' y, ENNReal.ofReal (pairMoment (cutLaw ε g lam R 0) a y) = cutSusceptibility ε g lam R := by
    simp only [pairMoment_cut hp hR]
    exact (Equiv.subRight a).tsum_eq fun z => ENNReal.ofReal (twoPoint (cutLaw ε g lam R 0) z)
  simp only [h, iSup_const]

/-- `χ_R` is the sum of `V₁`. -/
theorem cumulantSum_one (hp : IsFlowParam ε g lam) (hR : 0 < R) : cumulantSum ε g lam 1 R = cutChi ε g lam R := by
  rw [cumulantSum_eq hp hR le_rfl (m := 1) rfl, norm_one hp hR, cutChi]

private theorem pairSum_eq (hp : IsFlowParam ε g lam) (hR : 0 < R) {n : ℕ} (hn : 1 ≤ n) :
    pairSum ε g lam n R = (∑ B : Finset (Fin (2 * n)) with Odd #B, cumulantNorm (cutLaw ε g lam R 0) #B * cumulantNorm (cutLaw ε g lam R 0) #Bᶜ).toReal := by
  have hK : ∑' z, ENNReal.ofReal (smoothingKernel R z) = 1 := by
    have h := Kernels.hasSum_heatKernel (sq_nonneg R)
    have h1 := ENNReal.ofReal_tsum_of_nonneg (smoothingKernel_nonneg R) h.summable
    rw [← h1, show ∑' z, smoothingKernel R z = 1 from h.tsum_eq, ENNReal.ofReal_one]
  have h2 : Even (Fintype.card (Fin (2 * n))) := by simp
  have h3 (t : PinnedFamily Site (2 * n) × Site × Site) : 0 ≤ insertionPairs (cutLaw ε g lam R 0) t.1.1 t.2.1 t.2.2 := insertionPairs_nonneg hp hR h2 _ _ _
  rw [pairSum, tsum_eq_toReal fun t => mul_nonneg (smoothingKernel_nonneg R _) (h3 t),
    tsum_pairs (invariant hp hR) (cumulant_nonneg hp hR) (smoothingKernel_nonneg R) (smoothingKernel_neg R) hn]
  simp only [hK, one_mul]

/-- For `n = 1` the products sum up to `2χ_R²`. -/
theorem pairSum_one (hp : IsFlowParam ε g lam) (hR : 0 < R) : pairSum ε g lam 1 R = 2 * cutChi ε g lam R ^ 2 := by
  have h : ∀ B : Finset (Fin (2 * 1)), Odd #B → #B = 1 ∧ #Bᶜ = 1 := by decide
  have hc : #({B | Odd #B} : Finset (Finset (Fin (2 * 1)))) = 2 := by decide
  rw [pairSum_eq hp hR le_rfl, sum_congr rfl fun B hB => by rw [(h B (mem_filter.1 hB).2).1, (h B (mem_filter.1 hB).2).2], sum_const, hc, norm_one hp hR,
    nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, cutChi]
  norm_num
  ring

/-- For `n = 2` the products sum up to `8χ_R ∑ V₂`. -/
theorem pairSum_two (hp : IsFlowParam ε g lam) (hR : 0 < R) : pairSum ε g lam 2 R = 8 * (cutChi ε g lam R * cumulantSum ε g lam 2 R) := by
  have h : ∀ B : Finset (Fin (2 * 2)), Odd #B → #B = 1 ∧ #Bᶜ = 3 ∨ #B = 3 ∧ #Bᶜ = 1 := by decide
  have hc : #({B | Odd #B} : Finset (Finset (Fin (2 * 2)))) = 8 := by decide
  have h1 (B : Finset (Fin (2 * 2))) (hB : B ∈ ({B | Odd #B} : Finset (Finset (Fin (2 * 2))))) :
      cumulantNorm (cutLaw ε g lam R 0) #B * cumulantNorm (cutLaw ε g lam R 0) #Bᶜ = cumulantNorm (cutLaw ε g lam R 0) 1 * cumulantNorm (cutLaw ε g lam R 0) 3 := by
    rcases h B (mem_filter.1 hB).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, mul_comm]
  rw [pairSum_eq hp hR (by norm_num), sum_congr rfl h1, sum_const, hc, norm_one hp hR, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, cutChi,
    cumulantSum_eq hp hR (n := 2) (by norm_num) (m := 3) rfl]
  norm_num

/-- `g_R = R^ε/(6χ_R⁴) ∑ V₂` (e.gR). -/
theorem coupling_eq (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ) : runningCoupling ε g lam R = R ^ ε / (6 * cutChi ε g lam R ^ 4) * cumulantSum ε g lam 2 R := by
  have h (x : Fin 4 → Site) : signedCumulant (cutLaw ε g lam R 0) x = -jointCumulant (cutLaw ε g lam R 0) fun i φ => φ (x i) := by
    simp [signedCumulant]
  have h1 : cumulantSum ε g lam 2 R = ∑' x : PinnedFamily Site 4, signedCumulant (cutLaw ε g lam R 0) x.1 := rfl
  rw [h1, runningCoupling]
  simp only [h, tsum_neg]
  ring

end Phi44Eps.Proofs.FlowRunning
