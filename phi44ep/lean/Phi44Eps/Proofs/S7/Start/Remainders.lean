module

public import Phi44Eps.Proofs.S7.Start.Parameters
import Phi44Eps.Proofs.S7.Loops.Proof
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The remainders at a fixed length

Paper `paper/phi44eps.tex`, lines 1991–1995 (Step 5 of the proof of Lemma 7.5). With `γ = min(g,1)`, `V₂ - 6γ ∑_w ∏ G = O(γ²)` and `V₃ - T₃ = O(γ³)` in the weighted norm. The total masses give `g_R = γ R^ε + O(γ²)`, and then
`E_{4,R}` and `E_{6,R}` are of the orders `γ²` and `γ³`. The total mass of `E_{4,R}` is zero.
-/

@[expose] public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.FixedLength

/-! ### The ten splits and the twenty triples -/

theorem pairInf_compl {m : ℕ} {G : Site → ℝ} (hG : ∀ z, G (-z) = G z) (B : Finset (Fin m)) (x : Fin m → Site) : pairInf G Bᶜ x = pairInf G B x := by
  rw [pairInf, pairInf, ← (Equiv.prodComm Site Site).tsum_eq]
  refine tsum_congr fun p => ?_
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  rw [← hG (p.1 - p.2), neg_sub]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ B <;> simp [hi]

theorem sum_triples {f : Finset (Fin 6) → ℝ} (hf : ∀ B, f Bᶜ = f B) : ∑ B ∈ powersetCard 3 (univ : Finset (Fin 6)), f B = 2 * ∑ B ∈ tripleSplits, f B := by
  have e : (powersetCard 3 (univ : Finset (Fin 6))).filter (fun B => 0 ∈ B) = tripleSplits := by
    ext B
    simp [tripleSplits, mem_powersetCard]
  have h : ∑ B ∈ (powersetCard 3 (univ : Finset (Fin 6))).filter (fun B => ¬ 0 ∈ B), f B = ∑ B ∈ tripleSplits, f B := by
    refine sum_bij' (fun B _ => Bᶜ) (fun B _ => Bᶜ) (fun B hB => ?_) (fun B hB => ?_) (fun B _ => compl_compl B) (fun B _ => compl_compl B) fun B _ => (hf B).symm
    · simp only [mem_filter, mem_powersetCard, subset_univ, true_and] at hB
      simp [tripleSplits, card_compl, hB.1, hB.2]
    · simp only [tripleSplits, mem_filter, mem_univ, true_and] at hB
      simp [mem_powersetCard, card_compl, hB.1, hB.2]
  rw [← sum_filter_add_sum_filter_not _ (fun B => 0 ∈ B), e, h, two_mul]

/-! ### The trees of the running profile -/

variable {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}

theorem quarticTree_eq (x : Fin 4 → Site) : quarticTree ε g lam R x = (cutChi ε g lam R ^ 4)⁻¹ * starInf (twoPoint (cutLaw ε g lam R 0)) x := by
  rw [quarticTree, starShape, starInf, ← tsum_mul_left]
  refine tsum_congr fun w => ?_
  simp only [profileWeight, prod_div_distrib, prod_const, card_univ, Fintype.card_fin]
  rw [div_eq_inv_mul]

theorem sexticTree_eq (B : Finset (Fin 6)) (x : Fin 6 → Site) :
    sexticTree ε g lam R B x = (cutChi ε g lam R ^ 7)⁻¹ * pairInf (twoPoint (cutLaw ε g lam R 0)) B x := by
  rw [sexticTree, pairShape, pairInf, ← tsum_mul_left]
  refine tsum_congr fun p => ?_
  simp only [profileWeight, prod_div_distrib, prod_const, card_univ, Fintype.card_fin]
  rw [div_mul_div_comm, ← pow_succ', div_eq_inv_mul]

theorem twoPoint_neg (hp : IsFlowParam ε g lam) (hK : IsInteractionKernel (interactionKernel ε lam (cutKernel ε R))) (z : Site) :
    twoPoint (cutLaw ε g lam R 0) (-z) = twoPoint (cutLaw ε g lam R 0) z := by
  have h1 := pairMoment_free hp.2.2 hK 0 z
  have h2 := pairMoment_free hp.2.2 hK z 0
  rw [zero_sub] at h1
  rw [sub_zero] at h2
  rw [cutLaw, latticeLaw, ← h1, ← h2, pairMoment_comm]

/-! ### Four points -/

/-- `6 g_R` is the total mass of `μ_{2,R}`. -/
theorem coupling_mass (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) :
    shapeMass (shapeWeight ε g lam R : (Fin 4 → Site) → ℝ) = 6 * runningCoupling ε g lam R := (loopMasses ε g lam R hp hR hχ).2.2.2.2

theorem shapeWeight_four (x : Fin 4 → Site) :
    shapeWeight ε g lam R x = R ^ ε * (cutChi ε g lam R ^ 4)⁻¹ * signedCumulant (cutLaw ε g lam R 0) x := by
  have hα : ((2 : ℕ) : ℝ) * alphaExp ε - 3 * (((2 : ℕ) : ℝ) - 1) = ε := by unfold alphaExp; push_cast; ring
  rw [shapeWeight_fin (ε := ε) (g := g) (lam := lam) (R := R) 2, hα, div_eq_mul_inv]

theorem shapeWeight_six (hR : 0 < R) (x : Fin 6 → Site) :
    shapeWeight ε g lam R x = R ^ (-alphaExp ε) * (R ^ ε) ^ 2 * (cutChi ε g lam R ^ 6)⁻¹ * signedCumulant (cutLaw ε g lam R 0) x := by
  have hα : ((3 : ℕ) : ℝ) * alphaExp ε - 3 * (((3 : ℕ) : ℝ) - 1) = -alphaExp ε + ε * (2 : ℕ) := by unfold alphaExp; push_cast; ring
  rw [shapeWeight_fin (ε := ε) (g := g) (lam := lam) (R := R) 3, hα, Real.rpow_add hR, Real.rpow_mul hR.le, Real.rpow_natCast, div_eq_mul_inv]

variable {c C γ : ℝ}

/-- `g_R = γ R^ε + O(γ²)` (line 1993), from the total masses. -/
theorem coupling_sub (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) (hχ0 : 0 < cutChi ε g lam R) (hc : 0 ≤ c) (hC : 0 ≤ C)
    (hV : Summable fun x : PinnedFamily Site 4 => signedCumulant (cutLaw ε g lam R 0) x.1)
    (hS : Summable fun x : PinnedFamily Site 4 => starInf (twoPoint (cutLaw ε g lam R 0)) x.1)
    (h : SumBound c (fun x : Fin 4 → Site => signedCumulant (cutLaw ε g lam R 0) x - 6 * γ * starInf (twoPoint (cutLaw ε g lam R 0)) x) C) :
    |γ * R ^ ε - runningCoupling ε g lam R| ≤ R ^ ε * (cutChi ε g lam R ^ 4)⁻¹ * C := by
  obtain ⟨hG0, hG⟩ := twoPoint_cut hp hR hχ
  have h1 := (h.mass hc hC).2
  have h2 : shapeMass (fun x : Fin 4 → Site => signedCumulant (cutLaw ε g lam R 0) x - 6 * γ * starInf (twoPoint (cutLaw ε g lam R 0)) x) =
      ∑' x : PinnedFamily Site 4, signedCumulant (cutLaw ε g lam R 0) x.1 - 6 * γ * cutChi ε g lam R ^ 4 := by
    rw [← hG.tsum_eq, ← shapeMass_starInf hG0 hG.summable (by norm_num : 1 ≤ 4), shapeMass, shapeMass, ← tsum_mul_left]
    exact hV.tsum_sub (hS.mul_left _)
  have h3 : 6 * runningCoupling ε g lam R = R ^ ε * (cutChi ε g lam R ^ 4)⁻¹ * ∑' x : PinnedFamily Site 4, signedCumulant (cutLaw ε g lam R 0) x.1 := by
    rw [← coupling_mass hp hR hχ, shapeMass, ← tsum_mul_left]
    exact tsum_congr fun x => shapeWeight_four x.1
  rw [h2] at h1
  have hr : 0 < R ^ ε := Real.rpow_pos_of_pos hR _
  set V := ∑' x : PinnedFamily Site 4, signedCumulant (cutLaw ε g lam R 0) x.1
  have h4 : γ * R ^ ε - runningCoupling ε g lam R = -(R ^ ε * (cutChi ε g lam R ^ 4)⁻¹ * ((V - 6 * γ * cutChi ε g lam R ^ 4) / 6)) := by
    have h5 : cutChi ε g lam R ^ 4 * (cutChi ε g lam R ^ 4)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
    linear_combination (-1 / 6) * h3 - γ * R ^ ε * h5
  rw [h4, abs_neg, abs_mul, abs_of_pos (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
  linarith [abs_nonneg (V - 6 * γ * cutChi ε g lam R ^ 4)]

/-- The total mass of `E_{4,R}` is zero (line 1870). -/
theorem quarticRemainder_mass (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) (hχ0 : 0 < cutChi ε g lam R)
    (hV : Summable fun x : PinnedFamily Site 4 => signedCumulant (cutLaw ε g lam R 0) x.1)
    (hS : Summable fun x : PinnedFamily Site 4 => starInf (twoPoint (cutLaw ε g lam R 0)) x.1) :
    shapeMass (quarticRemainder ε g lam R : (Fin 4 → Site) → ℝ) = 0 := by
  obtain ⟨hG0, hG⟩ := twoPoint_cut hp hR hχ
  have h1 : shapeMass (quarticTree ε g lam R : (Fin 4 → Site) → ℝ) = 1 := by
    have h := shapeMass_starInf hG0 hG.summable (by norm_num : 1 ≤ 4)
    rw [hG.tsum_eq] at h
    simp only [shapeMass, quarticTree_eq] at h ⊢
    rw [tsum_mul_left, h, inv_mul_cancel₀ (by positivity)]
  have hs1 : Summable fun x : PinnedFamily Site 4 => shapeWeight ε g lam R x.1 := by
    simpa only [shapeWeight_four] using hV.mul_left (R ^ ε * (cutChi ε g lam R ^ 4)⁻¹)
  have hs2 : Summable fun x : PinnedFamily Site 4 => quarticTree ε g lam R x.1 := by
    simpa only [quarticTree_eq] using hS.mul_left (cutChi ε g lam R ^ 4)⁻¹
  have h2 : shapeMass (quarticRemainder ε g lam R : (Fin 4 → Site) → ℝ) = shapeMass (shapeWeight ε g lam R : (Fin 4 → Site) → ℝ) -
      6 * runningCoupling ε g lam R * shapeMass (quarticTree ε g lam R : (Fin 4 → Site) → ℝ) := by
    rw [shapeMass, shapeMass, shapeMass, ← tsum_mul_left]
    exact hs1.tsum_sub (hs2.mul_left _)
  rw [h2, h1, coupling_mass hp hR hχ, mul_one, sub_self]

theorem quarticRemainder_eq (x : Fin 4 → Site) :
    quarticRemainder ε g lam R x = R ^ ε * (cutChi ε g lam R ^ 4)⁻¹ *
        (signedCumulant (cutLaw ε g lam R 0) x - 6 * γ * starInf (twoPoint (cutLaw ε g lam R 0)) x) +
      6 * (cutChi ε g lam R ^ 4)⁻¹ * (γ * R ^ ε - runningCoupling ε g lam R) * starInf (twoPoint (cutLaw ε g lam R 0)) x := by
  rw [quarticRemainder, quarticTree_eq, shapeWeight_four]
  ring

/-! ### Six points -/

theorem sexticRemainder_eq (hp : IsFlowParam ε g lam) (hK : IsInteractionKernel (interactionKernel ε lam (cutKernel ε R))) (hR : 0 < R)
    (hχ0 : 0 < cutChi ε g lam R) (x : Fin 6 → Site) :
    sexticRemainder ε g lam R x = R ^ (-alphaExp ε) * (R ^ ε) ^ 2 * (cutChi ε g lam R ^ 6)⁻¹ *
        (signedCumulant (cutLaw ε g lam R 0) x -
          18 * γ ^ 2 * ∑ B ∈ powersetCard 3 (univ : Finset (Fin 6)), pairInf (twoPoint (cutLaw ε g lam R 0)) B x) +
      36 * R ^ (-alphaExp ε) * (cutChi ε g lam R ^ 6)⁻¹ * ((γ * R ^ ε - runningCoupling ε g lam R) * (γ * R ^ ε + runningCoupling ε g lam R)) *
        ∑ B ∈ tripleSplits, pairInf (twoPoint (cutLaw ε g lam R 0)) B x := by
  have h1 : cutChi ε g lam R * (cutChi ε g lam R ^ 7)⁻¹ = (cutChi ε g lam R ^ 6)⁻¹ := by field_simp
  rw [sexticRemainder, shapeWeight_six hR, scaledChi, sum_triples fun B => pairInf_compl (twoPoint_neg hp hK) B x]
  simp only [sexticTree_eq, ← mul_sum]
  linear_combination (-36 * R ^ (-alphaExp ε) * runningCoupling ε g lam R ^ 2 * ∑ B ∈ tripleSplits, pairInf (twoPoint (cutLaw ε g lam R 0)) B x) * h1

end Phi44Eps.Proofs.FixedLength
