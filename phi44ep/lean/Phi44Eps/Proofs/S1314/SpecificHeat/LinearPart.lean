module

public import Phi44Eps.Proofs.S9.LinearLoss.Truncate
public import Phi44Eps.Proofs.S10.Calculus.Tests
import Phi44Eps.Proofs.S1314.SpecificHeat.Expansion
import Phi44Eps.Proofs.S9.BackwardPath.Extension
import Phi44Eps.Proofs.S9.Extension.Main
import Phi44Eps.Proofs.S9.Transfer.LogZControl
import Phi44Eps.Proofs.S9.Transfer.Series

/-!
# The linear part of the derivative

Paper `paper/phi44eps.tex`, Proposition 14.5, Step 4 (lines 5394–5400). `linPart F w y = ∂²F(0)[w,δ_y]` is `v_R(y)`, up to the factor of `q_R`. Its pairing with a source is `∂²F(0)[w,k]` (`hasSum_linPart`), its sum is that of `∂²F(0)(0,x)`
over `x` if `∑ w = 1` (`hasSum_linPart_one`), and the part at distances larger than `ΛR` is small for large `Λ` (`exists_tail_le`): this replaces the reference of the paper to e.crit.inserted.
-/

public section

open MeasureTheory Finset Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.SpecificHeat

open LinearLoss KernelNorm BackPath

/-- `y ↦ ∂²F(0)[w,δ_y]`. -/
@[expose] noncomputable def linPart (F : SourceJet) (w : Field) (y : Site) : ℝ := jetSeries F 0 ![w, Pi.single y 1]

variable {ε R : ℝ} {F : SourceJet} {u : Space → ℝ} {B : ℝ}

/-- Every source is a function on `ℝ³` in units of `R`. -/
theorem exists_extension (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hR : 1 ≤ R) {k : Field} (hk : IsSource k) : ∃ f : Space → ℝ, IsC2Source f ∧ unitSource ε R f = k := by
  obtain ⟨C, hC⟩ := latticeExtension
  obtain ⟨E, h1, h2, -⟩ := hC ε hε R hR
  exact ⟨E k, (h2 k hk).1, h1 k⟩

theorem isSource_single (y : Site) : IsSource (Pi.single y 1 : Field) := ⟨1, fun x => by
  have h : 0 ≤ siteNorm x := norm_nonneg _
  by_cases hx : x = y
  · subst hx; simp [h]
  · simp only [Pi.single_eq_of_ne hx, abs_zero]; positivity⟩

section

variable (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (H : IsGoodJet ε R F) (hu : ContDiff ℝ 2 u) (hB : 0 ≤ B) (huj : ∀ z, HasJet (B * Real.exp (-‖z‖)) u z)
include hε H hu hB huj

private theorem summable_pair {k : Field} (hk : IsSource k) : Summable (jetTerm F 0 ![unitSource ε R u, k]) := by
  obtain ⟨f, hf, rfl⟩ := exists_extension hε H.one_le hk
  obtain ⟨K, -, h⟩ := exists_pair_order
  exact (h hε H hf hu hB ENNReal.toReal_nonneg huj (by rw [ENNReal.ofReal_toReal (H.norm 2 one_le_two).ne])).1

/-- The pairing of the linear part with a source. -/
theorem hasSum_linPart {k : Field} (hk : IsSource k) : HasSum (fun y => k y * linPart F (unitSource ε R u) y) (jetSeries F 0 ![unitSource ε R u, k]) := by
  have e (k : Field) : Transfer.snoc ![unitSource ε R u] k = ![unitSource ε R u, k] := by funext i; fin_cases i <;> rfl
  have h := Transfer.hasSum_grad (T := F) (h := 0) (v := ![unitSource ε R u]) (u := k) (by rw [e]; exact summable_pair hε H hu hB huj hk) fun y => by
    rw [e]; exact summable_pair hε H hu hB huj (isSource_single y)
  simp only [Transfer.grad, e] at h
  exact h

/-- The sum of the linear part. -/
theorem hasSum_linPart_one (hI : ∀ x y : Site, F 2 0 ![Pi.single x 1, Pi.single y 1] = F 2 0 ![Pi.single 0 1, Pi.single (y - x) 1]) {S : ℝ} (hS : HasSum (fun x : Site => F 2 0 ![Pi.single 0 1, Pi.single x 1]) S)
    (hw : HasSum (unitSource ε R u) 1) : HasSum (linPart F (unitSource ε R u)) S := by
  have h1 : IsSource (fun _ => 1 : Field) := ⟨1, fun x => by have : 0 ≤ siteNorm x := norm_nonneg _; simpa using this⟩
  have hs := summable_pair hε H hu hB huj h1
  have h2 := hasSum_linPart hε H hu hB huj h1
  simp only [one_mul] at h2
  have h3 : jetSeries F 0 ![unitSource ε R u, fun _ => 1] = S := by
    have h4 : Summable fun p : Site × Site => jetTerm F 0 ![unitSource ε R u, fun _ => 1] ((finTwoArrowEquiv Site).symm p) := (finTwoArrowEquiv Site).symm.summable_iff.2 hs
    rw [jetSeries, ← (finTwoArrowEquiv Site).symm.tsum_eq, h4.tsum_prod]
    have h5 (x : Site) : ∑' y : Site, jetTerm F 0 ![unitSource ε R u, fun _ => 1] ((finTwoArrowEquiv Site).symm (x, y)) = unitSource ε R u x * S := by
      have h6 (y : Site) : jetTerm F 0 ![unitSource ε R u, fun _ => 1] ((finTwoArrowEquiv Site).symm (x, y)) = unitSource ε R u x * F 2 0 ![Pi.single 0 1, Pi.single (y - x) 1] := by
        rw [jetTerm, Fin.prod_univ_two, ← hI]
        have e : (fun i : Fin 2 => (Pi.single ((finTwoArrowEquiv Site).symm (x, y) i) 1 : Field)) = ![Pi.single x 1, Pi.single y 1] := by funext i; fin_cases i <;> rfl
        rw [e]
        simp
      simp only [h6]
      rw [tsum_mul_left]
      congr 1
      rw [← hS.tsum_eq]
      exact (Equiv.subRight x).tsum_eq fun y => F 2 0 ![Pi.single 0 1, Pi.single y 1]
    exact (tsum_congr h5).trans (by rw [tsum_mul_right, hw.tsum_eq, one_mul])
  rwa [h3] at h2

end

/-- A function of growth `C(1+|z|)` that is at least `Λ` at distances larger than `PΛ`. -/
private theorem exists_outer : ∃ P C : ℝ, 0 < P ∧ 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L → ∃ f : Space → ℝ, IsC2Source f ∧ c2Amplitude f 0 ≤ C ∧ (∀ z, 0 ≤ f z) ∧ ∀ z, P * L < ‖z‖ → L ≤ f z := by
  obtain ⟨χ, hχ⟩ := Transfer.exists_cutoffProfile
  obtain ⟨P, hP1, hP0, hP⟩ := exists_profile_bound hχ
  refine ⟨P, 1 + P, by linarith, by linarith, fun L hL => ?_⟩
  have hL0 : 0 < L := by linarith
  let f : Space → ℝ := fun z => L * (1 - 1 * χ (L⁻¹ • z))
  have hc : ContDiff ℝ 2 fun z : Space => 1 * χ (L⁻¹ • z) := contDiff_const.mul (hχ.contDiff.comp (contDiff_id.const_smul _))
  have hf : ContDiff ℝ 2 f := contDiff_const.mul (contDiff_const.sub hc)
  have hjet (z : Space) : HasJet ((1 + P) * (1 + ‖z‖)) f z := by
    by_cases hz : ‖z‖ < L
    · refine (HasJet.of_eventually_zero ?_).mono (by have := norm_nonneg z; nlinarith)
      filter_upwards [(continuous_norm.tendsto z).eventually (eventually_lt_nhds hz)] with y hy
      have h : χ (L⁻¹ • y) = 1 := hχ.eq_one _ (by rw [norm_smul, norm_inv, Real.norm_of_nonneg hL0.le, inv_mul_le_iff₀ hL0, mul_one]; exact hy.le)
      simp only [f, h, mul_one, sub_self, mul_zero]
    · intro k hk
      have h1 := hP 1 ⟨zero_le_one, le_rfl⟩ L hL z k hk
      have hk' : (k : WithTop ℕ∞) ≤ 2 := by exact_mod_cast hk
      have e : f = L • ((fun _ => (1 : ℝ)) - fun z => 1 * χ (L⁻¹ • z)) := by funext z; simp [f]
      have h2 : ‖iteratedFDeriv ℝ k (fun _ : Space => (1 : ℝ)) z‖ ≤ 1 := by
        rcases Nat.eq_zero_or_pos k with rfl | hk0
        · simp
        · rw [iteratedFDeriv_const_of_ne hk0.ne']; simp
      have hd : ContDiff ℝ 2 ((fun _ => (1 : ℝ)) - fun z : Space => 1 * χ (L⁻¹ • z)) := contDiff_const.sub hc
      rw [e, iteratedFDeriv_const_smul_apply (hd.of_le hk').contDiffAt, iteratedFDeriv_sub_apply (contDiff_const.of_le hk').contDiffAt (hc.of_le hk').contDiffAt, norm_smul, Real.norm_of_nonneg hL0.le]
      calc _ ≤ L * (1 + P) := mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add h2 h1)) hL0.le
        _ ≤ _ := by nlinarith [not_lt.1 hz]
  refine ⟨f, ⟨hf, 1 + P, fun k hk i z => (abs_coordDeriv_le i f z).trans (hjet z k hk)⟩, c2Amplitude_le_of (by linarith) fun k hk i z => by rw [sub_zero]; exact (abs_coordDeriv_le i f z).trans (hjet z k hk), fun z => ?_, fun z hz => ?_⟩
  · have := hχ.mem_Icc (L⁻¹ • z)
    exact mul_nonneg hL0.le (by linarith [this.2])
  · have : χ (L⁻¹ • z) = 0 := hP0 _ (by rw [norm_smul, norm_inv, Real.norm_of_nonneg hL0.le, lt_inv_mul_iff₀ hL0]; linarith)
    simp [f, this]

/-- **The linear part is small at large distances**: the sum over `|y| > PΛR` is at most `C B [F]_{2,R} R^{(3+α)/2}/Λ`. -/
theorem exists_tail_le : ∃ P K : ℝ, 0 < P ∧ 0 ≤ K ∧ ∀ {ε R : ℝ} {F : SourceJet}, ε ∈ Set.Icc (0 : ℝ) (1 / 5) → IsGoodJet ε R F → ∀ {u : Space → ℝ} {B G : ℝ}, ContDiff ℝ 2 u → 0 ≤ B → 0 ≤ G → (∀ z, HasJet (B * Real.exp (-‖z‖)) u z) →
    jetNorm ε R F 2 ≤ ENNReal.ofReal G → (∀ y, 0 ≤ linPart F (unitSource ε R u) y) → ∀ L : ℝ, 1 ≤ L → ∀ s : Finset Site, (∀ y ∈ s, P * L * R < siteNorm y) →
      ∑ y ∈ s, linPart F (unitSource ε R u) y ≤ K * B * G * R ^ ((3 + alphaExp ε) / 2) / L := by
  obtain ⟨P, C, hP, hC, h⟩ := exists_outer
  obtain ⟨K, hK, key⟩ := exists_pair_order
  refine ⟨P, K * (1 + C) ^ 81, hP, by positivity, ?_⟩
  intro ε R F hε H u B G hu hB hG huj hF hpos L hL s hs
  obtain ⟨f, hf, hfa, hf0, hfL⟩ := h L hL
  have hR0 := one_pos.trans_le H.one_le
  have hL0 : 0 < L := by linarith
  have h1 := (key hε H hf hu hB hG huj hF).2
  have h2 := hasSum_linPart hε H hu hB huj (Transfer.isSource_unitSource (ε := ε) H.one_le hf)
  set S := R ^ ((3 + alphaExp ε) / 2) with hS
  have hS0 : 0 < S := Real.rpow_pos_of_pos hR0 _
  have hinv : R ^ (-((3 + alphaExp ε) / 2)) = S⁻¹ := Real.rpow_neg hR0.le _
  have h3 : ∑ y ∈ s, S⁻¹ * L * linPart F (unitSource ε R u) y ≤ jetSeries F 0 ![unitSource ε R u, unitSource ε R f] := by
    refine (sum_le_sum fun y hy => ?_).trans (sum_le_hasSum s (fun y _ => mul_nonneg (mul_nonneg (Real.rpow_nonneg hR0.le _) (hf0 _)) (hpos y)) h2)
    refine mul_le_mul_of_nonneg_right ?_ (hpos y)
    rw [hinv]
    refine mul_le_mul_of_nonneg_left (hfL _ ?_) (inv_nonneg.2 hS0.le)
    rw [scaledSite, norm_smul, norm_inv, Real.norm_of_nonneg hR0.le, lt_inv_mul_iff₀ hR0]
    have := hs y hy
    rw [siteNorm] at this
    linarith
  rw [← mul_sum] at h3
  have h4 : (1 + c2Amplitude f 0) ^ 81 ≤ (1 + C) ^ 81 := pow_le_pow_left₀ (by linarith [c2Amplitude_nonneg f 0]) (by linarith) _
  have h5 : S⁻¹ * L * ∑ y ∈ s, linPart F (unitSource ε R u) y ≤ K * B * G * (1 + C) ^ 81 := h3.trans ((le_abs_self _).trans (h1.trans (mul_le_mul_of_nonneg_left h4 (by positivity))))
  rw [le_div_iff₀ hL0]
  calc _ = S * (S⁻¹ * L * ∑ y ∈ s, linPart F (unitSource ε R u) y) := by field_simp
    _ ≤ S * (K * B * G * (1 + C) ^ 81) := mul_le_mul_of_nonneg_left h5 hS0.le
    _ = _ := by ring

end Phi44Eps.Proofs.SpecificHeat
