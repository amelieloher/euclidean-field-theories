module

public import Phi44Eps.Proofs.S10.LateLaw.Sums
import Phi44Eps.Proofs.S7.Bounds.KernelMoments
import Phi44Eps.Proofs.S7.Bounds.Numbers
import Phi44Eps.Proofs.S7.Bounds.Operations
import Phi44Eps.Proofs.S7.Bounds.Quartic
import Phi44Eps.Proofs.S7.Running.Sums
import Phi44Eps.Proofs.S10.LatticeOperations.Pinned

/-!
# The measures of Section 7 at one length

Paper `paper/phi44eps.tex`, lines 3656–3667. For a law in the range of Lemma 7.11 the sums with the weight `(1 + diam)^400` are bounded by powers of the coupling: `P_R` by `C`, `η_R` by `C g_R`, `μ_{n,R}` by
`C g_R^{n-1}`, `E_{4,R}` by `C g_R`, `E_{6,R}` by `C g_R²`, and the forcing of `E_{4,R}` by `C g_R²`.
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.LateFixed

open Present KernelNorm

variable {ε : ℝ} {g : ℝ≥0∞} {lam R r₀ θ R₁ : ℝ}

/-- The bounds at one length. -/
structure Sizes (C : ℝ≥0∞) (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ) : Prop where
  profile : siteSum R (profileWeight ε g lam R) ≤ C
  jump : siteSum R (jumpWeight ε g lam R) ≤ C
  defect : siteSum R (profileDefect ε g lam R) ≤ C * ENNReal.ofReal (runningCoupling ε g lam R)
  shape : ∀ n : ℕ, 2 ≤ n → n ≤ 4 → shapeSum R (shapeWeight ε g lam R : (Fin (2 * n) → Site) → ℝ) ≤ C * ENNReal.ofReal (runningCoupling ε g lam R) ^ (n - 1)
  quartic : shapeSum R (quarticRemainder ε g lam R : (Fin 4 → Site) → ℝ) ≤ C * ENNReal.ofReal (runningCoupling ε g lam R)
  sextic : shapeSum R (sexticRemainder ε g lam R) ≤ C * ENNReal.ofReal (runningCoupling ε g lam R) ^ 2
  forcing : shapeSum R (quarticForcing ε g lam R) ≤ C * ENNReal.ofReal (runningCoupling ε g lam R) ^ 2

/-! ### Displacements -/

private theorem pow_add_le {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : (s + t) ^ 400 ≤ 3 ^ 400 * s ^ 400 + 3 ^ 400 * t ^ 400 := by
  have h := three_add_pow_le 400 hs ht le_rfl
  rw [add_zero, zero_pow (by norm_num), add_zero, mul_add] at h
  exact h

private theorem siteWeight_le (hR : 0 < R) (y : Site) : siteWeight R y ≤ ENNReal.ofReal (3 ^ 400) * (1 + ENNReal.ofReal (R⁻¹ ^ 400) * ENNReal.ofReal (siteNorm y ^ 400)) := by
  have h := pow_add_le zero_le_one (norm_nonneg (scaledSite R y))
  rw [siteWeight]
  refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
  rw [one_pow, ← mul_add, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add zero_le_one (pow_nonneg (norm_nonneg _) _), ENNReal.ofReal_one, norm_scaled hR, mul_pow,
    ENNReal.ofReal_mul (by positivity)]

private theorem siteSum_le (hR : 0 < R) {q : Site → ℝ} (hq : ∀ x, 0 ≤ q x) (h1 : HasSum q 1) {C : ℝ} (h : siteMoment q 400 ≤ ENNReal.ofReal (C * R ^ 400)) :
    siteSum R q ≤ ENNReal.ofReal (3 ^ 400) * (1 + ENNReal.ofReal C) := by
  have h2 (y : Site) : ENNReal.ofReal |q y| * siteWeight R y ≤
      ENNReal.ofReal (3 ^ 400) * (ENNReal.ofReal (q y) + ENNReal.ofReal (R⁻¹ ^ 400) * (ENNReal.ofReal (q y) * ENNReal.ofReal (siteNorm y ^ 400))) := by
    rw [abs_of_nonneg (hq y)]
    exact (mul_le_mul' le_rfl (siteWeight_le hR y)).trans_eq (by ring)
  refine (ENNReal.tsum_le_tsum h2).trans ?_
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_add, ENNReal.tsum_mul_left]
  refine mul_le_mul' le_rfl (add_le_add ?_ ?_)
  · rw [← ENNReal.ofReal_tsum_of_nonneg hq h1.summable, h1.tsum_eq, ENNReal.ofReal_one]
  · refine (mul_le_mul' le_rfl h).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity), mul_left_comm, ← mul_pow, inv_mul_cancel₀ hR.ne', one_pow, mul_one]

private theorem exists_profile (hθ : SmallLoops θ) (h1 : 1 ≤ r₀) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {ε : ℝ} {g : ℝ≥0∞} {lam R₁ : ℝ}, InRange θ r₀ ε g lam R₁ → ∀ R ∈ Set.Icc r₀ R₁,
    siteSum R (profileWeight ε g lam R) ≤ C ∧ siteSum R (jumpWeight ε g lam R) ≤ C := by
  obtain ⟨P, hP, hprof⟩ := exists_profile_moment hθ h1 400
  obtain ⟨D, hD, hker⟩ := exists_kernel_moment 400
  refine ⟨ENNReal.ofReal (3 ^ 400) * (1 + ENNReal.ofReal (P + (3 ^ 400 * P + 3 ^ 400 * D))),
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.ofReal_ne_top⟩), fun {ε g lam R₁} hh R hR => ?_⟩
  obtain ⟨hR1, -, -, hs, -⟩ := hh.at hθ h1 hR
  have hR0 : 0 < R := one_pos.trans_le hR1
  have hK0 := FlowRunning.smoothingKernel_nonneg R
  constructor
  · refine (siteSum_le hR0 hs.profile.1 hs.profile.2 (hprof hh R hR)).trans (mul_le_mul' le_rfl (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_)))
    exact le_add_of_nonneg_right (by positivity)
  · refine (siteSum_le hR0 (siteConv_nonneg hs.profile.1 hK0) (hasSum_siteConv hs.profile.1 hK0 hs.profile.2 (hasSum_kernel R)) (C := 3 ^ 400 * P + 3 ^ 400 * D) ?_).trans
      (mul_le_mul' le_rfl (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left hP.le))))
    refine (siteMoment_conv_le hs.profile.1 hK0 hs.profile.2 (hasSum_kernel R) (by positivity) (by positivity) fun s t => pow_add_le).trans ?_
    refine (add_le_add (mul_le_mul' le_rfl (hprof hh R hR)) (mul_le_mul' le_rfl (hker R hR1))).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity), add_mul, mul_assoc, mul_assoc]

/-! ### Cumulants and contacts -/

/-- The sums of `μ_{n,R}` against the size of some of the points. -/
private theorem exists_shape (hθ : SmallLoops θ) (h1 : 1 ≤ r₀) (m : ℕ) (hm : 0 < m) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {ε : ℝ} {g : ℝ≥0∞} {lam R₁ : ℝ}, InRange θ r₀ ε g lam R₁ → ∀ R ∈ Set.Icc r₀ R₁,
    ∀ n : ℕ, 2 ≤ n → n ≤ 4 → ∀ (κ : Type) [Fintype κ] [DecidableEq κ], Fintype.card κ = 2 * n → ∀ (k₀ : κ) (e : Fin m → κ),
      ∑' y : Pin k₀, ENNReal.ofReal (shapeWeight ε g lam R y.1) * shapeSize R (fun i => y.1 (e i)) ≤ C * ENNReal.ofReal (runningCoupling ε g lam R) ^ (n - 1) := by
  obtain ⟨A, hA, hmass⟩ := exists_order_bound hθ h1 4 0
  obtain ⟨B, hB, hmom⟩ := exists_order_bound hθ h1 4 400
  refine ⟨ENNReal.ofReal (3 ^ 400) * (ENNReal.ofReal A + m * (m * ENNReal.ofReal B)), ?_, fun {ε g lam R₁} hh R hR n hn hn4 κ _ _ hκ k₀ e => ?_⟩
  · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top (ENNReal.natCast_ne_top m) (ENNReal.mul_ne_top (ENNReal.natCast_ne_top m) ENNReal.ofReal_ne_top)⟩)
  obtain ⟨hR1, -, -, -, hg, -⟩ := hh.at hθ h1 hR
  have hR0 : 0 < R := one_pos.trans_le hR1
  set γ := runningCoupling ε g lam R with hγ
  have h2 (y : Pin k₀) : ENNReal.ofReal (shapeWeight ε g lam R y.1) * shapeSize R (fun i => y.1 (e i)) ≤ ENNReal.ofReal (3 ^ 400) * (ENNReal.ofReal (shapeWeight ε g lam R y.1) +
      ∑ i, ∑ j, ENNReal.ofReal (R⁻¹ ^ 400) * (ENNReal.ofReal (shapeWeight ε g lam R y.1) * ENNReal.ofReal (siteNorm (y.1 (e i) - y.1 (e j)) ^ 400))) := by
    refine (mul_le_mul' le_rfl (shapeSize_le_dist hm hR0 _)).trans_eq ?_
    rw [mul_left_comm, mul_add, mul_one, mul_sum]
    congr 2
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => mul_left_comm _ _ _
  refine (ENNReal.tsum_le_tsum h2).trans ?_
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_add, Summable.tsum_finsetSum fun _ _ => ENNReal.summable, mul_assoc]
  refine mul_le_mul' le_rfl ?_
  have h3 : ∑' y : Pin k₀, ENNReal.ofReal (shapeWeight ε g lam R y.1) ≤ ENNReal.ofReal A * ENNReal.ofReal γ ^ (n - 1) := by
    have h := hmass n hn hn4 hh R hR κ hκ k₀ k₀ k₀
    rwa [pairSum_zero, pow_zero, one_mul, ENNReal.ofReal_mul hA.le, ENNReal.ofReal_pow hg.le] at h
  have h4 (i j : Fin m) : ∑' y : Pin k₀, ENNReal.ofReal (R⁻¹ ^ 400) * (ENNReal.ofReal (shapeWeight ε g lam R y.1) * ENNReal.ofReal (siteNorm (y.1 (e i) - y.1 (e j)) ^ 400)) ≤
      ENNReal.ofReal B * ENNReal.ofReal γ ^ (n - 1) := by
    rw [ENNReal.tsum_mul_left]
    refine (mul_le_mul' le_rfl (hmom n hn hn4 hh R hR κ hκ k₀ (e i) (e j))).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow hg.le, ← ENNReal.ofReal_mul hB.le]
    congr 1
    rw [mul_left_comm, ← mul_assoc (R⁻¹ ^ 400), ← mul_pow, inv_mul_cancel₀ hR0.ne', one_pow, one_mul]
  rw [add_mul]
  refine add_le_add h3 ?_
  have h5 (i : Fin m) : ∑' y : Pin k₀, ∑ j, ENNReal.ofReal (R⁻¹ ^ 400) * (ENNReal.ofReal (shapeWeight ε g lam R y.1) * ENNReal.ofReal (siteNorm (y.1 (e i) - y.1 (e j)) ^ 400)) ≤
      m * (ENNReal.ofReal B * ENNReal.ofReal γ ^ (n - 1)) := by
    rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
    exact (sum_le_card_nsmul univ _ _ fun j _ => h4 i j).trans_eq (by rw [card_univ, Fintype.card_fin, nsmul_eq_mul])
  refine (sum_le_card_nsmul univ _ _ fun i _ => h5 i).trans_eq ?_
  rw [card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private theorem contact_nonneg (hp : IsFlowParam ε g lam) (hR : 0 < R) {m n : ℕ} (hn : 1 ≤ n) (hm : m + 2 = 2 * n) (x : Fin m → Site) :
    0 ≤ contactShape R (shapeWeight ε g lam R) x :=
  tsum_nonneg fun p => mul_nonneg (mul_nonneg (by positivity) (FlowRunning.smoothingKernel_nonneg R _)) (shapeWeight_nonneg hp hR hn (by simp [hm]) _)

/-- The contact of `μ_{n,R}`, with `m = 2n - 2` points. -/
private theorem exists_contact (hθ : SmallLoops θ) (h1 : 1 ≤ r₀) (m : ℕ) (hm : 0 < m) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {ε : ℝ} {g : ℝ≥0∞} {lam R₁ : ℝ}, InRange θ r₀ ε g lam R₁ → ∀ R ∈ Set.Icc r₀ R₁,
    ∀ n : ℕ, 2 ≤ n → n ≤ 4 → m + 2 = 2 * n → shapeSum R (contactShape R (shapeWeight ε g lam R) : (Fin m → Site) → ℝ) ≤ C * ENNReal.ofReal (runningCoupling ε g lam R) ^ (n - 1) := by
  obtain ⟨D, hD, hker⟩ := exists_scaledKernel_bound
  obtain ⟨C, hC, hshape⟩ := exists_shape hθ h1 m hm
  refine ⟨ENNReal.ofReal D * C, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC, fun {ε g lam R₁} hh R hR n hn hn4 hmn => ?_⟩
  obtain ⟨hR1, -⟩ := hh.at hθ h1 hR
  have hR0 : 0 < R := one_pos.trans_le hR1
  have hcard : Fintype.card (Option (Option (Fin m))) = 2 * n := by simp [hmn]
  rw [shapeSum, tsum_pinned hm fun x => ENNReal.ofReal |contactShape R (shapeWeight ε g lam R) x| * shapeSize R x, mul_assoc]
  simp only [abs_of_nonneg (contact_nonneg hh.param hR0 (one_le_two.trans hn) hmn _)]
  refine (tsum_contact_le hR0.le (hker R hR1) (FlowRunning.smoothingKernel_nonneg R) (fun x => shapeWeight_nonneg hh.param hR0 (one_le_two.trans hn) hcard x) (shapeSize R) ⟨0, hm⟩).trans ?_
  exact mul_le_mul' le_rfl (hshape hh R hR n hn hn4 _ hcard _ fun i => some (some i))

private def pairSites : Site ≃ PinnedFamily Site 2 where
  toFun z := ⟨![0, z], fun i hi => by obtain rfl : i = 0 := Fin.ext hi; rfl⟩
  invFun x := x.1 1
  left_inv _ := rfl
  right_inv x := by
    refine Subtype.ext (funext fun i => ?_)
    fin_cases i
    · exact (x.2 0 rfl).symm
    · rfl

/-- A weight on configurations of two points as one on displacements. -/
private theorem siteSum_pair (w : (Fin 2 → Site) → ℝ) : siteSum R (fun y => w ![0, y]) ≤ shapeSum R w := by
  rw [shapeSum, ← pairSites.tsum_eq]
  refine ENNReal.tsum_le_tsum fun y => mul_le_mul' le_rfl ?_
  rw [shapeSize, weight_eq, siteWeight]
  refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) (add_le_add_right ?_ 1) _)
  have h := dist_le_configDiam (fun i => scaledSite R ((pairSites y).1 i)) 1 0
  have h2 : scaledSite R ((pairSites y).1 1) - scaledSite R ((pairSites y).1 0) = scaledSite R y := by
    rw [← LatticeOps.scaledSite_sub]
    exact congrArg _ (sub_zero y)
  rwa [h2] at h

private theorem siteSum_sub_le (a b : ℝ) (q q' : Site → ℝ) : siteSum R (fun y => a * q y - b * q' y) ≤ ENNReal.ofReal |a| * siteSum R q + ENNReal.ofReal |b| * siteSum R q' := by
  rw [siteSum, siteSum, siteSum, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun y => ?_
  rw [← mul_assoc, ← mul_assoc, ← add_mul, ← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul, ← abs_mul, ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (abs_sub _ _)) le_rfl

/-! ### All bounds -/

private theorem exists_defect (hθ : SmallLoops θ) (h1 : 1 ≤ r₀) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {ε : ℝ} {g : ℝ≥0∞} {lam R₁ : ℝ}, InRange θ r₀ ε g lam R₁ → ∀ R ∈ Set.Icc r₀ R₁,
    siteSum R (profileDefect ε g lam R) ≤ C * ENNReal.ofReal (runningCoupling ε g lam R) := by
  obtain ⟨c, hc, hdata⟩ := exists_loopData hθ h1
  obtain ⟨P, hP, hprof⟩ := exists_profile hθ h1
  obtain ⟨K, hK, hcon⟩ := exists_contact hθ h1 2 two_pos
  refine ⟨ENNReal.ofReal c * P + ENNReal.ofReal (c * c) * K, ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hP, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK⟩,
    fun {ε g lam R₁} hh R hR => ?_⟩
  have hL := hdata hh R hR
  have hc0 : 0 < c := one_pos.trans_le hc
  have h2 : 0 ≤ alphaExp ε * runningMass ε g lam R * scaledChi ε g lam R ^ 2 / 2 ∧ alphaExp ε * runningMass ε g lam R * scaledChi ε g lam R ^ 2 / 2 ≤ c * c := by
    have h3 : alphaExp ε * runningMass ε g lam R * scaledChi ε g lam R ^ 2 = alphaExp ε * runningMass ε g lam R * scaledChi ε g lam R * scaledChi ε g lam R := by ring
    have h4 := mul_nonneg hL.factor_nonneg hL.chi_nonneg
    rw [h3]
    exact ⟨div_nonneg h4 zero_le_two, (half_le_self h4).trans (mul_le_mul hL.factor_le hL.chi_le hL.chi_nonneg hc0.le)⟩
  refine (siteSum_sub_le (massLoop ε g lam R) (alphaExp ε * runningMass ε g lam R * scaledChi ε g lam R ^ 2 / 2) (profileWeight ε g lam R)
    fun y => contactShape R (shapeWeight ε g lam R) (![0, y] : Fin 2 → Site)).trans ?_
  rw [abs_of_nonneg hL.massLoop_nonneg, abs_of_nonneg h2.1, add_mul]
  refine add_le_add ?_ ?_
  · refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hL.massLoop_le) (hprof hh R hR).1).trans_eq ?_
    rw [ENNReal.ofReal_mul hc0.le]
    ring
  · rw [mul_assoc (ENNReal.ofReal (c * c))]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal h2.2) ((siteSum_pair _).trans ?_)
    simpa only [Nat.add_one_sub_one, pow_one] using hcon hh R hR 2 le_rfl (by norm_num) (by norm_num)

private theorem star_deriv_le {q p : Site → ℝ} {P S : ℝ≥0∞} (hp : siteSum R p ≤ P) (hq : siteSum R q ≤ S) (j : Fin 4) :
    ∏ i, siteSum R (Function.update (fun _ => p) j q i) ≤ S * P ^ 3 := by
  have h (i : Fin 4) : siteSum R (Function.update (fun _ => p) j q i) = Function.update (fun _ => siteSum R p) j (siteSum R q) i := by
    by_cases hi : i = j
    · subst hi; rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hi, Function.update_of_ne hi]
  simp only [h]
  rw [prod_update_of_mem (mem_univ j), prod_const]
  have hcard : #(univ \ {j}) = 3 := by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_singleton]
  rw [hcard]
  gcongr

/-- **The bounds at one length.** -/
theorem exists_sizes (hθ : SmallLoops θ) (h1 : 1 ≤ r₀) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {ε : ℝ} {g : ℝ≥0∞} {lam R₁ : ℝ}, InRange θ r₀ ε g lam R₁ → ∀ R ∈ Set.Icc r₀ R₁, Sizes C ε g lam R := by
  obtain ⟨c, hc, hdata⟩ := exists_loopData hθ h1
  obtain ⟨P, hP, hprof⟩ := exists_profile hθ h1
  obtain ⟨E, hE, hdef⟩ := exists_defect hθ h1
  obtain ⟨K, hK, hcon⟩ := exists_contact hθ h1 4 (by norm_num)
  have hsh (n : ℕ) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ (2 ≤ n → n ≤ 4 → ∀ {ε : ℝ} {g : ℝ≥0∞} {lam R₁ : ℝ}, InRange θ r₀ ε g lam R₁ → ∀ R ∈ Set.Icc r₀ R₁,
      shapeSum R (shapeWeight ε g lam R : (Fin (2 * n) → Site) → ℝ) ≤ C * ENNReal.ofReal (runningCoupling ε g lam R) ^ (n - 1)) := by
    by_cases hn : 2 ≤ n
    · have h0 : 0 < 2 * n := by omega
      obtain ⟨C, hC, h⟩ := exists_shape hθ h1 (2 * n) h0
      refine ⟨C, hC, fun _ hn4 {ε g lam R₁} hh R hR => ?_⟩
      have hR0 : 0 < R := one_pos.trans_le (hh.at hθ h1 hR).1
      rw [shapeSum, tsum_pinned h0 fun x => ENNReal.ofReal |shapeWeight ε g lam R x| * shapeSize R x]
      simp only [abs_of_nonneg (shapeWeight_nonneg hh.param hR0 (one_le_two.trans hn) (Fintype.card_fin (2 * n)) _)]
      exact h hh R hR n hn hn4 _ (Fintype.card_fin _) _ id
    · exact ⟨0, ENNReal.zero_ne_top, fun h => absurd h hn⟩
  choose S hS hshape using hsh
  set A : ℝ≥0∞ := ENNReal.ofReal (2 ^ 400) with hA
  set c' : ℝ≥0∞ := ENNReal.ofReal c with hc'
  have hAt : A ≠ ⊤ := ENNReal.ofReal_ne_top
  have hct : c' ≠ ⊤ := ENNReal.ofReal_ne_top
  have hc0 : 0 < c := one_pos.trans_le hc
  let C₁ := S 2 + 6 * (A * P ^ 4)
  let C₂ := S 3 + 36 * c' * (10 * (A * P ^ 7))
  let C₃ := 6 * c' * (A * P ^ 4) + c' * K + 6 * (4 * (A * (E * P ^ 3)))
  have hS2t := hS 2
  have hS3t := hS 3
  have hS4t := hS 4
  have h1t : C₁ ≠ ⊤ := by finiteness
  have h2t : C₂ ≠ ⊤ := by finiteness
  have h3t : C₃ ≠ ⊤ := by finiteness
  refine ⟨P + E + (S 2 + S 3 + S 4) + C₁ + C₂ + C₃, by finiteness, fun {ε g lam R₁} hh R hR => ?_⟩
  set T := P + E + (S 2 + S 3 + S 4) + C₁ + C₂ + C₃ with hT
  obtain ⟨hR1, -, -, -, hg, -⟩ := hh.at hθ h1 hR
  have hL := hdata hh R hR
  obtain ⟨hp, hj⟩ := hprof hh R hR
  have hd := hdef hh R hR
  set γ := runningCoupling ε g lam R with hγ
  set G := ENNReal.ofReal γ with hG
  have hP' : P ≤ T := le_self_add.trans (le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add)))
  have hE' : E ≤ T := le_add_self.trans (le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add)))
  have hS2 : S 2 + S 3 + S 4 ≤ T := le_add_self.trans (le_self_add.trans (le_self_add.trans le_self_add))
  have hC1 : C₁ ≤ T := le_add_self.trans (le_self_add.trans le_self_add)
  have hC2 : C₂ ≤ T := le_add_self.trans le_self_add
  have hC3 : C₃ ≤ T := le_add_self
  have h6 : ENNReal.ofReal |6 * γ| = 6 * G := by rw [abs_of_nonneg (by positivity), ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  have htree : shapeSum R (quarticTree ε g lam R : (Fin 4 → Site) → ℝ) ≤ A * P ^ 4 := by
    refine (shapeSum_star_le (by norm_num) fun _ => profileWeight ε g lam R).trans (mul_le_mul' le_rfl ?_)
    rw [prod_const, card_univ, Fintype.card_fin]
    gcongr
  have hpair (B : Finset (Fin 6)) (hB : B ∈ tripleSplits) : shapeSum R (sexticTree ε g lam R B) ≤ A * P ^ 7 := by
    refine (shapeSum_pair_le B (profileWeight ε g lam R) (fun _ => profileWeight ε g lam R) (mem_filter.1 hB).2.2).trans (mul_le_mul' le_rfl ?_)
    rw [prod_const, card_univ, Fintype.card_fin, pow_succ' P 6]
    gcongr
  have hS2' : shapeSum R (shapeWeight ε g lam R : (Fin 4 → Site) → ℝ) ≤ S 2 * G := by
    have h := hshape 2 le_rfl (by norm_num) hh R hR
    rwa [show 2 - 1 = 1 from rfl, pow_one] at h
  have hS3' : shapeSum R (shapeWeight ε g lam R : (Fin 6 → Site) → ℝ) ≤ S 3 * G ^ 2 := hshape 3 (by norm_num) (by norm_num) hh R hR
  refine ⟨hp.trans hP', hj.trans hP', hd.trans (mul_le_mul' hE' le_rfl), fun n hn hn4 => ?_, ?_, ?_, ?_⟩
  · refine (hshape n hn hn4 hh R hR).trans (mul_le_mul' (le_trans ?_ hS2) le_rfl)
    interval_cases n
    · exact le_self_add.trans le_self_add
    · exact le_add_self.trans le_self_add
    · exact le_add_self
  · refine le_trans ?_ (mul_le_mul' hC1 le_rfl)
    refine (shapeSum_sub_le _ _).trans ((add_le_add hS2' ((shapeSum_const_mul _ _).trans (mul_le_mul' h6.le htree))).trans_eq ?_)
    ring
  · refine le_trans ?_ (mul_le_mul' hC2 le_rfl)
    have h36 : ENNReal.ofReal |36 * scaledChi ε g lam R * γ ^ 2| ≤ 36 * c' * G ^ 2 := by
      have hχ := hL.chi_nonneg
      rw [abs_of_nonneg (by positivity), hG, ← ENNReal.ofReal_pow hg.le, show (36 : ℝ≥0∞) = ENNReal.ofReal 36 by norm_num, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL.chi_le (by norm_num)) (by positivity))
    have hsum : shapeSum R (fun x => ∑ B ∈ tripleSplits, sexticTree ε g lam R B x) ≤ 10 * (A * P ^ 7) := by
      refine (shapeSum_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ hpair).trans_eq ?_)
      rw [card_tripleSplits, nsmul_eq_mul, Nat.cast_ofNat]
    refine (shapeSum_sub_le _ _).trans ((add_le_add hS3' ((shapeSum_const_mul _ _).trans (mul_le_mul' h36 hsum))).trans_eq ?_)
    ring
  · refine le_trans ?_ (mul_le_mul' hC3 le_rfl)
    have ha : ENNReal.ofReal |6 * γ * couplingLoop ε g lam R| ≤ 6 * c' * G ^ 2 := by
      have hσ := hL.couplingLoop_nonneg
      rw [abs_of_nonneg (by positivity), hG, ← ENNReal.ofReal_pow hg.le, show (6 : ℝ≥0∞) = ENNReal.ofReal 6 by norm_num, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hL.couplingLoop_le (by positivity)).trans_eq (by ring))
    have hb : ENNReal.ofReal |alphaExp ε * runningMass ε g lam R * scaledChi ε g lam R / 2| ≤ c' := by
      rw [abs_of_nonneg (div_nonneg hL.factor_nonneg zero_le_two)]
      exact ENNReal.ofReal_le_ofReal ((half_le_self hL.factor_nonneg).trans hL.factor_le)
    have hder : shapeSum R (quarticTreeDeriv ε g lam R (profileDefect ε g lam R) : (Fin 4 → Site) → ℝ) ≤ 4 * (A * (E * G * P ^ 3)) := by
      refine (shapeSum_sum_le univ fun j => starShape (Function.update (fun _ => profileWeight ε g lam R) j (profileDefect ε g lam R))).trans ?_
      refine (sum_le_card_nsmul univ _ _ fun j _ => (shapeSum_star_le (by norm_num) _).trans (mul_le_mul' le_rfl (star_deriv_le hp hd j))).trans_eq ?_
      rw [card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    refine (shapeSum_sub_le _ _).trans ((add_le_add ((shapeSum_sub_le _ _).trans (add_le_add ((shapeSum_const_mul _ _).trans (mul_le_mul' ha htree))
      ((shapeSum_const_mul _ _).trans (mul_le_mul' hb (hcon hh R hR 3 (by norm_num) (by norm_num) (by norm_num)))))) ((shapeSum_const_mul _ _).trans (mul_le_mul' h6.le hder))).trans_eq ?_)
    rw [show 3 - 1 = 2 from rfl]
    ring

end Phi44Eps.Proofs.LateFixed
