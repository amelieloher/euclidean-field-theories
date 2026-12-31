module

public import Phi44Eps.Proofs.S7.Bounds.PairMoments
public import Phi44Eps.Proofs.S7.Bounds.Profile
import Phi44Eps.Proofs.S7.Bounds.Numbers
import Phi44Eps.Proofs.S7.Norms.Majorants
import Phi44Eps.Proofs.S7.Running.Proof
import Phi44Eps.Proofs.S7.Running.Sums
import Phi44Eps.Proofs.S7.Scaled.Flow
import Phi44Eps.Proofs.S7.Scaled.Weights
import Phi44Eps.Proofs.S7.Start.Proof

/-!
# The differential inequality for the moments of `μ_{n,R}`

Paper `paper/phi44eps.tex`, lines 2180–2211. For a pair of points `i, j` let `u(R) = ∑ₓ w_R(x) |(x_i - x_j)/R|^k` with the weights `w_R` of `μ_{n,R}`. The equation (e.flow.mun) without the contacts, the
bounds of the jumps and the bounds of the joins give `R ∂_R u ≤ -u/4 + b g_R^{n-1}`, if `n ≥ 3` or `k ≥ 1`. So Lemma 7.9 applies.
-/

public section

open Finset Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.Present

variable {r₀ θ : ℝ}

private theorem distance_le {m : ℕ} (x : Fin m → Site) (i j : Fin m) : siteNorm (x i - x j) ≤ 2 * familyNorm x := by
  have h := siteNorm_add (x i) (-x j)
  rw [siteNorm_neg, ← sub_eq_add_neg] at h
  linarith [NormFlow.siteNorm_le_familyNorm x i, NormFlow.siteNorm_le_familyNorm x j]

private theorem distance_pow_le {m : ℕ} {c : ℝ} (hc : 0 < c) (k : ℕ) (x : Fin m → Site) (i j : Fin m) :
    siteNorm (x i - x j) ^ k ≤ k.factorial / (c / 2) ^ k * Real.exp (c * familyNorm x) := by
  refine (pow_le_pow_left₀ (siteNorm_nonneg _) (distance_le x i j) k).trans ((pow_le_exp (half_pos hc) (mul_nonneg zero_le_two (NormFlow.familyNorm_nonneg x)) k).trans_eq ?_)
  congr 2
  ring

/-- The moments at the fixed length `r₀`, from Lemma 7.5. -/
private theorem exists_shape_start (h1 : 1 ≤ r₀) {n : ℕ} (hn : 1 ≤ n) (k : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ {ε : ℝ} {g : ℝ≥0∞} {lam : ℝ}, IsFlowParam ε g lam → cutSusceptibility ε g lam r₀ < ⊤ →
    |runningMass ε g lam r₀ - 1| ≤ 1 / 10 → ∀ i j : Fin (2 * n),
      ∑' x : PinnedFamily Site (2 * n), ENNReal.ofReal (shapeWeight ε g lam r₀ x.1 * siteNorm (x.1 i - x.1 j) ^ k) ≤ ENNReal.ofReal (K * runningCoupling ε g lam r₀ ^ (n - 1)) := by
  obtain ⟨c, hc, C, hC⟩ := fixedLengthBounds r₀ h1 n hn
  obtain ⟨m, hm, M, hM, hstrip⟩ := exists_strip_bounds
  have hr0 : 0 < r₀ := one_pos.trans_le h1
  set T : ℝ := r₀ ^ (2 * n) / m ^ (2 * n) * (k.factorial / (c / 2) ^ k) with hT
  have hT0 : 0 ≤ T := by positivity
  refine ⟨T * (|C| * c⁻¹ ^ (n - 1)), by positivity, fun {ε g lam} hp hχ hy i j => ?_⟩
  obtain ⟨hg, -, h, -⟩ := hC ε g lam hp hχ hy
  have hα := alphaExp_bounds hp
  have hχm : m ≤ cutChi ε g lam r₀ := by
    refine (hstrip ε g lam r₀ hp hy).1.trans ?_
    exact mul_le_of_le_one_left ENNReal.toReal_nonneg (Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith))
  have hV0 (x : PinnedFamily Site (2 * n)) : 0 ≤ signedCumulant (cutLaw ε g lam r₀ 0) x.1 := FlowRunning.cumulant_nonneg hp hr0 _ (by simp) (by simp; omega) _
  have hpre : Scaled.prefactor ε g lam n r₀ ≤ r₀ ^ (2 * n) / m ^ (2 * n) := by
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h2 : r₀ ^ Scaled.exponent ε n ≤ r₀ ^ (2 * n) := by
      rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le h1 ?_
      unfold Scaled.exponent
      push_cast
      nlinarith [hα.2]
    exact div_le_div₀ (by positivity) h2 (by positivity) (pow_le_pow_left₀ hm.le hχm _)
  have hterm (x : PinnedFamily Site (2 * n)) : ENNReal.ofReal (shapeWeight ε g lam r₀ x.1 * siteNorm (x.1 i - x.1 j) ^ k) ≤
      ENNReal.ofReal T * ENNReal.ofReal (signedCumulant (cutLaw ε g lam r₀ 0) x.1 * Real.exp (c * familyNorm x.1)) := by
    rw [← ENNReal.ofReal_mul hT0, Scaled.weight_fin]
    refine ENNReal.ofReal_le_ofReal ?_
    calc _ ≤ r₀ ^ (2 * n) / m ^ (2 * n) * signedCumulant (cutLaw ε g lam r₀ 0) x.1 * (k.factorial / (c / 2) ^ k * Real.exp (c * familyNorm x.1)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hpre (hV0 x)) (distance_pow_le hc k x.1 i j) (pow_nonneg (siteNorm_nonneg _) k) (mul_nonneg (by positivity) (hV0 x))
      _ = _ := by rw [hT]; ring
  refine (ENNReal.tsum_le_tsum hterm).trans ?_
  rw [ENNReal.tsum_mul_left, mul_assoc T, ENNReal.ofReal_mul hT0]
  refine mul_le_mul' le_rfl (h.trans (ENNReal.ofReal_le_ofReal ?_))
  have h3 : (min g 1).toReal ≤ c⁻¹ * runningCoupling ε g lam r₀ := by rwa [inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
  calc C * (min g 1).toReal ^ (n - 1) ≤ |C| * (c⁻¹ * runningCoupling ε g lam r₀) ^ (n - 1) :=
        mul_le_mul (le_abs_self C) (pow_le_pow_left₀ ENNReal.toReal_nonneg h3 _) (pow_nonneg ENNReal.toReal_nonneg _) (abs_nonneg C)
    _ = _ := by rw [mul_pow]; ring

private theorem shapeWeight_lipFamily {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ} (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) {n : ℕ} (hn : 1 ≤ n) :
    ∃ c > 0, NormFlow.LipFamily R (NormFlow.expSize c) fun r (x : PinnedFamily Site (2 * n)) => shapeWeight ε g lam r x.1 := by
  obtain ⟨c, hc, h⟩ := NormFlow.cumulant_lipFamily hp hR hχ hn
  obtain ⟨hs, _, _, _, hC, _, _⟩ := runningEquations ε g lam R hp hR hχ
  have h1 := h.smul (fun x => (Real.exp_pos _).le) (Scaled.hasDerivAt_prefactor hR hs.chi_pos hC n).differentiableAt
  refine ⟨c, hc, ?_⟩
  have he : (fun r (x : PinnedFamily Site (2 * n)) => shapeWeight ε g lam r x.1) = fun r x => Scaled.prefactor ε g lam n r * signedCumulant (cutLaw ε g lam r 0) x.1 := by
    funext r x
    exact Scaled.weight_fin x.1
  rw [he]
  exact h1

/-- The gaps (e.flow.gaps). -/
private theorem gap_le {n k : ℕ} (hn : 2 ≤ n) (hnk : 3 ≤ n ∨ 1 ≤ k) {a ρ α : ℝ} (hα : α ≤ 31 / 20) (hρ : ρ ≤ 1 / 100) (ha : a ≤ 1.705) :
    1 / 4 ≤ k + (3 * ((n : ℝ) - 1) - n * α - 2 * n * ρ) - a / 5 := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (n : ℝ) * α ≤ n * (31 / 20) := mul_le_mul_of_nonneg_left hα (by linarith)
  have h2 : (n : ℝ) * ρ ≤ n * (1 / 100) := mul_le_mul_of_nonneg_left hρ (by linarith)
  rcases hnk with h | h
  · have h' : (3 : ℝ) ≤ n := by exact_mod_cast h
    linarith
  · have h' : (1 : ℝ) ≤ k := by exact_mod_cast h
    linarith

/-- The sets `B` in (e.flow.mun). -/
abbrev joinSets (n : ℕ) : Finset (Finset (Fin (2 * n))) := {B | Odd #B ∧ 3 ≤ #B ∧ #B ≤ 2 * n - 3}

/-- One step of the induction: bounds of the jumps and of the joins give a bound of the moment. -/
theorem shape_step (hθ : SmallLoops θ) (h1 : 1 ≤ r₀) {n k : ℕ} (hn : 2 ≤ n) (hnk : 3 ≤ n ∨ 1 ≤ k) {b₁ b₂ : ℝ} (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    (hjump : ∀ {ε : ℝ} {g : ℝ≥0∞} {lam R₁ : ℝ}, InRange θ r₀ ε g lam R₁ → ∀ R ∈ Set.Icc r₀ R₁, ∀ l i₀ i j : Fin (2 * n),
      pairSum (jumpShape (jumpWeight ε g lam R) l (shapeWeight ε g lam R)) i₀ k i j ≤
        ENNReal.ofReal (1 + 1 / (10 * n)) * pairSum (shapeWeight ε g lam R) i₀ k i j + ENNReal.ofReal (b₁ * (R ^ k * runningCoupling ε g lam R ^ (n - 1))))
    (hjoin : ∀ {ε : ℝ} {g : ℝ≥0∞} {lam R₁ : ℝ}, InRange θ r₀ ε g lam R₁ → ∀ R ∈ Set.Icc r₀ R₁, ∀ B ∈ joinSets n, ∀ i₀ i j : Fin (2 * n),
      pairSum (joinShape R B (shapeWeight ε g lam R) (shapeWeight ε g lam R)) i₀ k i j ≤ ENNReal.ofReal (b₂ * (R ^ k * runningCoupling ε g lam R ^ (n - 1)))) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ε : ℝ} {g : ℝ≥0∞} {lam R₁ : ℝ}, InRange θ r₀ ε g lam R₁ → ∀ R ∈ Set.Icc r₀ R₁,
      OrderBound ε g lam R n k (C * (R ^ k * runningCoupling ε g lam R ^ (n - 1))) := by
  obtain ⟨K, hK, hstart⟩ := exists_shape_start h1 (show 1 ≤ n by omega) k
  obtain ⟨C, hC, hcomp⟩ := exists_compare (n - 1)
  obtain ⟨m, hm, X, hX, hstrip⟩ := exists_strip_bounds
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  set b : ℝ := 4 * n * b₁ + X * (2 ^ (2 * n) * b₂) with hbdef
  have hb0 : 0 ≤ b := by positivity
  refine ⟨C * (K + 8 * b) + 1, by positivity, fun {ε g lam R₁} hh => ?_⟩
  have hp := hh.param
  -- the statement for one pair of points
  suffices H : ∀ i j : Fin (2 * n), ∀ R ∈ Set.Icc r₀ R₁, ∑' x : PinnedFamily Site (2 * n), ENNReal.ofReal (shapeWeight ε g lam R x.1 * siteNorm (x.1 i - x.1 j) ^ k) ≤
      ENNReal.ofReal ((C * (K + 8 * b) + 1) * (R ^ k * runningCoupling ε g lam R ^ (n - 1))) by
    intro R hR
    have hR0 : 0 < R := one_pos.trans_le (h1.trans hR.1)
    refine orderBound_of_fin hp hR0 fun i j => ?_
    refine le_of_eq_of_le (tsum_congr fun x => (ENNReal.ofReal_mul (shapeWeight_nonneg (n := n) hp hR0 (by omega) (by simp) _)).symm) (H i j R hR)
  intro i j
  set F : (Fin (2 * n) → Site) → ℝ := fun x => siteNorm (x i - x j) ^ k with hF
  have hF0 (x : Fin (2 * n) → Site) : 0 ≤ F x := pow_nonneg (siteNorm_nonneg _) k
  let i₀ : Fin (2 * n) := ⟨0, by omega⟩
  have hpin (w : (Fin (2 * n) → Site) → ℝ) (hw : ∀ x, 0 ≤ w x) : ∑' x : PinnedFamily Site (2 * n), ENNReal.ofReal (w x.1 * F x.1) = pairSum w i₀ k i j := by
    rw [tsum_pinned (show 0 < 2 * n by omega) fun x : Fin (2 * n) → Site => ENNReal.ofReal (w x * F x)]
    exact tsum_congr fun x => ENNReal.ofReal_mul (hw _)
  set u : ℝ → ℝ := fun r => (r ^ k)⁻¹ * ∑' x : PinnedFamily Site (2 * n), shapeWeight ε g lam r x.1 * F x.1 with hu
  have hw0 {t : ℝ} (ht : t ∈ Set.Icc r₀ R₁) (x : Fin (2 * n) → Site) : 0 ≤ shapeWeight ε g lam t x :=
    shapeWeight_nonneg hp (one_pos.trans_le (h1.trans ht.1)) (show 1 ≤ n by omega) (by simp) x
  have key (R : ℝ) (hR : R ∈ Set.Icc r₀ R₁) : (Summable fun x : PinnedFamily Site (2 * n) => shapeWeight ε g lam R x.1 * F x.1) ∧
      ∃ d, HasDerivAt u d R ∧ d ≤ R⁻¹ * (-(1 / 4) * u R + b * runningCoupling ε g lam R ^ (n - 1)) := by
    obtain ⟨hR1, hχ, hy, hs, hg0, -, hρ0, hρ, ha0, ha⟩ := hh.at hθ h1 hR
    obtain ⟨hX0, hX1, -, -⟩ := hstrip ε g lam R hp hy
    have hR0 : 0 < R := one_pos.trans_le hR1
    obtain ⟨c, hc, hlip⟩ := shapeWeight_lipFamily hp hR0 hχ (show 1 ≤ n by omega)
    have hd := (scaledFlow ε g lam R hp hR0 hχ).2.2 n hn
    obtain ⟨hsP, hsD, hder⟩ := hasDerivAt_pairing hlip (fun x => hd x.1) (F := fun x : PinnedFamily Site (2 * n) => F x.1) (C := k.factorial / (c / 2) ^ k)
      (fun x => by rw [abs_of_nonneg (hF0 _)]; exact distance_pow_le hc k x.1 i j) (by positivity)
    refine ⟨hsP, ?_⟩
    set w : (Fin (2 * n) → Site) → ℝ := shapeWeight ε g lam R with hwdef
    set q := jumpWeight ε g lam R with hqdef
    set a := alphaExp ε * runningMass ε g lam R with hadef
    set γ := runningCoupling ε g lam R ^ (n - 1) with hγ
    set s := 3 * ((n : ℝ) - 1) - n * alphaExp ε - 2 * n * massLoop ε g lam R with hsdef
    set M := ∑' x : PinnedFamily Site (2 * n), w x.1 * F x.1 with hM
    have hw : ∀ x, 0 ≤ w x := hw0 hR
    have hγ0 : 0 < γ := pow_pos hg0 _
    have hK0 : ∀ x, 0 ≤ smoothingKernel R x := FlowRunning.smoothingKernel_nonneg R
    have hq0 : ∀ v, 0 ≤ q v := siteConv_nonneg hs.profile.1 hK0
    have hM0 : 0 ≤ M := tsum_nonneg fun x => mul_nonneg (hw _) (hF0 _)
    have hMe : pairSum w i₀ k i j = ENNReal.ofReal M := by
      rw [← hpin w hw, ← ENNReal.ofReal_tsum_of_nonneg (fun x => mul_nonneg (hw _) (hF0 _)) hsP]
    have hRk : 0 < R ^ k := pow_pos hR0 k
    set A : ℝ := 1 + 1 / (10 * n) with hA
    have hA0 : 0 ≤ A := by positivity
    have hJ0 (l : Fin (2 * n)) (x : Fin (2 * n) → Site) : 0 ≤ jumpShape q l w x := tsum_nonneg fun _ => mul_nonneg (hq0 _) (hw _)
    have hJ (l : Fin (2 * n)) := summable_of_ofReal (f := fun x : PinnedFamily Site (2 * n) => jumpShape q l w x.1 * F x.1) (fun x => mul_nonneg (hJ0 l _) (hF0 _))
      (A := ENNReal.ofReal (A * M + b₁ * (R ^ k * γ))) ENNReal.ofReal_ne_top (by
        rw [hpin _ (hJ0 l), ENNReal.ofReal_add (mul_nonneg hA0 hM0) (by positivity), ENNReal.ofReal_mul hA0, ← hMe]
        exact hjump hh R hR l i₀ i j)
    simp only [ENNReal.toReal_ofReal (show 0 ≤ A * M + b₁ * (R ^ k * γ) by positivity)] at hJ
    have hT0 (B : Finset (Fin (2 * n))) (hB : B ∈ joinSets n) (x : Fin (2 * n) → Site) : 0 ≤ joinShape R B (shapeWeight ε g lam R) (shapeWeight ε g lam R) x := by
      obtain ⟨⟨r, hr⟩, h3, h4⟩ := (mem_filter.1 hB).2
      have hc1 : Fintype.card (Option B) = 2 * (r + 1) := by rw [Fintype.card_option, Fintype.card_coe]; omega
      have hc2 : Fintype.card (Option (Bᶜ : Finset (Fin (2 * n)))) = 2 * (n - r) := by rw [Fintype.card_option, Fintype.card_coe, card_compl, Fintype.card_fin]; omega
      exact tsum_nonneg fun p => mul_nonneg (hK0 _) (mul_nonneg (shapeWeight_nonneg hp hR0 (by omega) hc1 _) (shapeWeight_nonneg hp hR0 (by omega) hc2 _))
    have hT (B : Finset (Fin (2 * n))) (hB : B ∈ joinSets n) := summable_of_ofReal
      (f := fun x : PinnedFamily Site (2 * n) => joinShape R B (shapeWeight ε g lam R) (shapeWeight ε g lam R) x.1 * F x.1) (fun x => mul_nonneg (hT0 B hB _) (hF0 _))
      (A := ENNReal.ofReal (b₂ * (R ^ k * γ))) ENNReal.ofReal_ne_top (by rw [hpin _ (hT0 B hB)]; exact hjoin hh R hR B hB i₀ i j)
    simp only [ENNReal.toReal_ofReal (show 0 ≤ b₂ * (R ^ k * γ) by positivity)] at hT
    have hκ0 : 0 ≤ a * scaledChi ε g lam R / 2 := by have := hm.le.trans hX0; positivity
    have hC0 (x : Fin (2 * n) → Site) : 0 ≤ contactShape R (shapeWeight ε g lam R) x :=
      tsum_nonneg fun p => mul_nonneg (mul_nonneg (by positivity) (hK0 _)) (shapeWeight_nonneg hp hR0 (n := n + 1) (by omega) (by simp; ring) _)
    -- the derivative of the sum
    have hpoint (x : PinnedFamily Site (2 * n)) : R⁻¹ * (jumpGenerator ε g lam R w x.1 - s * w x.1 + a * scaledChi ε g lam R / 2 *
          (∑ B ∈ joinSets n, joinShape R B (shapeWeight ε g lam R) (shapeWeight ε g lam R) x.1 - contactShape R (shapeWeight ε g lam R) x.1)) * F x.1 ≤
        R⁻¹ * (a * ∑ l, jumpShape q l w x.1 * F x.1 + (-(2 * n * a) - s) * (w x.1 * F x.1) +
          a * scaledChi ε g lam R / 2 * ∑ B ∈ joinSets n, joinShape R B (shapeWeight ε g lam R) (shapeWeight ε g lam R) x.1 * F x.1) := by
      rw [mul_assoc R⁻¹]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hR0.le)
      have e1 : jumpGenerator ε g lam R w x.1 = a * (∑ l, jumpShape q l w x.1 - 2 * n * w x.1) := by
        rw [jumpGenerator, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        rfl
      rw [e1, ← sum_mul, ← sum_mul]
      have h2 := mul_nonneg (mul_nonneg hκ0 (hC0 x.1)) (hF0 x.1)
      linarith
    have hsum1 : Summable fun x : PinnedFamily Site (2 * n) => ∑ l, jumpShape q l w x.1 * F x.1 := summable_sum fun l _ => (hJ l).1
    have hsum2 : Summable fun x : PinnedFamily Site (2 * n) => ∑ B ∈ joinSets n, joinShape R B (shapeWeight ε g lam R) (shapeWeight ε g lam R) x.1 * F x.1 :=
      summable_sum fun B hB => (hT B hB).1
    have hbound : (∑' x : PinnedFamily Site (2 * n), R⁻¹ * (jumpGenerator ε g lam R w x.1 - s * w x.1 + a * scaledChi ε g lam R / 2 *
          (∑ B ∈ joinSets n, joinShape R B (shapeWeight ε g lam R) (shapeWeight ε g lam R) x.1 - contactShape R (shapeWeight ε g lam R) x.1)) * F x.1) ≤
        R⁻¹ * (a * (2 * n * (A * M + b₁ * (R ^ k * γ))) + (-(2 * n * a) - s) * M + a * scaledChi ε g lam R / 2 * (2 ^ (2 * n) * (b₂ * (R ^ k * γ)))) := by
      refine (Summable.tsum_le_tsum hpoint hsD ((((hsum1.mul_left a).add (hsP.mul_left _)).add (hsum2.mul_left _)).mul_left R⁻¹)).trans ?_
      rw [tsum_mul_left, ((hsum1.mul_left a).add (hsP.mul_left _)).tsum_add (hsum2.mul_left _), (hsum1.mul_left a).tsum_add (hsP.mul_left _), tsum_mul_left, tsum_mul_left, tsum_mul_left,
        Summable.tsum_finsetSum fun l _ => (hJ l).1, Summable.tsum_finsetSum fun B hB => (hT B hB).1]
      refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add (mul_le_mul_of_nonneg_left ?_ ha0) le_rfl) (mul_le_mul_of_nonneg_left ?_ hκ0)) (inv_nonneg.2 hR0.le)
      · refine (sum_le_card_nsmul univ _ _ fun l _ => (hJ l).2).trans_eq ?_
        rw [card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
      · refine (sum_le_card_nsmul (joinSets n) _ _ fun B hB => (hT B hB).2).trans ?_
        rw [nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have h2 := card_le_univ (joinSets n)
        rw [Fintype.card_finset, Fintype.card_fin] at h2
        exact_mod_cast h2
    have hpow : HasDerivAt (fun r : ℝ => (r ^ k)⁻¹) (-(k * R⁻¹ * (R ^ k)⁻¹)) R := by
      refine ((hasDerivAt_pow k R).inv (pow_ne_zero k hR0.ne')).congr_deriv ?_
      rcases k with _ | k
      · simp
      · rw [Nat.add_sub_cancel]; field_simp; ring
    refine ⟨_, hpow.mul hder, ?_⟩
    have huR : u R = (R ^ k)⁻¹ * M := rfl
    have hi : 0 < (R ^ k)⁻¹ := by positivity
    have hik : (R ^ k)⁻¹ * R ^ k = 1 := inv_mul_cancel₀ hRk.ne'
    have hu0 : 0 ≤ u R := by rw [huR]; positivity
    have h4 := mul_le_mul_of_nonneg_left hbound hi.le
    refine (add_le_add_right h4 _).trans ?_
    have hnA : 2 * n * (A - 1) = 1 / 5 := by rw [hA]; field_simp; norm_num
    calc _ = R⁻¹ * (-(k + s - a * (2 * n * (A - 1))) * u R + (a * (2 * n * b₁) + a * scaledChi ε g lam R / 2 * (2 ^ (2 * n) * b₂)) * ((R ^ k)⁻¹ * R ^ k) * γ) := by
          rw [huR]; ring
      _ ≤ _ := by
        rw [hik, mul_one, hnA]
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ (mul_le_mul_of_nonneg_right ?_ hγ0.le)) (inv_nonneg.2 hR0.le)
        · refine mul_le_mul_of_nonneg_right (neg_le_neg ?_) hu0
          have := gap_le hn hnk (alphaExp_bounds hp).2 hρ ha
          rw [hsdef]
          linarith
        · have ha2 : a ≤ 2 := ha.trans (by norm_num)
          rw [hbdef]
          refine add_le_add ?_ (mul_le_mul_of_nonneg_right ?_ (by positivity))
          · calc a * (2 * n * b₁) ≤ 2 * (2 * n * b₁) := mul_le_mul_of_nonneg_right ha2 (by positivity)
              _ = _ := by ring
          · calc a * scaledChi ε g lam R / 2 ≤ 2 * X / 2 := by
                  refine div_le_div_of_nonneg_right (mul_le_mul ha2 hX1 (hm.le.trans hX0) zero_le_two) zero_le_two
              _ = X := by ring
  intro R hR
  have hmem : r₀ ∈ Set.Icc r₀ R₁ := ⟨le_rfl, hR.1.trans hR.2⟩
  have hsm {t : ℝ} (ht : t ∈ Set.Icc r₀ R₁) : ∑' x : PinnedFamily Site (2 * n), ENNReal.ofReal (shapeWeight ε g lam t x.1 * F x.1) =
      ENNReal.ofReal (∑' x : PinnedFamily Site (2 * n), shapeWeight ε g lam t x.1 * F x.1) :=
    (ENNReal.ofReal_tsum_of_nonneg (fun x => mul_nonneg (hw0 ht _) (hF0 _)) (key t ht).1).symm
  have hS0 {t : ℝ} (ht : t ∈ Set.Icc r₀ R₁) : 0 ≤ ∑' x : PinnedFamily Site (2 * n), shapeWeight ε g lam t x.1 * F x.1 := tsum_nonneg fun x => mul_nonneg (hw0 ht _) (hF0 _)
  have hg {t : ℝ} (ht : t ∈ Set.Icc r₀ R₁) : 0 < runningCoupling ε g lam t := (hh.at hθ h1 ht).2.2.2.2.1
  have h2 := hcomp hθ.le_one h1 hh u K b hK hb0
    (fun t ht => ⟨mul_nonneg (inv_nonneg.2 (pow_nonneg (zero_le_one.trans (h1.trans ht.1)) k)) (hS0 ht), by obtain ⟨d, h, -⟩ := (key t ht).2; exact h.continuousAt, by
      obtain ⟨d, h, h'⟩ := (key t ht).2; exact upperRight_mono (Phi44Eps.HasDerivAt.upperRightDerivLE h) h'⟩)
    (by
      have h3 := hstart hp (hh.strip r₀ hmem).1 (hh.strip r₀ hmem).2 i j
      rw [hsm hmem, ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK (pow_nonneg (hg hmem).le _))] at h3
      exact (mul_le_of_le_one_left (hS0 hmem) (inv_le_one_of_one_le₀ (one_le_pow₀ h1))).trans h3) R hR
  rw [hsm hR]
  refine ENNReal.ofReal_le_ofReal ?_
  have hRk : 0 < R ^ k := pow_pos (one_pos.trans_le (h1.trans hR.1)) k
  have h4 : (R ^ k)⁻¹ * ∑' x : PinnedFamily Site (2 * n), shapeWeight ε g lam R x.1 * F x.1 ≤ C * (K + 8 * b) * runningCoupling ε g lam R ^ (n - 1) := h2
  rw [inv_mul_le_iff₀ hRk] at h4
  refine h4.trans ?_
  have h5 : 0 < R ^ k * runningCoupling ε g lam R ^ (n - 1) := mul_pos hRk (pow_pos (hg hR) _)
  calc _ = C * (K + 8 * b) * (R ^ k * runningCoupling ε g lam R ^ (n - 1)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) h5.le

end Phi44Eps.Proofs.Present
