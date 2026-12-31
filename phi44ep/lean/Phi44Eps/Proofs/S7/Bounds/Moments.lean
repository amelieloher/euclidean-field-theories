module

public import Phi44Eps.Proofs.S7.Bounds.ShapeFlow
import Phi44Eps.Proofs.S7.Bounds.KernelMoments
import Phi44Eps.Proofs.S7.Bounds.Numbers
import Phi44Eps.Proofs.S7.Loops.Proof
import Phi44Eps.Proofs.S7.Running.Sums

/-!
# The moments of `μ_{n,R}`

Paper `paper/phi44eps.tex`, lines 2197–2211: the masses and the moments of `μ_{n,R}` are at most `C g_R^{n-1}`. Induction on `n`; the joins in the equation of `μ_{n,R}` contain only `μ_{r,R}` with `2 ≤ r ≤ n - 1`.
-/

public section

open Finset
open scoped ENNReal

namespace Phi44Eps.Proofs.Present

variable {r₀ θ : ℝ}

/-- The bound for the order `n` and the exponent `k`, uniform in the range of Lemma 7.11. -/
@[expose] def UniformBound (θ r₀ : ℝ) (n k : ℕ) (C : ℝ) : Prop :=
  ∀ {ε : ℝ} {g : ℝ≥0∞} {lam R₁ : ℝ}, InRange θ r₀ ε g lam R₁ → ∀ R ∈ Set.Icc r₀ R₁, OrderBound ε g lam R n k (C * (R ^ k * runningCoupling ε g lam R ^ (n - 1)))

private theorem UniformBound.mono (hθ : SmallLoops θ) (h1 : 1 ≤ r₀) {n k : ℕ} {C C' : ℝ} (h : UniformBound θ r₀ n k C) (hC : C ≤ C') : UniformBound θ r₀ n k C' := by
  intro ε g lam R₁ hh R hR
  obtain ⟨hR1, -, -, -, hg, -⟩ := hh.at hθ h1 hR
  exact (h hh R hR).mono (mul_le_mul_of_nonneg_right hC (by positivity))

/-- The jumps. Only the exponents `k ≥ 1` need the bound of the mass. -/
private theorem exists_jump (hθ : SmallLoops θ) (h1 : 1 ≤ r₀) {n : ℕ} (hn : 2 ≤ n) (k : ℕ) (h0 : k = 0 ∨ ∃ C, 0 < C ∧ UniformBound θ r₀ n 0 C) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ {ε : ℝ} {g : ℝ≥0∞} {lam R₁ : ℝ}, InRange θ r₀ ε g lam R₁ → ∀ R ∈ Set.Icc r₀ R₁, ∀ l i₀ i j : Fin (2 * n),
      pairSum (jumpShape (jumpWeight ε g lam R) l (shapeWeight ε g lam R)) i₀ k i j ≤
        ENNReal.ofReal (1 + 1 / (10 * n)) * pairSum (shapeWeight ε g lam R) i₀ k i j + ENNReal.ofReal (b * (R ^ k * runningCoupling ε g lam R ^ (n - 1))) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨Y, hY0, hY, hyoung⟩ := exists_young k (show 0 < 1 / (10 * (n : ℝ)) by positivity)
  obtain ⟨P, hP, hprof⟩ := exists_profile_moment hθ h1 k
  obtain ⟨D, hD, hker⟩ := exists_kernel_moment k
  have hnt : Nontrivial (Fin (2 * n)) := Fin.nontrivial_iff_two_le.2 (by omega)
  have hA : (0 : ℝ) ≤ 1 + 1 / (10 * n) := by positivity
  have hdata {ε : ℝ} {g : ℝ≥0∞} {lam R₁ R : ℝ} (hh : InRange θ r₀ ε g lam R₁) (hR : R ∈ Set.Icc r₀ R₁) (l i₀ i j : Fin (2 * n)) :
      pairSum (jumpShape (jumpWeight ε g lam R) l (shapeWeight ε g lam R)) i₀ k i j ≤
        ENNReal.ofReal (1 + 1 / (10 * n)) * pairSum (shapeWeight ε g lam R) i₀ k i j +
          ENNReal.ofReal Y * (pairSum (shapeWeight ε g lam R) i₀ 0 i j * siteMoment (jumpWeight ε g lam R) k) := by
    obtain ⟨hR1, -, -, hs, -⟩ := hh.at hθ h1 hR
    have hR0 : 0 < R := one_pos.trans_le hR1
    exact pairSum_jump_le (siteConv_nonneg hs.profile.1 (FlowRunning.smoothingKernel_nonneg R)) (hasSum_siteConv hs.profile.1 (FlowRunning.smoothingKernel_nonneg R) hs.profile.2 (hasSum_kernel R))
      (shapeWeight_nonneg (n := n) hh.param hR0 (by omega) (by simp)) (shapeWeight_shift hh.param hR0) hA hY0 hyoung l i₀ i j
  rcases h0 with h0 | ⟨C, hC, hmass⟩
  · refine ⟨0, le_rfl, fun {ε g lam R₁} hh R hR l i₀ i j => (hdata hh hR l i₀ i j).trans_eq ?_⟩
    rw [hY h0, ENNReal.ofReal_zero, zero_mul, zero_mul, ENNReal.ofReal_zero]
  · refine ⟨Y * (C * ((1 + 1 / (10 * n)) * P + Y * D)), by positivity, fun {ε g lam R₁} hh R hR l i₀ i j => (hdata hh hR l i₀ i j).trans (add_le_add le_rfl ?_)⟩
    obtain ⟨hR1, -, -, hs, hg, -⟩ := hh.at hθ h1 hR
    have hR0 : 0 < R := one_pos.trans_le hR1
    have h2 : siteMoment (jumpWeight ε g lam R) k ≤ ENNReal.ofReal (((1 + 1 / (10 * n)) * P + Y * D) * R ^ k) := by
      refine (siteMoment_conv_le hs.profile.1 (FlowRunning.smoothingKernel_nonneg R) hs.profile.2 (hasSum_kernel R) hA hY0 hyoung).trans ?_
      refine (add_le_add (mul_le_mul' le_rfl (hprof hh R hR)) (mul_le_mul' le_rfl (hker R hR1))).trans_eq ?_
      rw [← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_mul hY0, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
    refine (mul_le_mul' le_rfl (mul_le_mul' (hmass hh R hR (Fin (2 * n)) (by simp) i₀ i j) h2)).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hY0]
    congr 1
    ring

/-- The joins, from the bounds of the smaller orders. -/
private theorem exists_join (hθ : SmallLoops θ) (h1 : 1 ≤ r₀) {n : ℕ} (k : ℕ) {C C₀ : ℝ} (hC : 0 < C) (hC₀ : 0 < C₀) (h : ∀ m, 2 ≤ m → m < n → UniformBound θ r₀ m k C)
    (h₀ : ∀ m, 2 ≤ m → m < n → UniformBound θ r₀ m 0 C₀) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ {ε : ℝ} {g : ℝ≥0∞} {lam R₁ : ℝ}, InRange θ r₀ ε g lam R₁ → ∀ R ∈ Set.Icc r₀ R₁, ∀ B ∈ joinSets n, ∀ i₀ i j : Fin (2 * n),
      pairSum (joinShape R B (shapeWeight ε g lam R) (shapeWeight ε g lam R)) i₀ k i j ≤ ENNReal.ofReal (b * (R ^ k * runningCoupling ε g lam R ^ (n - 1))) := by
  obtain ⟨D, hD, hker⟩ := exists_kernel_moment k
  refine ⟨3 ^ k * (C * C₀ + C₀ * D * C₀ + C₀ * C), by positivity, fun {ε g lam R₁} hh R hR B hB i₀ i j => ?_⟩
  obtain ⟨hR1, -, -, -, hg, -⟩ := hh.at hθ h1 hR
  have hR0 : 0 < R := one_pos.trans_le hR1
  obtain ⟨⟨r, hr⟩, h3, h4⟩ := (mem_filter.1 hB).2
  have hc1 : Fintype.card (Option B) = 2 * (r + 1) := by rw [Fintype.card_option, Fintype.card_coe]; omega
  have hc2 : Fintype.card (Option (Bᶜ : Finset (Fin (2 * n)))) = 2 * (n - r) := by rw [Fintype.card_option, Fintype.card_coe, card_compl, Fintype.card_fin]; omega
  refine (pairSum_join_le (FlowRunning.smoothingKernel_nonneg R) (hasSum_kernel R) B (card_pos.1 (by omega)) (shapeWeight_nonneg hh.param hR0 (by omega) hc1)
    (shapeWeight_nonneg hh.param hR0 (by omega) hc2) (shapeWeight_shift hh.param hR0) (shapeWeight_shift hh.param hR0) k i₀ i j
    (h (r + 1) (by omega) (by omega) hh R hR _ hc1) (h₀ (r + 1) (by omega) (by omega) hh R hR _ hc1) (h (n - r) (by omega) (by omega) hh R hR _ hc2)
    (h₀ (n - r) (by omega) (by omega) hh R hR _ hc2)).trans ?_
  have hpow : runningCoupling ε g lam R ^ (n - 1) = runningCoupling ε g lam R ^ (r + 1 - 1) * runningCoupling ε g lam R ^ (n - r - 1) := by rw [← pow_add]; congr 1; omega
  refine (mul_le_mul' le_rfl (add_le_add (add_le_add le_rfl (mul_le_mul' (mul_le_mul' le_rfl (hker R hR1)) le_rfl)) le_rfl)).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity), hpow]
  congr 1
  ring

/-- The mass of `μ_{2,R}` is `6 g_R`. -/
private theorem quartic_mass (hθ : SmallLoops θ) (h1 : 1 ≤ r₀) : UniformBound θ r₀ 2 0 6 := by
  intro ε g lam R₁ hh R hR
  obtain ⟨hR1, hχ, -, hs, hg, -⟩ := hh.at hθ h1 hR
  have hR0 : 0 < R := one_pos.trans_le hR1
  have hm := (loopMasses ε g lam R hh.param hR0 hχ).2.2.2.2
  refine orderBound_of_fin hh.param hR0 fun i j => ?_
  have h2 (x : PinnedFamily Site (2 * 2)) : 0 ≤ shapeWeight ε g lam R x.1 := shapeWeight_nonneg (n := 2) hh.param hR0 (by norm_num) (by simp) x.1
  simp only [pow_zero, ENNReal.ofReal_one, mul_one]
  have h3 : Summable fun x : PinnedFamily Site (2 * 2) => shapeWeight ε g lam R x.1 := by
    by_contra h
    have h4 : shapeMass (shapeWeight ε g lam R : (Fin 4 → Site) → ℝ) = 0 := tsum_eq_zero_of_not_summable h
    rw [hm] at h4
    linarith
  rw [← ENNReal.ofReal_tsum_of_nonneg h2 h3]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [one_mul, show 2 - 1 = 1 from rfl, pow_one]
  exact hm.le

/-- **The moments of `μ_{n,R}`**, with one constant for all orders from `2` to `n`. -/
theorem exists_order_bound (hθ : SmallLoops θ) (h1 : 1 ≤ r₀) (n k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ m, 2 ≤ m → m ≤ n → UniformBound θ r₀ m k C := by
  induction n generalizing k with
  | zero => exact ⟨1, one_pos, fun m h2 hm => by omega⟩
  | succ n ih =>
    rcases Nat.lt_or_ge (n + 1) 2 with hn | hn
    · exact ⟨1, one_pos, fun m h2 hm => by omega⟩
    have step (k : ℕ) (hnk : 3 ≤ n + 1 ∨ 1 ≤ k) (h0 : k = 0 ∨ ∃ C, 0 < C ∧ UniformBound θ r₀ (n + 1) 0 C) : ∃ C, 0 < C ∧ UniformBound θ r₀ (n + 1) k C := by
      obtain ⟨C, hC, h⟩ := ih k
      obtain ⟨C₀, hC₀, h₀⟩ := ih 0
      obtain ⟨b₁, hb₁, hj⟩ := exists_jump hθ h1 hn k h0
      obtain ⟨b₂, hb₂, hJ⟩ := exists_join hθ h1 (n := n + 1) k hC hC₀ (fun m h2 hm => h m h2 (by omega)) (fun m h2 hm => h₀ m h2 (by omega))
      exact shape_step hθ h1 hn hnk hb₁ hb₂ hj hJ
    have mass : ∃ C, 0 < C ∧ UniformBound θ r₀ (n + 1) 0 C := by
      rcases Nat.lt_or_ge (n + 1) 3 with h | h
      · obtain rfl : n = 1 := by omega
        exact ⟨6, by norm_num, quartic_mass hθ h1⟩
      · exact step 0 (Or.inl h) (Or.inl rfl)
    have new : ∃ C, 0 < C ∧ UniformBound θ r₀ (n + 1) k C := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact mass
      · exact step k (Or.inr hk) (Or.inr mass)
    obtain ⟨C, hC, h⟩ := ih k
    obtain ⟨C', hC', h'⟩ := new
    refine ⟨max C C', lt_max_of_lt_left hC, fun m h2 hm => ?_⟩
    rcases Nat.lt_or_ge m (n + 1) with h3 | h3
    · exact UniformBound.mono hθ h1 (h m h2 (by omega)) (le_max_left _ _)
    · obtain rfl : m = n + 1 := by omega
      exact UniformBound.mono hθ h1 h' (le_max_right _ _)

end Phi44Eps.Proofs.Present
