module

public import SigmaModel.Statements.Gap.Annulus
import SigmaModel.Proofs.Gap.RingEntropyStep.Estimate
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Positivity

/-!
# `GapRingEntropyStep` (`u.gap.ring-entropy/step`)

P2:L6048–6054: the pointwise density ratios at exponent `α` give the central entropy at exponent
`α + 1/2`. The two rings have width of order `log r`, and their sides are cut into pieces of
length `⌊(r/40)^α⌋`, of which there are `O(√r)`.

The cut factorization of the paper (P2:L5853–5858) is replaced by a factorization over free
blocks which follows from the direct influence alone; no corner term and no averaging over the
positions of the rings are needed.
-/

public section

open MeasureTheory InformationTheory Filter
open scoped ENNReal

namespace SigmaModel.GapRingEntropyStep

open Gap

/-- A large enough power of a large natural number exceeds a constant. -/
private theorem eventually_le_rpow (K : ℝ) {s : ℝ} (hs : 0 < s) :
    ∀ᶠ r : ℕ in atTop, K ≤ (r : ℝ) ^ s :=
  ((tendsto_rpow_atTop hs).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop K

/-- The exponential of a logarithmic width is a large negative power. -/
private theorem exp_le_rpow {a κ m x : ℝ} {k : ℕ} (ha : 0 ≤ a) (hx : 1 ≤ x) (hm : m ≤ a * κ)
    (hk : κ * Real.log x ≤ k) : Real.exp (-a * k) ≤ x ^ (-m) := by
  rw [Real.rpow_def_of_pos (by linarith), Real.exp_le_exp]
  have h1 := mul_le_mul_of_nonneg_left hk ha
  have h2 := mul_le_mul_of_nonneg_right hm (Real.log_nonneg hx)
  nlinarith

/-- The arithmetic of the bound for `total`, with the small quantities as powers of `x`. -/
private theorem total_le {C c Cp cp α B x N lam ε M : ℝ} {k : ℕ} (hC : 0 < C) (hc : 0 < c)
    (hCp : 0 < Cp) (hα : 1 ≤ α) (hB : 1 ≤ B) (hx : 1 ≤ x) (hN0 : 0 ≤ N)
    (hN : N ≤ B * x ^ (α + 1 / 2)) (hk : 1 ≤ k) (hlam : (x / 80) ^ α / 2 ≤ lam)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hε : ε ≤ M * x ^ (-(4 * α + 4))) (hM : 0 ≤ M)
    (hea : Real.exp (-rate c * k) ≤ x ^ (-(10 * (α + 1))))
    (hec : Real.exp (-cp * k) ≤ x ^ (-(10 * (α + 1)))) :
    total C c Cp cp N k lam ε ≤
      4 * C * rowK c * B ^ 2 +
        (16 * 80 ^ α * B + 16) *
          (6 * C * rowK c * (3 * (depthG c + B) + 50) +
            26 * C * B * (4 * M + 2 * Cp * (B + 2) ^ 2)) * (x ^ (1 / 2 : ℝ) * (k : ℝ) ^ 2) := by
  have hx0 : 0 < x := by linarith
  have hK := rowK_nonneg c
  have hG := depthG_nonneg hc
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkk : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have hpow : ∀ s t : ℝ, s ≤ t → x ^ s ≤ x ^ t := fun s t h =>
    Real.rpow_le_rpow_of_exponent_le hx h
  have hone : ∀ s : ℝ, s ≤ 0 → x ^ s ≤ 1 := fun s hs => by
    simpa using hpow s 0 hs
  set p := α + 1 / 2 with hp
  clear_value p
  have hxp : 0 < x ^ p := Real.rpow_pos_of_pos hx0 _
  set ea := Real.exp (-rate c * k) with hea'
  set ec := Real.exp (-cp * k) with hec'
  have hea0 : 0 < ea := Real.exp_pos _
  have hec0 : 0 < ec := Real.exp_pos _
  -- the middle region
  have h1 : ea * N ^ 2 ≤ B ^ 2 := by
    have h2 : N ^ 2 ≤ B ^ 2 * (x ^ p * x ^ p) := by
      refine (pow_le_pow_left₀ hN0 hN 2).trans_eq ?_
      ring
    refine (mul_le_mul hea h2 (sq_nonneg _) (Real.rpow_nonneg hx0.le _)).trans ?_
    have h3 : x ^ (-(10 * (α + 1))) * (B ^ 2 * (x ^ p * x ^ p)) =
        B ^ 2 * x ^ (-(10 * (α + 1)) + p + p) := by
      rw [Real.rpow_add hx0, Real.rpow_add hx0]
      ring
    rw [h3]
    exact (mul_le_mul_of_nonneg_left (hone _ (by rw [hp]; linarith)) (sq_nonneg _)).trans_eq
      (mul_one _)
  -- the free blocks
  have h4 : N * ea ≤ B := by
    refine (mul_le_mul hN hea hea0.le (by positivity)).trans ?_
    rw [mul_assoc, ← Real.rpow_add hx0]
    exact (mul_le_mul_of_nonneg_left (hone _ (by rw [hp]; linarith)) (by linarith)).trans_eq
      (mul_one _)
  have hblock : blockBound C c N k ≤
      C * rowK c * (3 * (depthG c + B) + 50) * (k : ℝ) ^ 2 := by
    unfold blockBound
    rw [← hea', mul_assoc (C * rowK c)]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC.le hK)
    have h5 : 3 * (k : ℝ) * (depthG c + N * ea) ≤ 3 * (k : ℝ) ^ 2 * (depthG c + B) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    linarith
  -- the local errors
  set K2 := 4 * M + 2 * Cp * (B + 2) ^ 2 with hK2
  have hK20 : 0 ≤ K2 := by positivity
  have hexp : Real.exp ε - 1 ≤ 2 * ε := by
    have h := Real.abs_exp_sub_one_le (x := ε) (by rwa [abs_of_nonneg hε0])
    rw [abs_of_nonneg hε0] at h
    exact (le_abs_self _).trans h
  have h2N : 2 + N ≤ (B + 2) * x ^ p := by
    have : 1 ≤ x ^ p := Real.one_le_rpow hx (by rw [hp]; linarith)
    linarith
  have hstrip : Cp * (2 + N) ^ 2 * ec ≤ Cp * (B + 2) ^ 2 * x ^ (-(4 * α + 4)) := by
    have h5 : (2 + N) ^ 2 ≤ (B + 2) ^ 2 * (x ^ p * x ^ p) := by
      refine (pow_le_pow_left₀ (by positivity) h2N 2).trans_eq ?_
      ring
    refine (mul_le_mul (mul_le_mul_of_nonneg_left h5 hCp.le) hec hec0.le
      (by positivity)).trans ?_
    have h6 : Cp * ((B + 2) ^ 2 * (x ^ p * x ^ p)) * x ^ (-(10 * (α + 1))) =
        Cp * (B + 2) ^ 2 * x ^ (p + p + -(10 * (α + 1))) := by
      rw [Real.rpow_add hx0, Real.rpow_add hx0]
      ring
    rw [h6]
    exact mul_le_mul_of_nonneg_left (hpow _ _ (by rw [hp]; linarith)) (by positivity)
  have hinner : 2 * (Real.exp ε - 1) + 2 * (Cp * (2 + N) ^ 2 * ec) ≤
      K2 * x ^ (-(4 * α + 4)) := by
    rw [hK2, add_mul]
    exact add_le_add (by linarith) (by linarith)
  have hlocal : C * (26 * N * k) * (2 * (Real.exp ε - 1) + 2 * (Cp * (2 + N) ^ 2 * ec)) ≤
      26 * C * B * K2 * (k : ℝ) ^ 2 := by
    have h0 : 0 ≤ 2 * (Real.exp ε - 1) + 2 * (Cp * (2 + N) ^ 2 * ec) := by
      have h7 := Real.add_one_le_exp ε
      have h8 : 0 ≤ Cp * (2 + N) ^ 2 * ec := by positivity
      linarith
    have h5 : C * (26 * N * k) ≤ C * (26 * (B * x ^ p) * k) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hN (by norm_num)) (Nat.cast_nonneg _)) hC.le
    refine (mul_le_mul h5 hinner h0 (by positivity)).trans ?_
    have h6 : C * (26 * (B * x ^ p) * k) * (K2 * x ^ (-(4 * α + 4))) =
        26 * C * B * K2 * (k : ℝ) * x ^ (p + -(4 * α + 4)) := by
      rw [Real.rpow_add hx0]
      ring
    rw [h6]
    have h7 := hone (p + -(4 * α + 4)) (by rw [hp]; linarith)
    exact (mul_le_mul_of_nonneg_left h7 (by positivity)).trans
      (by rw [mul_one]; exact mul_le_mul_of_nonneg_left hkk (by positivity))
  -- the number of pieces
  have hcount : 8 * N / lam + 16 ≤ (16 * 80 ^ α * B + 16) * x ^ (1 / 2 : ℝ) := by
    have hy : 0 < (x / 80) ^ α := Real.rpow_pos_of_pos (by positivity) _
    have hlam0 : 0 < lam := lt_of_lt_of_le (by positivity) hlam
    have hhalf : 1 ≤ x ^ (1 / 2 : ℝ) := Real.one_le_rpow hx (by norm_num)
    have h5 : 8 * N / lam ≤ 16 * 80 ^ α * B * x ^ (1 / 2 : ℝ) := by
      rw [div_le_iff₀ hlam0]
      have h6 : 16 * 80 ^ α * B * x ^ (1 / 2 : ℝ) * ((x / 80) ^ α / 2) = 8 * (B * x ^ p) := by
        rw [Real.div_rpow hx0.le (by norm_num), hp, Real.rpow_add hx0]
        have : (80 : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
        field_simp
        ring
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hlam (by positivity))
      rw [h6]
      linarith
    linarith
  have hsum : 6 * blockBound C c N k +
      C * (26 * N * k) * (2 * (Real.exp ε - 1) + 2 * (Cp * (2 + N) ^ 2 * ec)) ≤
      (6 * C * rowK c * (3 * (depthG c + B) + 50) + 26 * C * B * K2) * (k : ℝ) ^ 2 := by
    linarith
  have hsum0 : 0 ≤ 6 * blockBound C c N k +
      C * (26 * N * k) * (2 * (Real.exp ε - 1) + 2 * (Cp * (2 + N) ^ 2 * ec)) := by
    have h7 := Real.add_one_le_exp ε
    have h8 : 0 ≤ Cp * (2 + N) ^ 2 * ec := by positivity
    have h9 : 0 ≤ blockBound C c N k := by
      unfold blockBound
      positivity
    have h10 : 0 ≤ C * (26 * N * k) := by positivity
    have h11 := mul_nonneg h10 (show 0 ≤ 2 * (Real.exp ε - 1) + 2 * (Cp * (2 + N) ^ 2 * ec) by
      linarith)
    linarith
  have hmain := mul_le_mul hcount hsum hsum0 (by positivity)
  have hmid : 4 * C * rowK c * ea * N ^ 2 ≤ 4 * C * rowK c * B ^ 2 := by
    rw [mul_assoc _ ea]
    exact mul_le_mul_of_nonneg_left h1 (mul_nonneg (mul_nonneg (by norm_num) hC.le) hK)
  unfold total
  rw [← hea', ← hec']
  refine add_le_add hmid (hmain.trans_eq ?_)
  ring

end SigmaModel.GapRingEntropyStep

namespace SigmaModel

open Gap GapRingEntropyStep

/-- `u.gap.ring-entropy/step`, P2:L6048–6054. -/
theorem GapRingEntropyStep.proof : GapRingEntropyStep.Stmt := by
  intro X _ _ F hF α hα hratio A hA η hη
  obtain ⟨C, c, hC, hc, hreg⟩ := hF
  obtain ⟨CM, hCM, hR⟩ := hratio 1 (4 * α + 4) le_rfl (by linarith)
  have ha := rate_pos hc
  set m : ℝ := 10 * (α + 1) with hm
  set κ : ℝ := m / min (rate c) c with hκ
  have hmin : 0 < min (rate c) c := lt_min ha hc
  have hκ0 : 0 < κ := by
    have : 0 < m := by rw [hm]; linarith
    exact div_pos this hmin
  have hmκ : ∀ a : ℝ, min (rate c) c ≤ a → m ≤ a * κ := by
    intro a h
    have h1 := mul_le_mul_of_nonneg_right h hκ0.le
    have h2 : min (rate c) c * κ = m := by
      rw [hκ]
      field_simp
    linarith
  set K1 : ℝ := 8 * κ + 1 with hK1
  set B : ℝ := A + 2 with hB
  set M : ℝ := CM * 80 ^ (4 * α + 4) with hM
  have hM0 : 0 ≤ M := by positivity
  set Ktot : ℝ := 4 * C * rowK c * B ^ 2 +
    (16 * 80 ^ α * B + 16) *
      (6 * C * rowK c * (3 * (depthG c + B) + 50) +
        26 * C * B * (4 * M + 2 * C * (B + 2) ^ 2)) * K1 ^ 2 with hKtot
  have hev : ∀ᶠ r : ℕ in atTop, 80 ≤ r ∧ 400 * K1 ≤ (r : ℝ) ^ (7 / 8 : ℝ) ∧
      M ≤ (r : ℝ) ^ (4 * α + 4) ∧ Ktot / η ≤ (r : ℝ) ^ (1 / 4 : ℝ) :=
    (eventually_ge_atTop 80).and ((eventually_le_rpow _ (by norm_num)).and
      ((eventually_le_rpow _ (by linarith)).and (eventually_le_rpow _ (by norm_num))))
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.mp hev
  refine ⟨max r₀ 80, le_trans (by norm_num) (le_max_right _ _), ?_⟩
  intro j r hr D hD hfit hlong S T hS hT q
  obtain ⟨h80, h400, hMr, hKr⟩ := hr₀ r ((le_max_left _ _).trans hr)
  obtain ⟨_, hinc, hpar⟩ := hreg j
  have h : Increments (F j) C c := ⟨hC, hc, hinc⟩
  set x : ℝ := (r : ℝ) with hx
  have hx1 : 1 ≤ x := by rw [hx]; exact_mod_cast (show 1 ≤ r by omega)
  have hx0 : 0 < x := by linarith
  have hlog : 0 < Real.log x :=
    Real.log_pos (by rw [hx]; exact_mod_cast (show 1 < r by omega))
  -- the width of the rings
  set k : ℕ := ⌈κ * Real.log x⌉₊ with hk
  have hk1 : 1 ≤ k := Nat.ceil_pos.mpr (mul_pos hκ0 hlog)
  have hkκ : κ * Real.log x ≤ k := Nat.le_ceil _
  have hk8 : (k : ℝ) ≤ K1 * x ^ (1 / 8 : ℝ) := by
    have h1 := Nat.ceil_lt_add_one (mul_pos hκ0 hlog).le
    have h2 := Real.log_le_rpow_div hx0.le (show (0 : ℝ) < 1 / 8 by norm_num)
    have h3 : 1 ≤ x ^ (1 / 8 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
    have h4 := mul_le_mul_of_nonneg_left h2 hκ0.le
    rw [div_div_eq_mul_div, div_one] at h4
    rw [← hk] at h1
    rw [hK1]
    linarith
  have hkr : 400 * k ≤ r := by
    have h1 : 400 * (k : ℝ) ≤ x := by
      have h2 := mul_le_mul_of_nonneg_right h400
        (Real.rpow_nonneg hx0.le (1 / 8 : ℝ))
      rw [← Real.rpow_add hx0, show (7 / 8 : ℝ) + 1 / 8 = 1 by norm_num, Real.rpow_one] at h2
      linarith
    rw [hx] at h1
    exact_mod_cast h1
  -- the length of the pieces
  set r' : ℕ := r / 40 with hr'
  have hr'2 : 2 ≤ r' := by omega
  have hr'x : x / 80 ≤ (r' : ℝ) := by
    have h1 : r ≤ 80 * r' := by omega
    have h2 : x ≤ 80 * (r' : ℝ) := by rw [hx]; exact_mod_cast h1
    linarith
  have hr'1 : (1 : ℝ) ≤ r' := by exact_mod_cast (show 1 ≤ r' by omega)
  have hr'α : (r' : ℝ) ≤ (r' : ℝ) ^ α := by
    simpa using Real.rpow_le_rpow_of_exponent_le hr'1 hα
  set lam : ℕ := ⌊(r' : ℝ) ^ α⌋₊ with hlam
  have hr'α2 : (2 : ℝ) ≤ (r' : ℝ) ^ α := le_trans (by exact_mod_cast hr'2) hr'α
  have hlamle : (lam : ℝ) ≤ (r' : ℝ) ^ α := Nat.floor_le (by positivity)
  have hlamge : (r' : ℝ) ^ α - 1 ≤ lam := (Nat.sub_one_lt_floor _).le
  have hlam1 : 1 ≤ lam := Nat.le_floor (by exact_mod_cast le_trans (by norm_num) hr'α2)
  have hlamx : (x / 80) ^ α / 2 ≤ (lam : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity) hr'x (show 0 ≤ α by linarith)
    linarith
  have Fit : Fits D r k lam := ⟨hD, hfit, hk1, hkr, hlam1⟩
  -- the ratio estimate on small rectangles
  set ε : ℝ := CM * (r' : ℝ) ^ (-(4 * α + 4)) with hε
  have hε0 : 0 ≤ ε := by positivity
  have hεx : ε ≤ M * x ^ (-(4 * α + 4)) := by
    have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hr'x
      (show -(4 * α + 4) ≤ 0 by linarith)
    have h2 : (x / 80) ^ (-(4 * α + 4)) = 80 ^ (4 * α + 4) * x ^ (-(4 * α + 4)) := by
      rw [Real.div_rpow hx0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 80),
        div_inv_eq_mul, mul_comm]
    rw [h2] at h1
    rw [hε, hM, mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 hCM.le
  have hε1 : ε ≤ 1 := by
    refine hεx.trans ?_
    rw [Real.rpow_neg hx0.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hx0 _)]
    exact hMr
  set N : ℕ := D.longest + 2 * r with hN
  have hNx : (N : ℝ) ≤ B * x ^ (α + 1 / 2) := by
    have h1 : x ≤ x ^ (α + 1 / 2) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hx1 (show (1 : ℝ) ≤ α + 1 / 2 by linarith)
    have h2 : (N : ℝ) = (D.longest : ℝ) + 2 * x := by rw [hN, hx]; push_cast; ring
    rw [h2, hB]
    linarith
  have hsmall : ∀ D' : Rectangle (F j).w, D'.valid →
      D'.longest ≤ max (min lam N) (5 * k) → D'.longest + 4 * (r / 40) ≤ (F j).w →
      ∀ S' : (F j).Sites, S' ⊆ D'.sites → Disjoint (S ∪ T) (D'.expand (r / 40)).sites →
        ∀ z, |lr (v := F j) S' (S ∪ T) z| ≤ ε := by
    intro D' hD' hl hf S' hS' hT' z
    have h5k : 5 * k ≤ r' := by omega
    have h1 : (D'.longest : ℝ) ≤ 1 * (r' : ℝ) ^ α := by
      rw [one_mul]
      have h2 : D'.longest ≤ max lam (5 * k) := hl.trans (max_le_max (min_le_left _ _) le_rfl)
      refine (show (D'.longest : ℝ) ≤ max (lam : ℝ) (5 * (k : ℝ)) by exact_mod_cast h2).trans
        (max_le hlamle (le_trans (by exact_mod_cast h5k) hr'α))
    have := hR j r' (by omega) D' hD' hf h1 S' (S ∪ T) hS' hT' z
    rwa [logRatio_eq_lr h] at this
  have hmain := klDiv_central_le h hC hpar Fit hN hS hT q hsmall
  refine le_trans hmain (ENNReal.ofReal_le_ofReal ?_)
  have hea := exp_le_rpow ha.le hx1 (hmκ _ (min_le_left _ _)) hkκ
  have hec := exp_le_rpow hc.le hx1 (hmκ _ (min_le_right _ _)) hkκ
  refine (total_le hC hc hC hα (show 1 ≤ B by rw [hB]; linarith) hx1 (Nat.cast_nonneg _) hNx
    hk1 hlamx hε0 hε1 hεx hM0 hea hec).trans ?_
  -- the bound is of order `r ^ (3/4)`
  have hk2 : (k : ℝ) ^ 2 ≤ K1 ^ 2 * x ^ (1 / 4 : ℝ) := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hk8 2).trans_eq ?_
    rw [mul_pow, pow_two (x ^ (1 / 8 : ℝ)), ← Real.rpow_add hx0]
    norm_num
  have h34 : x ^ (1 / 2 : ℝ) * (k : ℝ) ^ 2 ≤ K1 ^ 2 * x ^ (3 / 4 : ℝ) := by
    refine (mul_le_mul_of_nonneg_left hk2 (Real.rpow_nonneg hx0.le _)).trans_eq ?_
    rw [mul_left_comm, ← Real.rpow_add hx0]
    norm_num
  have h1x : 1 ≤ x ^ (3 / 4 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have hK := rowK_nonneg c
  have hG := depthG_nonneg hc
  have hB0 : 0 ≤ B := by rw [hB]; linarith
  have hfinal : Ktot * x ^ (3 / 4 : ℝ) ≤ η * x := by
    have h1 : Ktot ≤ η * x ^ (1 / 4 : ℝ) := by
      rw [div_le_iff₀ hη] at hKr
      linarith
    refine (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hx0.le _)).trans_eq ?_
    rw [mul_assoc, ← Real.rpow_add hx0, show (1 / 4 : ℝ) + 3 / 4 = 1 by norm_num, Real.rpow_one]
  refine le_trans ?_ hfinal
  rw [hKtot, add_mul (4 * C * rowK c * B ^ 2)]
  refine add_le_add (le_mul_of_one_le_right (by positivity) h1x) ?_
  rw [mul_assoc _ (K1 ^ 2)]
  exact mul_le_mul_of_nonneg_left h34 (by positivity)

end SigmaModel
