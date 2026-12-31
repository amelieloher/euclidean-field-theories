module

public import SigmaModel.Statements.Compact.Kernels
public import SigmaModel.Proofs.Compact.Covariance.Prediction
public import SigmaModel.Proofs.Compact.MinimumMatch.Prediction
public import SigmaModel.Proofs.Compact.Quartic.Geometry

/-!
# The centre spins of `CentreDiskExtension` (P2:L2789–2794)

The centres are within `C τ` of the block spins and within `C τ²` of the unnormalised
prediction, and they change by at most `τ/4` across a fine bond. Also the prediction equation
`K p + Qᵀ (Q p - V) = 0`.
-/

public section

namespace SigmaModel.CentreDiskExtension

open Compact Finset
open scoped RealInnerProductSpace Matrix

/-- Exponential sums with the weight `d²`, uniform on square tori. -/
theorem torus_sq_exp_mass {a : ℝ} (ha : 0 < a) :
    ∃ M : ℝ, 0 < M ∧ ∀ (R : ℕ) [NeZero R] (x : Site R R),
      ∑ y, (siteDist x y : ℝ) ^ 2 * Real.exp (-a * siteDist x y) ≤ M := by
  obtain ⟨B, hB, h⟩ := CompactMinimumComparison.graph_exp_mass (half_pos ha)
  refine ⟨8 / a ^ 2 * B, by positivity, fun R _ x => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h R x) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun y _ => ?_
  set t : ℝ := (siteDist x y : ℝ) with ht
  have h0 : 0 ≤ t := by positivity
  have h1 := Real.quadratic_le_exp_of_nonneg (x := a / 2 * t) (by positivity)
  have h2 : t ^ 2 ≤ 8 / a ^ 2 * Real.exp (a / 2 * t) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg ha.le h0]
  refine (mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _)).trans_eq ?_
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- The bond sum of an exponential weight, uniform on square tori. -/
theorem torus_bond_exp_mass {a : ℝ} (ha : 0 < a) :
    ∃ M : ℝ, 0 < M ∧ ∀ (R : ℕ) [NeZero R] (x : Site R R),
      ∑ e : Bond R, Real.exp (-a * bondDistance x e) ≤ M := by
  obtain ⟨B, hB, h⟩ := CompactMinimumComparison.graph_exp_mass ha
  refine ⟨4 * B, by positivity, fun R _ x => ?_⟩
  have h1 (e : Bond R) : Real.exp (-a * bondDistance x e) ≤
      Real.exp (-a * siteDist x e.1) + Real.exp (-a * siteDist x e.tip) := by
    unfold bondDistance
    rcases le_total (siteDist x e.1) (siteDist x e.tip) with h | h
    · rw [min_eq_left h]
      exact le_add_of_nonneg_right (Real.exp_nonneg _)
    · rw [min_eq_right h]
      exact le_add_of_nonneg_left (Real.exp_nonneg _)
  refine (sum_le_sum fun e _ => h1 e).trans ?_
  rw [sum_add_distrib, Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  have h2 (μ : Fin 2) : ∑ y : Site R R, Real.exp (-a * siteDist x (Bond.tip (y, μ))) ≤ B := by
    have h3 := Equiv.sum_comp (Equiv.addRight (step R R μ))
      (fun y => Real.exp (-a * siteDist x y))
    exact h3.trans_le (h R x)
  have t1 := sum_le_sum (s := (univ : Finset (Fin 2))) (fun (_ : Fin 2) _ => h R x)
  have t2 := sum_le_sum (s := (univ : Finset (Fin 2))) (fun μ _ => h2 μ)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at t1 t2 ⊢
  linarith

/-- The prediction equation `K p + Qᵀ (Q p - V) = 0`. -/
theorem prediction_equation {n : ℕ} (g : Grid) (φ : ℝ → ℝ) (K : Matrix g.X g.X ℝ)
    (h : g.A φ K * g.P φ K = (g.Q φ).transpose) (V : Config g.Y n) (x : g.X) :
    (∑ y, K x y • g.predict φ K V y) +
      ∑ Y, g.Q φ Y x • ((∑ y, g.Q φ Y y • g.predict φ K V y) - (V Y : Amb n)) = 0 := by
  have h1 : ∑ y, g.A φ K x y • g.predict φ K V y = ∑ Y, g.Q φ Y x • (V Y : Amb n) := by
    simp only [Grid.predict, smul_sum, smul_smul]
    rw [sum_comm]
    refine sum_congr rfl fun Y _ => ?_
    rw [← sum_smul]
    congr 1
    have := congrFun (congrFun h x) Y
    rwa [Matrix.mul_apply] at this
  have h2 : ∑ y, g.A φ K x y • g.predict φ K V y =
      (∑ y, K x y • g.predict φ K V y) +
        ∑ Y, g.Q φ Y x • ∑ y, g.Q φ Y y • g.predict φ K V y := by
    simp only [smul_sum, smul_smul]
    rw [sum_comm (f := fun Y y => (g.Q φ Y x * g.Q φ Y y) • g.predict φ K V y),
      ← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    rw [← sum_smul, ← add_smul]
    congr 1
  simp only [smul_sub, sum_sub_distrib]
  rw [← add_sub_assoc, ← h2, h1, sub_self]

private theorem norm_predict_sub_one {n : ℕ} {p e : Amb n} {s t : ℝ} (he : ‖e‖ = 1)
    (h1 : |⟪e, p⟫ - 1| ≤ s) (h2 : ‖p - e‖ ≤ t) :
    |‖p‖ - 1| ≤ s * (2 + s) + t ^ 2 := by
  set c := ⟪e, p⟫ with hc
  have horth : ‖p - c • e‖ ^ 2 = ‖p‖ ^ 2 - c ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, he, real_inner_comm, ← hc,
      Real.norm_eq_abs, mul_one, sq_abs]
    ring
  have hle : ‖p - c • e‖ ^ 2 ≤ ‖p - e‖ ^ 2 := by
    have h3 : ‖p - e‖ ^ 2 = ‖p‖ ^ 2 - 2 * c + 1 := by
      rw [norm_sub_sq_real, he, real_inner_comm, ← hc]
      ring
    rw [horth, h3]
    nlinarith [sq_nonneg (c - 1)]
  have ht : ‖p - c • e‖ ^ 2 ≤ t ^ 2 := hle.trans (pow_le_pow_left₀ (norm_nonneg _) h2 2)
  have h4 : |‖p‖ - 1| ≤ |‖p‖ ^ 2 - 1| := by
    have h5 : ‖p‖ ^ 2 - 1 = (‖p‖ - 1) * (‖p‖ + 1) := by ring
    rw [h5, abs_mul]
    refine le_mul_of_one_le_right (abs_nonneg _) ?_
    rw [abs_of_nonneg (by positivity : 0 ≤ ‖p‖ + 1)]
    linarith [norm_nonneg p]
  refine h4.trans ?_
  have h6 : ‖p‖ ^ 2 - 1 = (c - 1) * (c - 1 + 2) + ‖p - c • e‖ ^ 2 := by
    rw [horth]
    ring
  rw [h6]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    have h7 : |c - 1 + 2| ≤ s + 2 := (abs_add_le _ _).trans (by
      rw [Nat.abs_ofNat]
      linarith)
    have hs : 0 ≤ s := (abs_nonneg _).trans h1
    calc |c - 1| * |c - 1 + 2| ≤ s * (s + 2) := mul_le_mul h1 h7 (abs_nonneg _) hs
      _ = s * (2 + s) := by ring
  · rwa [abs_of_nonneg (sq_nonneg _)]

private theorem norm_hat_sub {n : ℕ} {p : Amb n} (hp : 0 < ‖p‖) : ‖hat p - p‖ = |‖p‖ - 1| := by
  have h : hat p - p = (‖p‖⁻¹ - 1) • p := by rw [sub_smul, one_smul, hat]
  rw [h, norm_smul, Real.norm_eq_abs]
  calc |‖p‖⁻¹ - 1| * ‖p‖ = |(‖p‖⁻¹ - 1) * ‖p‖| := by rw [abs_mul, abs_norm]
    _ = |‖p‖ - 1| := by
        rw [sub_mul, inv_mul_cancel₀ hp.ne', one_mul, abs_sub_comm]

/-- The second-order defect of the length of the prediction. -/
private theorem predict_length (n : ℕ) {a B D : ℝ} (ha : 0 < a) (hB : 0 < B) (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : Grid) (φ : ℝ → ℝ) (K : Matrix g.X g.X ℝ),
      (∀ x, ∑ Y, g.P φ K x Y = 1) → g.PredictionBound φ K a B →
      ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∀ V : Config g.Y n, (∀ e, chord V e ≤ 2 * τ) → ∀ x,
        ‖g.predict φ K V x - (V (g.index x) : Amb n)‖ ≤ D * (2 * τ) →
        |‖g.predict φ K V x‖ - 1| ≤ C * τ ^ 2 := by
  obtain ⟨M, hM, hmass⟩ := torus_sq_exp_mass ha
  refine ⟨2 * B * M * (2 + 2 * B * M) + 4 * D ^ 2, by positivity, ?_⟩
  intro g φ K hrow hP τ hτ hτ1 V hV x hclose
  set e : Amb n := (V (g.index x) : Amb n) with he
  have he1 : ‖e‖ = 1 := by simp [e]
  set p := g.predict φ K V x with hp
  have hinner : ⟪e, p⟫ - 1 = -∑ Y, g.P φ K x Y * (‖(V Y : Amb n) - e‖ ^ 2 / 2) := by
    have h1 (Y : g.Y) : ‖(V Y : Amb n) - e‖ ^ 2 / 2 = 1 - ⟪e, (V Y : Amb n)⟫ := by
      rw [norm_sub_sq_real, he1, real_inner_comm,
        show ‖(V Y : Amb n)‖ = 1 by simp]
      ring
    simp only [h1, mul_sub, mul_one, sum_sub_distrib, hrow]
    rw [hp, Grid.predict, inner_sum]
    simp only [real_inner_smul_right]
    ring
  have hs : |⟪e, p⟫ - 1| ≤ 2 * B * M * τ ^ 2 := by
    rw [hinner, abs_neg]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have h2 (Y : g.Y) : |g.P φ K x Y * (‖(V Y : Amb n) - e‖ ^ 2 / 2)| ≤
        2 * B * τ ^ 2 * ((siteDist (g.index x) Y : ℝ) ^ 2 *
          Real.exp (-a * siteDist (g.index x) Y)) := by
      have h3 : |g.P φ K x Y| ≤ B * Real.exp (-a * siteDist (g.index x) Y) :=
        (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))).trans
          (hP x Y 0)
      have h4 : ‖(V Y : Amb n) - e‖ ≤ siteDist (g.index x) Y * (2 * τ) :=
        CompactQuartic.chord_distance V hV (g.index x) Y
      have h5 := pow_le_pow_left₀ (norm_nonneg _) h4 2
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖(V Y : Amb n) - e‖ ^ 2 / 2)]
      refine (mul_le_mul h3 (div_le_div_of_nonneg_right h5 zero_le_two) (by positivity)
        (by positivity)).trans_eq ?_
      ring
    refine (sum_le_sum fun Y _ => h2 Y).trans ?_
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (hmass g.coarse (g.index x))
      (by positivity)).trans_eq ?_
    ring
  have h := norm_predict_sub_one he1 hs hclose
  refine h.trans ?_
  have hτ2 : τ ^ 2 ≤ 1 := pow_le_one₀ hτ.le hτ1
  have h1 : 2 * B * M * τ ^ 2 ≤ 2 * B * M := mul_le_of_le_one_right (by positivity) hτ2
  calc 2 * B * M * τ ^ 2 * (2 + 2 * B * M * τ ^ 2) + (D * (2 * τ)) ^ 2
      ≤ 2 * B * M * τ ^ 2 * (2 + 2 * B * M) + (D * (2 * τ)) ^ 2 := by gcongr
    _ = (2 * B * M * (2 + 2 * B * M) + 4 * D ^ 2) * τ ^ 2 := by ring

/-- The three estimates for the centre spins. The scale `L₀` depends only on the
prediction constants. -/
theorem centre_geometry (n : ℕ) (hn : 3 ≤ n) (a B : ℝ) (ha : 0 < a) (hB : 0 < B) :
    ∃ L₀ : ℕ, 10 ≤ L₀ ∧ ∀ Cc ac : ℝ, 0 < Cc → 0 < ac →
    ∃ C τ₀ : ℝ, 0 < C ∧ 0 < τ₀ ∧
    ∀ (g : Grid), g.Legal → L₀ ≤ g.L → ∀ (φ : ℝ → ℝ) (K : Matrix g.X g.X ℝ),
      (∀ x, ∑ Y, g.P φ K x Y = 1) → g.PredictionBound φ K a B →
      ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → ∀ V : Config g.Y n, (∀ e, chord V e ≤ 2 * τ) →
      ∀ S : g.X → Amb n,
        (∀ x, ‖S x - g.T φ K V x‖ ≤
          Cc * (τ ^ 2 * g.majorant ac V x + g.majorant ac V x ^ 2)) →
        (∀ x, ‖S x - (V (g.index x) : Amb n)‖ ≤ C * τ) ∧
        (∀ x, ‖S x - g.predict φ K V x‖ ≤ C * τ ^ 2) ∧
        ∀ x μ, ‖S (x + step g.fine g.fine μ) - S x‖ ≤ τ / 4 := by
  obtain ⟨D, τp, hD, hτp, htr⟩ := CompactPredictionTransfer.proof n hn a B ha hB
  refine ⟨max 10 ⌈16 * D⌉₊, le_max_left _ _, fun Cc ac hCc hac => ?_⟩
  obtain ⟨N, hN, hbond⟩ := torus_bond_exp_mass hac
  obtain ⟨Cp, hCp, hlen⟩ := predict_length n ha hB hD
  set W : ℝ := Cc * (2 * N + (2 * N) ^ 2) with hW
  have hW0 : 0 < W := by positivity
  set C : ℝ := W + Cp + 2 * D with hC
  set τ₀ : ℝ := min 1 (min (τp / 2) (1 / (16 * W))) with hτ₀
  refine ⟨C, τ₀, by positivity, by positivity, ?_⟩
  intro g hg hL φ K hrow hP τ hτ hτle V hV S hS
  have hτ1 : τ ≤ 1 := hτle.trans (min_le_left _ _)
  have hτp' : 2 * τ ≤ τp := by
    have := hτle.trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hτW : 16 * W * τ ≤ 1 := by
    have h := hτle.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have htrans := htr g φ K hg hrow hP (2 * τ) (by positivity) hτp' V hV
  have hmaj (x : g.X) : g.majorant ac V x ≤ 2 * N * τ := by
    unfold Grid.majorant
    refine (sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hV e) (Real.exp_nonneg _)).trans ?_
    rw [← sum_mul]
    exact (mul_le_mul_of_nonneg_right (hbond g.coarse (g.index x)) (by positivity)).trans_eq
      (by ring)
  have hmaj0 (x : g.X) : 0 ≤ g.majorant ac V x :=
    sum_nonneg fun e _ => mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
  have hST (x : g.X) : ‖S x - g.T φ K V x‖ ≤ W * τ ^ 2 := by
    refine (hS x).trans ?_
    rw [hW, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hCc.le
    have h1 : τ ^ 2 * g.majorant ac V x ≤ τ ^ 2 * (2 * N) :=
      mul_le_mul_of_nonneg_left ((hmaj x).trans (mul_le_of_le_one_right (by positivity) hτ1))
        (sq_nonneg _)
    have h2 := pow_le_pow_left₀ (hmaj0 x) (hmaj x) 2
    calc _ ≤ τ ^ 2 * (2 * N) + (2 * N * τ) ^ 2 := add_le_add h1 h2
      _ = (2 * N + (2 * N) ^ 2) * τ ^ 2 := by ring
  have hTp (x : g.X) : ‖g.T φ K V x - g.predict φ K V x‖ ≤ Cp * τ ^ 2 := by
    have h := htrans x 0
    rw [Grid.T, norm_hat_sub (by linarith [h.2.1])]
    exact hlen g φ K hrow hP τ hτ hτ1 V hV x h.1
  have hSp (x : g.X) : ‖S x - g.predict φ K V x‖ ≤ (W + Cp) * τ ^ 2 := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (g.T φ K V x) _).trans ?_
    rw [add_mul]
    exact add_le_add (hST x) (hTp x)
  have hτsq : τ ^ 2 ≤ τ := by
    rw [sq]
    exact mul_le_of_le_one_left hτ.le hτ1
  refine ⟨fun x => ?_, fun x => ?_, fun x μ => ?_⟩
  · refine (norm_sub_le_norm_sub_add_norm_sub _ (g.predict φ K V x) _).trans ?_
    have h1 := (htrans x 0).1
    have h2 := (hSp x).trans (mul_le_mul_of_nonneg_left hτsq (by positivity))
    rw [hC]
    linarith
  · refine (hSp x).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    linarith
  · have h1 := (htrans x μ).2.2
    have hDL : 16 * D ≤ (g.L : ℝ) := by
      refine (Nat.le_ceil _).trans ?_
      exact_mod_cast (le_max_right 10 ⌈16 * D⌉₊).trans hL
    have hLpos : (0 : ℝ) < g.L := lt_of_lt_of_le (by positivity) hDL
    have hT : ‖g.T φ K V (x + step g.fine g.fine μ) - g.T φ K V x‖ ≤ τ / 8 := by
      refine le_of_mul_le_mul_left (h1.trans ?_) hLpos
      have := mul_le_mul_of_nonneg_right hDL hτ.le
      linarith
    have h2 := hST (x + step g.fine g.fine μ)
    have h3 := hST x
    rw [norm_sub_rev] at h3
    have h4 : W * τ ^ 2 ≤ τ / 16 := by
      have := mul_le_mul_of_nonneg_right hτW hτ.le
      nlinarith
    have s1 := norm_sub_le_norm_sub_add_norm_sub (S (x + step g.fine g.fine μ))
      (g.T φ K V (x + step g.fine g.fine μ)) (S x)
    have s2 := norm_sub_le_norm_sub_add_norm_sub
      (g.T φ K V (x + step g.fine g.fine μ)) (g.T φ K V x) (S x)
    linarith

end SigmaModel.CentreDiskExtension
