module

public import SigmaModel.Proofs.Stiff.DiskExtension.Spin
public import SigmaModel.Proofs.Compact.Quartic.Geometry
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# The energy without its Gaussian part in centre coordinates (P2:L2789–2796)

`F(u) = [quadratic of K + observation](q(u)) - quadratic of A at (E u) + rem(q(u))
  - log Z(q(u))/b + area(u)/(2b)`, where `q(u)` are the spins in the centre frame.
On the box `|u| < τ/8` its second derivative in site directions is `O(τ)` and its first
derivative is `O(τ²)` at the origin.
-/

public section

namespace SigmaModel.CentreDiskExtension

open Compact Finset Filter
open scoped Topology RealInnerProductSpace

/-- The ingredients of the energy. -/
structure Data (g : Grid) (n d : ℕ) where
  T : CentreFrame g.X n d
  φ : ℝ → ℝ
  K : Matrix g.X g.X ℝ
  V : g.Y → Amb n
  p : g.X → Amb n
  rem : (g.X → Amb n) → ℝ
  lz : (g.X → Amb n) → ℝ
  b : ℝ

namespace Data

variable {g : Grid} {n d : ℕ} (D : Data g n d)

/-- The frame as a linear map of all tangent coordinates. -/
noncomputable def frameL : (g.X → Amb d) →L[ℝ] (g.X → Amb n) :=
  ContinuousLinearMap.pi fun x => (D.T.e x).comp (ContinuousLinearMap.proj x)

theorem frameL_apply (u : g.X → Amb d) (x : g.X) : D.frameL u x = D.T.e x (u x) := (rfl)

theorem frameL_single (x : g.X) (a : Amb d) :
    D.frameL (Pi.single x a) = Pi.single x (D.T.e x a) := by
  funext y
  rw [frameL_apply]
  by_cases h : y = x
  · subst y
    simp
  · simp [Pi.single_eq_of_ne h]

/-- Quadratic and observation part, less the Gaussian. -/
noncomputable def main (u : g.X → Amb d) : ℝ :=
  quadForm D.K (D.T.spin u) + blockCost g D.φ D.V (D.T.spin u) -
    quadForm (g.A D.φ D.K) (D.frameL u)

/-- The sum of the area terms. -/
noncomputable def area (_D : Data g n d) (u : g.X → Amb d) : ℝ := ∑ x, areaLog (u x)

/-- The energy without its Gaussian part. -/
@[expose] noncomputable def F (u : g.X → Amb d) : ℝ :=
  D.main u + D.rem (D.T.spin u) - D.lz (D.T.spin u) / D.b + D.area u / (2 * D.b)

theorem F_eq (u : g.X → Amb d) :
    D.F u = quadForm D.K (D.T.spin u) + blockCost g D.φ D.V (D.T.spin u) -
      quadForm (g.A D.φ D.K) (D.frameL u) + D.rem (D.T.spin u) - D.lz (D.T.spin u) / D.b +
      (∑ x, areaLog (u x)) / (2 * D.b) := (rfl)

/-- The box of tangent coordinates. -/
@[expose] def box (τ : ℝ) : Set (g.X → Amb d) := {u | ∀ x, ‖u x‖ < τ / 8}

/-- The estimates used for the bounds. -/
structure Bounds (τ C Km K0 R1 Ch : ℝ) (Γ ξ : g.X → g.X → ℝ) : Prop where
  τ_pos : 0 < τ
  τ_le : τ ≤ 1
  C_pos : 0 < C
  small : (2 * C + 1) * τ ≤ 1 / 10
  b_pos : 0 < D.b
  b_le : 1 / D.b ≤ τ ^ 2
  near : ∀ x, ‖D.T.S x - D.V (g.index x)‖ ≤ C * τ
  pred : ∀ x, ‖D.T.S x - D.p x‖ ≤ C * τ ^ 2
  step : ∀ x μ, ‖D.T.S (x + SigmaModel.step g.fine g.fine μ) - D.T.S x‖ ≤ τ / 4
  V_unit : ∀ Y, ‖D.V Y‖ = 1
  Q_nonneg : ∀ Y x, 0 ≤ g.Q D.φ Y x
  Q_sum : ∀ Y, ∑ x, g.Q D.φ Y x = 1
  K_symm : ∀ x y, D.K x y = D.K y x
  K_row : ∀ x, ∑ y, D.K x y = 0
  K_mass : ∀ x, ∑ y, |D.K x y| ≤ K0
  K_moment : ∀ x, ∑ y, |D.K x y| * siteDist x y ≤ Km
  equation : ∀ x, (∑ y, D.K x y • D.p y) +
    ∑ Y, g.Q D.φ Y x • ((∑ y, g.Q D.φ Y y • D.p y) - D.V Y) = 0
  rem_smooth : ∀ q : Config g.X n, q ∈ chart τ →
    ContDiffAt ℝ (⊤ : ℕ∞) D.rem (fun x => (q x : Amb n))
  lz_smooth : ∀ q : Config g.X n, q ∈ chart τ →
    ContDiffAt ℝ (⊤ : ℕ∞) D.lz (fun x => (q x : Amb n))
  rem_one : ∀ q : Config g.X n, q ∈ chart τ → ∀ x v, ‖v‖ ≤ 1 →
    |fderiv ℝ D.rem (fun x => (q x : Amb n)) (Pi.single x v)| ≤ R1 * τ ^ 2
  rem_two : ∀ q : Config g.X n, q ∈ chart τ → ∀ x y v w, ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
    |hess D.rem (fun x => (q x : Amb n)) (Pi.single x v) (Pi.single y w)| ≤ τ * Γ x y
  lz_one : ∀ q : Config g.X n, q ∈ chart τ → ∀ x v, ‖v‖ ≤ 1 →
    |fderiv ℝ D.lz (fun x => (q x : Amb n)) (Pi.single x v)| ≤ Ch
  lz_two : ∀ q : Config g.X n, q ∈ chart τ → ∀ x y v w, ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
    |hess D.lz (fun x => (q x : Amb n)) (Pi.single x v) (Pi.single y w)| ≤ Ch * ξ x y

/-- The majorant of the second derivative. -/
@[expose] noncomputable def kernel (C Km R1 Ch : ℝ) (Γ ξ : g.X → g.X → ℝ) (x y : g.X) : ℝ :=
  |D.K x y| + (if g.index x = g.index y then 122 * (2 * C + 1) else 0) +
    4 * Γ x y + 4 * Ch * ξ x y +
    (if x = y then 4 * Km + 24 * (2 * C + 1) + 4 * R1 + 4 * Ch + 3 else 0)

/-- The constant of the first derivative at the origin. -/
@[expose] def gradConst (C K0 R1 Ch : ℝ) : ℝ := K0 * C + C + 8 * (2 * C + 1) ^ 2 + R1 + Ch

variable {D} {τ C Km K0 R1 Ch : ℝ} {Γ ξ : g.X → g.X → ℝ}

theorem lt_one_of_box (H : D.Bounds τ C Km K0 R1 Ch Γ ξ) {u : g.X → Amb d} (hu : u ∈ box τ)
    (x : g.X) : ‖u x‖ < 1 := by
  linarith [hu x, H.τ_le]

theorem le_half_of_box (H : D.Bounds τ C Km K0 R1 Ch Γ ξ) {u : g.X → Amb d} (hu : u ∈ box τ)
    (x : g.X) : ‖u x‖ ≤ 1 / 2 := by
  linarith [hu x, H.τ_le]

theorem zero_mem_box (H : D.Bounds τ C Km K0 R1 Ch Γ ξ) : (0 : g.X → Amb d) ∈ box τ := by
  intro x
  rw [Pi.zero_apply, norm_zero]
  linarith [H.τ_pos]

theorem isOpen_box (τ : ℝ) : IsOpen (box (g := g) (d := d) τ) := by
  have h : box (g := g) (d := d) τ = ⋂ x, {u : g.X → Amb d | ‖u x‖ < τ / 8} := by
    ext u
    simp [box]
  rw [h]
  exact isOpen_iInter_of_finite fun x =>
    isOpen_lt (continuous_apply x).norm continuous_const

theorem convex_box (τ : ℝ) : Convex ℝ (box (g := g) (d := d) τ) := by
  intro u hu v hv s t hs ht hst x
  have h : (s • u + t • v) x ∈ Metric.ball (0 : Amb d) (τ / 8) :=
    convex_ball (0 : Amb d) (τ / 8) (by simpa using hu x) (by simpa using hv x) hs ht hst
  simpa using h

/-- The spins of the box as a configuration. -/
theorem exists_config (H : D.Bounds τ C Km K0 R1 Ch Γ ξ) {u : g.X → Amb d} (hu : u ∈ box τ) :
    ∃ q : Config g.X n, q ∈ chart τ ∧ (fun x => (q x : Amb n)) = D.T.spin u := by
  have hn (x : g.X) : ‖D.T.spin u x‖ = 1 := D.T.norm_spin (lt_one_of_box H hu x)
  let q : Config g.X n := fun x => ⟨D.T.spin u x, by simpa using hn x⟩
  refine ⟨q, fun e => ?_, rfl⟩
  obtain ⟨x, μ⟩ := e
  have h (y : g.X) : ‖D.T.spin u y - D.T.S y‖ ≤ τ / 4 := by
    refine (D.T.norm_spin_sub (lt_one_of_box H hu y)).trans ?_
    linarith [hu y]
  change ‖D.T.spin u x - D.T.spin u (x + SigmaModel.step g.fine g.fine μ)‖ < τ
  have h1 := h x
  have h2 := h (x + SigmaModel.step g.fine g.fine μ)
  have h3 := H.step x μ
  rw [norm_sub_rev] at h2 h3
  have s1 := norm_sub_le_norm_sub_add_norm_sub (D.T.spin u x) (D.T.S x)
    (D.T.spin u (x + SigmaModel.step g.fine g.fine μ))
  have s2 := norm_sub_le_norm_sub_add_norm_sub (D.T.S x)
    (D.T.S (x + SigmaModel.step g.fine g.fine μ))
    (D.T.spin u (x + SigmaModel.step g.fine g.fine μ))
  linarith [H.τ_pos]

theorem spin_dist (H : D.Bounds τ C Km K0 R1 Ch Γ ξ) {u : g.X → Amb d} (hu : u ∈ box τ)
    (x y : g.X) : ‖D.T.spin u y - D.T.spin u x‖ ≤ siteDist x y * τ := by
  obtain ⟨q, hq, he⟩ := exists_config H hu
  rw [← he]
  exact CompactQuartic.chord_distance q (fun e => (hq e).le) x y

theorem mean_near (H : D.Bounds τ C Km K0 R1 Ch Γ ξ) {Y : g.Y} {q : g.X → Amb n} {r : ℝ}
    (h : ∀ x, g.index x = Y → ‖q x - D.V Y‖ ≤ r) : ‖meanL g D.φ Y q - D.V Y‖ ≤ r := by
  have he : meanL g D.φ Y q - D.V Y = ∑ x, g.Q D.φ Y x • (q x - D.V Y) := by
    simp only [meanL_apply, smul_sub, sum_sub_distrib, ← sum_smul, H.Q_sum, one_smul]
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  have h1 (x : g.X) : ‖g.Q D.φ Y x • (q x - D.V Y)‖ ≤ g.Q D.φ Y x * r := by
    rw [norm_smul, Real.norm_of_nonneg (H.Q_nonneg Y x)]
    by_cases hx : g.index x = Y
    · exact mul_le_mul_of_nonneg_left (h x hx) (H.Q_nonneg Y x)
    · rw [Q_eq_zero g D.φ hx, zero_mul, zero_mul]
  refine (sum_le_sum fun x _ => h1 x).trans_eq ?_
  rw [← sum_mul, H.Q_sum, one_mul]

theorem spin_near_block (H : D.Bounds τ C Km K0 R1 Ch Γ ξ) {u : g.X → Amb d} (hu : u ∈ box τ)
    (x : g.X) : ‖D.T.spin u x - D.V (g.index x)‖ ≤ (2 * C + 1) * τ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (D.T.S x) _).trans ?_
  have h1 := D.T.norm_spin_sub (lt_one_of_box H hu x)
  have h2 := H.near x
  have h3 := hu x
  have h4 := mul_pos H.C_pos H.τ_pos
  linarith [H.τ_pos]

theorem mean_spin_near (H : D.Bounds τ C Km K0 R1 Ch Γ ξ) {u : g.X → Amb d} (hu : u ∈ box τ)
    (Y : g.Y) : ‖meanL g D.φ Y (D.T.spin u) - D.V Y‖ ≤ (2 * C + 1) * τ :=
  mean_near H fun x hx => hx ▸ spin_near_block H hu x

theorem mean_ne_zero (H : D.Bounds τ C Km K0 R1 Ch Γ ξ) {u : g.X → Amb d} (hu : u ∈ box τ)
    (Y : g.Y) : meanL g D.φ Y (D.T.spin u) ≠ 0 := by
  intro h
  have h1 := mean_spin_near H hu Y
  rw [h, zero_sub, norm_neg, H.V_unit] at h1
  linarith [H.small]

/-- The mean of the centres has length one up to second order. -/
theorem mean_center_length (H : D.Bounds τ C Km K0 R1 Ch Γ ξ) (Y : g.Y) :
    |‖meanL g D.φ Y D.T.S‖ - 1| ≤ ((2 * C + 1) * τ) ^ 2 := by
  have hle : ‖meanL g D.φ Y D.T.S‖ ≤ 1 := by
    rw [meanL_apply]
    refine (norm_sum_le _ _).trans ?_
    rw [← H.Q_sum Y]
    exact sum_le_sum fun x _ => by
      rw [norm_smul, Real.norm_of_nonneg (H.Q_nonneg Y x), D.T.unit, mul_one]
  obtain ⟨x0, hx0⟩ : ∃ x0, g.index x0 = Y := by
    by_contra h
    push Not at h
    have h1 := H.Q_sum Y
    rw [sum_eq_zero fun x _ => Q_eq_zero g D.φ (h x)] at h1
    exact zero_ne_one h1
  have hlow : 1 - (2 * C * τ) ^ 2 / 2 ≤ ⟪D.T.S x0, meanL g D.φ Y D.T.S⟫ := by
    rw [meanL_apply, inner_sum]
    have h1 (x : g.X) : g.Q D.φ Y x * (1 - (2 * C * τ) ^ 2 / 2) ≤
        ⟪D.T.S x0, g.Q D.φ Y x • D.T.S x⟫ := by
      rw [real_inner_smul_right]
      by_cases hx : g.index x = Y
      · apply mul_le_mul_of_nonneg_left _ (H.Q_nonneg Y x)
        have h2 := norm_sub_sq_real (D.T.S x0) (D.T.S x)
        rw [D.T.unit, D.T.unit] at h2
        have h3 : ‖D.T.S x0 - D.T.S x‖ ≤ 2 * C * τ := by
          refine (norm_sub_le_norm_sub_add_norm_sub _ (D.V Y) _).trans ?_
          have a := H.near x0
          have b := H.near x
          rw [hx0] at a
          rw [hx, norm_sub_rev] at b
          linarith
        have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
        linarith
      · rw [Q_eq_zero g D.φ hx, zero_mul, zero_mul]
    refine le_trans (le_of_eq ?_) (sum_le_sum fun x _ => h1 x)
    rw [← sum_mul, H.Q_sum, one_mul]
  have hcs := real_inner_le_norm (D.T.S x0) (meanL g D.φ Y D.T.S)
  rw [D.T.unit, one_mul] at hcs
  have hsq : (2 * C * τ) ^ 2 / 2 ≤ ((2 * C + 1) * τ) ^ 2 := by
    have h1 : (2 * C * τ) ^ 2 ≤ ((2 * C + 1) * τ) ^ 2 :=
      pow_le_pow_left₀ (by have := H.C_pos; have := H.τ_pos; positivity)
        (mul_le_mul_of_nonneg_right (by linarith) H.τ_pos.le) 2
    linarith [sq_nonneg (2 * C * τ)]
  rw [abs_le]
  constructor
  · linarith
  · linarith [sq_nonneg ((2 * C + 1) * τ)]

theorem contDiffAt_main (H : D.Bounds τ C Km K0 R1 Ch Γ ξ) {u : g.X → Amb d} (hu : u ∈ box τ)
    {m : ℕ∞} : ContDiffAt ℝ m D.main u := by
  have hs : ContDiffAt ℝ m D.T.spin u := D.T.contDiffAt_spin (lt_one_of_box H hu)
  exact (((contDiff_quadForm D.K).contDiffAt.comp u hs).add
    ((contDiffAt_blockCost g D.φ D.V (mean_ne_zero H hu)).comp u hs)).sub
    (((contDiff_quadForm (g.A D.φ D.K)).comp D.frameL.contDiff).contDiffAt)

theorem A_apply (x y : g.X) : g.A D.φ D.K x y =
    D.K x y + if g.index x = g.index y then g.Q D.φ (g.index x) x * g.Q D.φ (g.index x) y
      else 0 := by
  have h : ((g.Q D.φ).transpose * g.Q D.φ) x y =
      g.Q D.φ (g.index x) x * g.Q D.φ (g.index x) y := by
    rw [Matrix.mul_apply]
    exact sum_eq_single (g.index x)
      (fun Y _ hy => by simp [Q_eq_zero g D.φ (Ne.symm hy)]) (by simp)
  change D.K x y + ((g.Q D.φ).transpose * g.Q D.φ) x y = _
  rw [h]
  split_ifs with hxy
  · rfl
  · rw [Q_eq_zero g D.φ (Ne.symm hxy), mul_zero]

theorem A_symm (H : D.Bounds τ C Km K0 R1 Ch Γ ξ) (x y : g.X) :
    g.A D.φ D.K x y = g.A D.φ D.K y x := by
  rw [A_apply, A_apply, H.K_symm]
  by_cases h : g.index x = g.index y
  · rw [ite_eq_left h, ite_eq_left h.symm, h, mul_comm]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

private theorem Q_le_one (H : D.Bounds τ C Km K0 R1 Ch Γ ξ) (Y : g.Y) (x : g.X) :
    g.Q D.φ Y x ≤ 1 := by
  rw [← H.Q_sum Y]
  exact single_le_sum (f := fun x => g.Q D.φ Y x) (fun z _ => H.Q_nonneg Y z) (mem_univ x)

private theorem hess_main_eq (H : D.Bounds τ C Km K0 R1 Ch Γ ξ) {u : g.X → Amb d}
    (hu : u ∈ box τ) (x y : g.X) (a b : Amb d) :
    hess D.main u (Pi.single x a) (Pi.single y b) =
      D.K x y * (⟪D.T.lin u x a, D.T.lin u y b⟫ - ⟪D.T.e x a, D.T.e y b⟫) +
      (if g.index x = g.index y then
        g.Q D.φ (g.index x) x * g.Q D.φ (g.index x) y *
          (hess (cost (D.V (g.index x))) (meanL g D.φ (g.index x) (D.T.spin u))
            (D.T.lin u x a) (D.T.lin u y b) - ⟪D.T.e x a, D.T.e y b⟫) else 0) +
      (if x = y then
        ⟪∑ z, D.K x z • D.T.spin u z, D.T.curv u x a b⟫ +
          g.Q D.φ (g.index x) x * fderiv ℝ (cost (D.V (g.index x)))
            (meanL g D.φ (g.index x) (D.T.spin u)) (D.T.curv u x a b) else 0) := by
  have hl := lt_one_of_box H hu
  have hs : ContDiffAt ℝ 2 D.T.spin u := D.T.contDiffAt_spin hl
  have h1 : ContDiffAt ℝ 2 (quadForm D.K) (D.T.spin u) := (contDiff_quadForm D.K).contDiffAt
  have h2 : ContDiffAt ℝ 2 (blockCost g D.φ D.V) (D.T.spin u) :=
    contDiffAt_blockCost g D.φ D.V (mean_ne_zero H hu)
  have h3 : ContDiffAt ℝ 2 (quadForm (n := n) (g.A D.φ D.K)) (D.frameL u) :=
    (contDiff_quadForm _).contDiffAt
  have h1' : ContDiffAt ℝ 2 (fun v => quadForm D.K (D.T.spin v)) u := h1.comp u hs
  have h2' : ContDiffAt ℝ 2 (fun v => blockCost g D.φ D.V (D.T.spin v)) u := h2.comp u hs
  have h3' : ContDiffAt ℝ 2 (fun v => quadForm (g.A D.φ D.K) (D.frameL v)) u :=
    h3.comp u D.frameL.contDiff.contDiffAt
  unfold main
  rw [hess_sub (h1'.add h2') h3', hess_add h1' h2']
  rw [D.T.hess_comp_spin hl h1, D.T.hess_comp_spin hl h2,
    hess_comp_clm D.frameL h3, frameL_single, frameL_single,
    hess_quadForm _ H.K_symm, hess_quadForm _ (A_symm H), A_apply,
    hess_blockCost g D.φ D.V (mean_ne_zero H hu), fderiv_quadForm _ H.K_symm,
    fderiv_blockCost g D.φ D.V (mean_ne_zero H hu)]
  by_cases hxy : x = y
  · subst y
    simp only [ite_true]
    ring
  · simp only [ite_eq_right hxy]
    split_ifs <;> ring

private theorem abs_cost_term (H : D.Bounds τ C Km K0 R1 Ch Γ ξ) {u : g.X → Amb d}
    (hu : u ∈ box τ) (x y : g.X) (hxy : g.index x = g.index y) {a b : Amb d} (ha : ‖a‖ ≤ 1)
    (hb : ‖b‖ ≤ 1)
    (hin : |⟪D.T.lin u x a, D.T.lin u y b⟫ - ⟪D.T.e x a, D.T.e y b⟫| ≤ τ) :
    |hess (cost (D.V (g.index x))) (meanL g D.φ (g.index x) (D.T.spin u))
      (D.T.lin u x a) (D.T.lin u y b) - ⟪D.T.e x a, D.T.e y b⟫| ≤
      122 * (2 * C + 1) * τ := by
  set δ := (2 * C + 1) * τ with hδ
  set W := D.V (g.index x) with hW
  set m := meanL g D.φ (g.index x) (D.T.spin u) with hm
  have hδ0 : 0 ≤ δ := by
    have := H.C_pos
    have := H.τ_pos
    positivity
  have hmn : ‖m - W‖ ≤ δ := mean_spin_near H hu _
  have hWu : ‖W‖ = 1 := H.V_unit _
  set h := D.T.lin u x a with hh
  set k := D.T.lin u y b with hk
  have hhalf (z : Amb n) (hz : ‖z‖ ≤ 2) : ‖(2 : ℝ)⁻¹ • z‖ ≤ 1 := by
    rw [norm_smul, norm_inv, Real.norm_ofNat]
    linarith
  have h2 : ‖h‖ ≤ 2 := D.T.norm_lin_le (le_half_of_box H hu x) ha
  have k2 : ‖k‖ ≤ 2 := D.T.norm_lin_le (le_half_of_box H hu y) hb
  have hc := abs_hess_cost_sub_le (V := W) (m := m) hWu H.small hmn (hhalf h h2) (hhalf k k2)
  have hc' : |hess (cost W) m h k - (⟪h, k⟫ - ⟪W, h⟫ * ⟪W, k⟫)| ≤ 120 * δ := by
    have he : hess (cost W) m h k - (⟪h, k⟫ - ⟪W, h⟫ * ⟪W, k⟫) =
        4 * (hess (cost W) m ((2 : ℝ)⁻¹ • h) ((2 : ℝ)⁻¹ • k) -
          (⟪(2 : ℝ)⁻¹ • h, (2 : ℝ)⁻¹ • k⟫ -
            ⟪W, (2 : ℝ)⁻¹ • h⟫ * ⟪W, (2 : ℝ)⁻¹ • k⟫)) := by
      simp only [map_smul, smul_apply, smul_eq_mul, real_inner_smul_left, real_inner_smul_right]
      ring
    rw [he, abs_mul, Nat.abs_ofNat]
    linarith
  have hWh (z : g.X) (c : Amb d) (hc : ‖c‖ ≤ 1) (hz : g.index z = g.index x) :
      |⟪W, D.T.lin u z c⟫| ≤ δ := by
    have hS : ⟪D.T.S z, D.T.lin u z c⟫ = fderiv ℝ root (u z) c := by
      rw [CentreFrame.lin, inner_add_right, real_inner_smul_right, D.T.orth,
        real_inner_self_eq_norm_sq, D.T.unit]
      ring
    have he : ⟪W, D.T.lin u z c⟫ =
        ⟪W - D.T.S z, D.T.lin u z c⟫ + fderiv ℝ root (u z) c := by
      rw [← hS, inner_sub_left]
      ring
    have t1 : |⟪W - D.T.S z, D.T.lin u z c⟫| ≤ C * τ * 2 := by
      refine (abs_real_inner_le_norm _ _).trans (mul_le_mul ?_
        (D.T.norm_lin_le (le_half_of_box H hu z) hc) (norm_nonneg _)
        (mul_pos H.C_pos H.τ_pos).le)
      rw [norm_sub_rev, hW, ← hz]
      exact H.near z
    have t2 : |fderiv ℝ root (u z) c| ≤ τ / 4 :=
      (abs_fderiv_root_le (le_half_of_box H hu z) hc).trans (by linarith [hu z])
    rw [he, hδ]
    refine (abs_add_le _ _).trans ?_
    linarith [H.τ_pos]
  have p1 := hWh x a ha rfl
  have p2 := hWh y b hb hxy.symm
  have hp : |⟪W, h⟫ * ⟪W, k⟫| ≤ δ := by
    rw [abs_mul]
    have h3 := mul_le_mul p1 p2 (abs_nonneg _) hδ0
    have h4 : δ * δ ≤ δ := mul_le_of_le_one_left hδ0 (by linarith [H.small])
    exact h3.trans h4
  have hτδ : τ ≤ δ := by
    rw [hδ]
    exact le_mul_of_one_le_left H.τ_pos.le (by linarith [H.C_pos])
  have he : hess (cost W) m h k - ⟪D.T.e x a, D.T.e y b⟫ =
      (hess (cost W) m h k - (⟪h, k⟫ - ⟪W, h⟫ * ⟪W, k⟫)) +
        (⟪h, k⟫ - ⟪D.T.e x a, D.T.e y b⟫) - ⟪W, h⟫ * ⟪W, k⟫ := by ring
  rw [he, mul_assoc, ← hδ]
  refine (abs_sub _ _).trans ?_
  have := abs_add_le (hess (cost W) m h k - (⟪h, k⟫ - ⟪W, h⟫ * ⟪W, k⟫))
    (⟪h, k⟫ - ⟪D.T.e x a, D.T.e y b⟫)
  linarith

private theorem abs_hess_main_le (H : D.Bounds τ C Km K0 R1 Ch Γ ξ) {u : g.X → Amb d}
    (hu : u ∈ box τ) (x y : g.X) {a b : Amb d} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    |hess D.main u (Pi.single x a) (Pi.single y b)| ≤
      τ * (|D.K x y| + (if g.index x = g.index y then 122 * (2 * C + 1) else 0) +
        (if x = y then 4 * Km + 24 * (2 * C + 1) else 0)) := by
  have hτ := H.τ_pos
  have hin : |⟪D.T.lin u x a, D.T.lin u y b⟫ - ⟪D.T.e x a, D.T.e y b⟫| ≤ τ := by
    have he : ⟪D.T.lin u x a, D.T.lin u y b⟫ - ⟪D.T.e x a, D.T.e y b⟫ =
        ⟪D.T.lin u x a - D.T.e x a, D.T.lin u y b⟫ +
          ⟪D.T.e x a, D.T.lin u y b - D.T.e y b⟫ := by
      rw [inner_sub_left, inner_sub_right]
      ring
    have d1 : ‖D.T.lin u x a - D.T.e x a‖ ≤ τ / 4 :=
      (D.T.lin_sub (le_half_of_box H hu x) ha).trans (by linarith [hu x])
    have d2 : ‖D.T.lin u y b - D.T.e y b‖ ≤ τ / 4 :=
      (D.T.lin_sub (le_half_of_box H hu y) hb).trans (by linarith [hu y])
    have t1 := (abs_real_inner_le_norm (D.T.lin u x a - D.T.e x a) (D.T.lin u y b)).trans
      (mul_le_mul d1 (D.T.norm_lin_le (le_half_of_box H hu y) hb) (norm_nonneg _)
        (by positivity))
    have t2 := (abs_real_inner_le_norm (D.T.e x a) (D.T.lin u y b - D.T.e y b)).trans
      (mul_le_mul ((D.T.norm_e x a).trans_le ha) d2 (norm_nonneg _) zero_le_one)
    rw [he]
    refine (abs_add_le _ _).trans ?_
    linarith
  rw [hess_main_eq H hu, mul_add, mul_add]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [abs_mul, mul_comm τ]
    exact mul_le_mul_of_nonneg_left hin (abs_nonneg _)
  · split_ifs with hxy
    · have h := abs_cost_term H hu x y hxy ha hb hin
      have q1 := Q_le_one H (g.index x) x
      have q2 := Q_le_one H (g.index x) y
      have q3 : g.Q D.φ (g.index x) x * g.Q D.φ (g.index x) y ≤ 1 :=
        (mul_le_mul q1 q2 (H.Q_nonneg _ _) zero_le_one).trans_eq (one_mul 1)
      have q0 := mul_nonneg (H.Q_nonneg (g.index x) x) (H.Q_nonneg (g.index x) y)
      rw [abs_mul, abs_of_nonneg q0, mul_comm τ]
      exact (mul_le_of_le_one_left (abs_nonneg _) q3).trans h
    · rw [abs_zero, mul_zero]
  · split_ifs with hxy
    · have hc : ‖D.T.curv u x a b‖ ≤ 4 :=
        D.T.norm_curv_le (le_half_of_box H hu x) ha hb
      have hKp : ‖∑ z, D.K x z • D.T.spin u z‖ ≤ Km * τ := by
        have he : ∑ z, D.K x z • D.T.spin u z =
            ∑ z, D.K x z • (D.T.spin u z - D.T.spin u x) := by
          simp only [smul_sub, sum_sub_distrib, ← sum_smul, H.K_row, zero_smul, sub_zero]
        rw [he]
        refine (norm_sum_le _ _).trans ?_
        refine (sum_le_sum (g := fun z => |D.K x z| * siteDist x z * τ) fun z _ => ?_).trans ?_
        · rw [norm_smul, Real.norm_eq_abs, mul_assoc]
          exact mul_le_mul_of_nonneg_left (spin_dist H hu x z) (abs_nonneg _)
        · rw [← sum_mul]
          exact mul_le_mul_of_nonneg_right (H.K_moment x) hτ.le
      have t1 : |⟪∑ z, D.K x z • D.T.spin u z, D.T.curv u x a b⟫| ≤ Km * τ * 4 :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul hKp hc (norm_nonneg _) ((norm_nonneg _).trans hKp))
      have t2 : |fderiv ℝ (cost (D.V (g.index x)))
          (meanL g D.φ (g.index x) (D.T.spin u)) (D.T.curv u x a b)| ≤
          24 * ((2 * C + 1) * τ) := by
        have h4 : ‖(4 : ℝ)⁻¹ • D.T.curv u x a b‖ ≤ 1 := by
          rw [norm_smul, norm_inv, Real.norm_ofNat]
          linarith
        have h := abs_fderiv_cost_le (H.V_unit _) H.small (mean_spin_near H hu (g.index x)) h4
        rw [map_smul, smul_eq_mul, abs_mul, abs_inv, Nat.abs_ofNat] at h
        linarith
      have q1 := Q_le_one H (g.index x) x
      have t3 : |g.Q D.φ (g.index x) x * fderiv ℝ (cost (D.V (g.index x)))
          (meanL g D.φ (g.index x) (D.T.spin u)) (D.T.curv u x a b)| ≤
          24 * ((2 * C + 1) * τ) := by
        rw [abs_mul, abs_of_nonneg (H.Q_nonneg _ _)]
        exact (mul_le_of_le_one_left (abs_nonneg _) q1).trans t2
      refine (abs_add_le _ _).trans ((add_le_add t1 t3).trans_eq ?_)
      ring
    · rw [abs_zero, mul_zero]

private theorem abs_fderiv_main_zero_le (H : D.Bounds τ C Km K0 R1 Ch Γ ξ) (x : g.X)
    {a : Amb d} (ha : ‖a‖ ≤ 1) :
    |fderiv ℝ D.main 0 (Pi.single x a)| ≤ (K0 * C + C + 8 * (2 * C + 1) ^ 2) * τ ^ 2 := by
  have hu := zero_mem_box H
  have hl := lt_one_of_box H hu
  have hτ := H.τ_pos
  have hC := H.C_pos
  have hs : ContDiffAt ℝ 2 D.T.spin 0 := D.T.contDiffAt_spin hl
  have h1 : ContDiffAt ℝ 2 (quadForm D.K) (D.T.spin 0) := (contDiff_quadForm D.K).contDiffAt
  have h2 : ContDiffAt ℝ 2 (blockCost g D.φ D.V) (D.T.spin 0) :=
    contDiffAt_blockCost g D.φ D.V (mean_ne_zero H hu)
  have h3 : ContDiffAt ℝ 2 (quadForm (n := n) (g.A D.φ D.K)) (D.frameL 0) :=
    (contDiff_quadForm _).contDiffAt
  have h1' : ContDiffAt ℝ 2 (fun v => quadForm D.K (D.T.spin v)) 0 := h1.comp 0 hs
  have h2' : ContDiffAt ℝ 2 (fun v => blockCost g D.φ D.V (D.T.spin v)) 0 := h2.comp 0 hs
  have h3' : ContDiffAt ℝ 2 (fun v => quadForm (g.A D.φ D.K) (D.frameL v)) 0 :=
    h3.comp 0 D.frameL.contDiff.contDiffAt
  have hA : fderiv ℝ (fun v => quadForm (g.A D.φ D.K) (D.frameL v)) 0 (Pi.single x a) = 0 := by
    have h := fderiv_comp_at (f := quadForm (n := n) (g.A D.φ D.K)) (Q := D.frameL) (u := 0) h3
      D.frameL.contDiff.contDiffAt (Pi.single x a)
    refine h.trans ?_
    rw [D.frameL.fderiv, frameL_single, fderiv_quadForm _ (A_symm H), map_zero]
    simp
  have he : fderiv ℝ D.main 0 (Pi.single x a) =
      ⟪∑ z, D.K x z • D.T.S z, D.T.e x a⟫ + g.Q D.φ (g.index x) x *
        fderiv ℝ (cost (D.V (g.index x))) (meanL g D.φ (g.index x) D.T.S) (D.T.e x a) := by
    unfold main
    rw [fderiv_fun_sub ((h1'.add h2').differentiableAt (by norm_num))
        (h3'.differentiableAt (by norm_num)),
      fderiv_fun_add (h1'.differentiableAt (by norm_num)) (h2'.differentiableAt (by norm_num))]
    simp only [sub_apply, add_apply]
    rw [hA, D.T.fderiv_comp_spin hl h1, D.T.fderiv_comp_spin hl h2, sub_zero, D.T.lin_zero,
      fderiv_quadForm _ H.K_symm, fderiv_blockCost g D.φ D.V (mean_ne_zero H hu),
      D.T.spin_zero]
  set W := D.V (g.index x) with hW
  set mS := meanL g D.φ (g.index x) D.T.S with hmS
  set q := g.Q D.φ (g.index x) x with hq
  set v := D.T.e x a with hv
  have hv1 : ‖v‖ ≤ 1 := (D.T.norm_e x a).trans_le ha
  have hq0 : 0 ≤ q := H.Q_nonneg _ _
  have hq1 : q ≤ 1 := Q_le_one H _ _
  have hsum : ∑ z, D.K x z • D.T.S z =
      (∑ z, D.K x z • (D.T.S z - D.p z)) - q • (meanL g D.φ (g.index x) D.p - W) := by
    have h := H.equation x
    rw [sum_eq_single (g.index x)
      (fun Y _ hY => by rw [Q_eq_zero g D.φ (Ne.symm hY), zero_smul]) (by simp),
      ← meanL_apply] at h
    have hsplit : ∑ z, D.K x z • (D.T.S z - D.p z) =
        (∑ z, D.K x z • D.T.S z) - ∑ z, D.K x z • D.p z := by
      simp only [smul_sub, sum_sub_distrib]
    rw [hsplit, eq_neg_of_add_eq_zero_left h]
    abel
  have hdec : fderiv ℝ D.main 0 (Pi.single x a) =
      ⟪∑ z, D.K x z • (D.T.S z - D.p z), v⟫ -
        q * ⟪meanL g D.φ (g.index x) (D.p - D.T.S), v⟫ +
        q * (fderiv ℝ (cost W) mS v - ⟪mS - W, v⟫) := by
    rw [he, hsum, map_sub, ← hmS]
    simp only [inner_sub_left, real_inner_smul_left]
    ring
  have t1 : |⟪∑ z, D.K x z • (D.T.S z - D.p z), v⟫| ≤ K0 * C * τ ^ 2 := by
    have hn : ‖∑ z, D.K x z • (D.T.S z - D.p z)‖ ≤ K0 * (C * τ ^ 2) := by
      refine (norm_sum_le _ _).trans ?_
      refine (sum_le_sum (g := fun z => |D.K x z| * (C * τ ^ 2)) fun z _ => ?_).trans ?_
      · rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (H.pred z) (abs_nonneg _)
      · rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (H.K_mass x) (by positivity)
    refine (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul hn hv1 (norm_nonneg _) ((norm_nonneg _).trans hn)).trans_eq (by ring))
  have t2 : |q * ⟪meanL g D.φ (g.index x) (D.p - D.T.S), v⟫| ≤ C * τ ^ 2 := by
    have hn : ‖meanL g D.φ (g.index x) (D.p - D.T.S)‖ ≤ C * τ ^ 2 := by
      rw [meanL_apply]
      refine (norm_sum_le _ _).trans ?_
      refine (sum_le_sum (g := fun z => g.Q D.φ (g.index x) z * (C * τ ^ 2))
        fun z _ => ?_).trans_eq (by rw [← sum_mul, H.Q_sum, one_mul])
      rw [norm_smul, Real.norm_of_nonneg (H.Q_nonneg _ _), Pi.sub_apply, norm_sub_rev]
      exact mul_le_mul_of_nonneg_left (H.pred z) (H.Q_nonneg _ _)
    rw [abs_mul, abs_of_nonneg hq0]
    refine (mul_le_of_le_one_left (abs_nonneg _) hq1).trans ?_
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul hn hv1 (norm_nonneg _) (by positivity)).trans_eq (mul_one _))
  have t3 : |q * (fderiv ℝ (cost W) mS v - ⟪mS - W, v⟫)| ≤ 8 * (2 * C + 1) ^ 2 * τ ^ 2 := by
    have hmn : ‖mS - W‖ ≤ (2 * C + 1) * τ := by
      have h := mean_spin_near H hu (g.index x)
      rwa [D.T.spin_zero] at h
    have h := abs_fderiv_cost_sub_le (H.V_unit (g.index x)) H.small hmn
      (mean_center_length H (g.index x)) hv1
    rw [abs_mul, abs_of_nonneg hq0]
    refine (mul_le_of_le_one_left (abs_nonneg _) hq1).trans (h.trans_eq ?_)
    ring
  rw [hdec]
  refine (abs_add_le _ _).trans ?_
  have s1 := abs_sub ⟪∑ z, D.K x z • (D.T.S z - D.p z), v⟫
    (q * ⟪meanL g D.φ (g.index x) (D.p - D.T.S), v⟫)
  linarith

theorem contDiffAt_area (H : D.Bounds τ C Km K0 R1 Ch Γ ξ) {u : g.X → Amb d} (hu : u ∈ box τ)
    {m : ℕ∞} : ContDiffAt ℝ m D.area u :=
  ContDiffAt.sum fun x _ => (contDiffAt_areaLog (lt_one_of_box H hu x)).comp u
    (ContinuousLinearMap.proj (R := ℝ) x : (g.X → Amb d) →L[ℝ] Amb d).contDiff.contDiffAt

private theorem hess_area (H : D.Bounds τ C Km K0 R1 Ch Γ ξ) {u : g.X → Amb d}
    (hu : u ∈ box τ) (x y : g.X) (a b : Amb d) :
    hess D.area u (Pi.single x a) (Pi.single y b) =
      if x = y then hess areaLog (u x) a b else 0 := by
  have hc (z : g.X) : ContDiffAt ℝ 2 (areaLog (H := Amb d))
      ((ContinuousLinearMap.proj (R := ℝ) z : (g.X → Amb d) →L[ℝ] Amb d) u) :=
    contDiffAt_areaLog (lt_one_of_box H hu z)
  unfold area
  rw [hess_sum univ (fun z (v : g.X → Amb d) => areaLog (v z)) fun z _ =>
    (hc z).comp u (ContinuousLinearMap.proj (R := ℝ) z :
      (g.X → Amb d) →L[ℝ] Amb d).contDiff.contDiffAt]
  have h (z : g.X) : hess (fun v : g.X → Amb d => areaLog (v z)) u (Pi.single x a)
      (Pi.single y b) = hess areaLog (u z) ((Pi.single x a : g.X → Amb d) z)
        ((Pi.single y b : g.X → Amb d) z) :=
    hess_comp_clm (f := areaLog)
      (ContinuousLinearMap.proj (R := ℝ) z : (g.X → Amb d) →L[ℝ] Amb d) (hc z) _ _
  simp only [h]
  rw [sum_eq_single x (fun z _ hz => by simp [Pi.single_eq_of_ne hz]) (by simp),
    Pi.single_eq_same]
  split_ifs with hxy
  · subst y
    simp
  · simp [Pi.single_eq_of_ne hxy]

private theorem fderiv_area_zero (H : D.Bounds τ C Km K0 R1 Ch Γ ξ) (v : g.X → Amb d) :
    fderiv ℝ D.area 0 v = 0 := by
  have hc (z : g.X) : DifferentiableAt ℝ (fun w : g.X → Amb d => areaLog (w z)) 0 :=
    ((contDiffAt_areaLog (lt_one_of_box H (zero_mem_box H) z) (n := 1)).comp
      (0 : g.X → Amb d) (ContinuousLinearMap.proj (R := ℝ) z :
        (g.X → Amb d) →L[ℝ] Amb d).contDiff.contDiffAt).differentiableAt (by norm_num)
  unfold area
  rw [fderiv_fun_sum fun z _ => hc z, _root_.sum_apply]
  refine sum_eq_zero fun z _ => ?_
  have h := fderiv_comp_at (f := areaLog)
    (Q := (ContinuousLinearMap.proj (R := ℝ) z : (g.X → Amb d) →L[ℝ] Amb d)) (u := 0)
    (contDiffAt_areaLog (by simp))
    (ContinuousLinearMap.proj (R := ℝ) z :
      (g.X → Amb d) →L[ℝ] Amb d).contDiff.contDiffAt v
  refine h.trans ?_
  rw [fderiv_areaLog (by simp)]
  simp

theorem contDiffAt_F (H : D.Bounds τ C Km K0 R1 Ch Γ ξ) {u : g.X → Amb d} (hu : u ∈ box τ) :
    ContDiffAt ℝ (⊤ : ℕ∞) D.F u := by
  have hs : ContDiffAt ℝ (⊤ : ℕ∞) D.T.spin u := D.T.contDiffAt_spin (lt_one_of_box H hu)
  obtain ⟨q, hq, he⟩ := exists_config H hu
  have h1 : ContDiffAt ℝ (⊤ : ℕ∞) D.rem (D.T.spin u) := he ▸ H.rem_smooth q hq
  have h2 : ContDiffAt ℝ (⊤ : ℕ∞) D.lz (D.T.spin u) := he ▸ H.lz_smooth q hq
  exact (((contDiffAt_main H hu).add (h1.comp u hs)).sub ((h2.comp u hs).div_const _)).add
    ((contDiffAt_area H hu).div_const _)

private theorem abs_chain_le (H : D.Bounds τ C Km K0 R1 Ch Γ ξ) {u : g.X → Amb d}
    (hu : u ∈ box τ) {f : (g.X → Amb n) → ℝ} (hf : ContDiffAt ℝ 2 f (D.T.spin u))
    {c1 : ℝ} {c2 : g.X → g.X → ℝ}
    (h1 : ∀ x v, ‖v‖ ≤ 1 → |fderiv ℝ f (D.T.spin u) (Pi.single x v)| ≤ c1)
    (h2 : ∀ x y v w, ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
      |hess f (D.T.spin u) (Pi.single x v) (Pi.single y w)| ≤ c2 x y)
    (x y : g.X) {a b : Amb d} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    |hess (fun v => f (D.T.spin v)) u (Pi.single x a) (Pi.single y b)| ≤
      4 * c2 x y + (if x = y then 4 * c1 else 0) := by
  have hc1 : 0 ≤ c1 := (abs_nonneg _).trans (h1 x 0 (by simp))
  have hc2 : 0 ≤ c2 x y := (abs_nonneg _).trans (h2 x y 0 0 (by simp) (by simp))
  rw [D.T.hess_comp_spin (lt_one_of_box H hu) hf]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · have h := bilin_bound ((hess f (D.T.spin u)).bilinearComp
      (ContinuousLinearMap.single ℝ (fun _ : g.X => Amb n) x)
      (ContinuousLinearMap.single ℝ (fun _ : g.X => Amb n) y))
      (fun v w hv hw => h2 x y v w hv hw) (D.T.lin u x a) (D.T.lin u y b)
    change |hess f (D.T.spin u) (Pi.single x (D.T.lin u x a)) (Pi.single y (D.T.lin u y b))| ≤
      c2 x y * ‖D.T.lin u x a‖ * ‖D.T.lin u y b‖ at h
    refine h.trans ?_
    have n1 := D.T.norm_lin_le (le_half_of_box H hu x) ha
    have n2 := D.T.norm_lin_le (le_half_of_box H hu y) hb
    exact (mul_le_mul (mul_le_mul_of_nonneg_left n1 hc2) n2 (norm_nonneg _)
      (by positivity)).trans_eq (by ring)
  · split_ifs
    · have h := lin_bound ((fderiv ℝ f (D.T.spin u)).comp
        (ContinuousLinearMap.single ℝ (fun _ : g.X => Amb n) x))
        (fun v hv => h1 x v hv) (D.T.curv u x a b)
      change |fderiv ℝ f (D.T.spin u) (Pi.single x (D.T.curv u x a b))| ≤
        c1 * ‖D.T.curv u x a b‖ at h
      refine h.trans ?_
      have := D.T.norm_curv_le (le_half_of_box H hu x) ha hb
      exact (mul_le_mul_of_nonneg_left this hc1).trans_eq (mul_comm _ _)
    · rw [abs_zero]

/-- The second derivative in site directions is of order `τ`. -/
theorem abs_hess_F_le (H : D.Bounds τ C Km K0 R1 Ch Γ ξ) {u : g.X → Amb d} (hu : u ∈ box τ)
    (x y : g.X) {a b : Amb d} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    |hess D.F u (Pi.single x a) (Pi.single y b)| ≤ τ * D.kernel C Km R1 Ch Γ ξ x y := by
  have hτ := H.τ_pos
  have hτ1 := H.τ_le
  have hs : ContDiffAt ℝ 2 D.T.spin u := D.T.contDiffAt_spin (lt_one_of_box H hu)
  obtain ⟨q, hq, he⟩ := exists_config H hu
  have hrem : ContDiffAt ℝ 2 D.rem (D.T.spin u) :=
    (he ▸ H.rem_smooth q hq).of_le (WithTop.coe_le_coe.mpr le_top)
  have hlz : ContDiffAt ℝ 2 D.lz (D.T.spin u) :=
    (he ▸ H.lz_smooth q hq).of_le (WithTop.coe_le_coe.mpr le_top)
  have hR1 : 0 ≤ R1 := by
    have h := (abs_nonneg _).trans (H.rem_one q hq x 0 (by simp))
    exact nonneg_of_mul_nonneg_left h (pow_pos hτ 2)
  have hCh : 0 ≤ Ch := (abs_nonneg _).trans (H.lz_one q hq x 0 (by simp))
  have hR := abs_chain_le H hu hrem (c1 := R1 * τ ^ 2) (c2 := fun x y => τ * Γ x y)
    (fun x v hv => he ▸ H.rem_one q hq x v hv)
    (fun x y v w hv hw => he ▸ H.rem_two q hq x y v w hv hw) x y ha hb
  have hL := abs_chain_le H hu hlz (c1 := Ch) (c2 := fun x y => Ch * ξ x y)
    (fun x v hv => he ▸ H.lz_one q hq x v hv)
    (fun x y v w hv hw => he ▸ H.lz_two q hq x y v w hv hw) x y ha hb
  have hM := abs_hess_main_le H hu x y ha hb
  have h1 : ContDiffAt ℝ 2 D.main u := contDiffAt_main H hu
  have h2 : ContDiffAt ℝ 2 (fun v => D.rem (D.T.spin v)) u := hrem.comp u hs
  have h3 : ContDiffAt ℝ 2 (fun v => D.lz (D.T.spin v)) u := hlz.comp u hs
  have h4 : ContDiffAt ℝ 2 D.area u := contDiffAt_area H hu
  have hexp : hess D.F u (Pi.single x a) (Pi.single y b) =
      hess D.main u (Pi.single x a) (Pi.single y b) +
      hess (fun v => D.rem (D.T.spin v)) u (Pi.single x a) (Pi.single y b) -
      D.b⁻¹ * hess (fun v => D.lz (D.T.spin v)) u (Pi.single x a) (Pi.single y b) +
      (2 * D.b)⁻¹ * hess D.area u (Pi.single x a) (Pi.single y b) := by
    have hF : D.F = fun v => D.main v + D.rem (D.T.spin v) -
        (D.b⁻¹ • ContinuousLinearMap.id ℝ ℝ) (D.lz (D.T.spin v)) +
        ((2 * D.b)⁻¹ • ContinuousLinearMap.id ℝ ℝ) (D.area v) := by
      funext v
      simp only [F, smul_apply, ContinuousLinearMap.coe_id', id_eq,
        smul_eq_mul, div_eq_inv_mul]
    have h5 : ContDiffAt ℝ 2
        (fun v => (D.b⁻¹ • ContinuousLinearMap.id ℝ ℝ) (D.lz (D.T.spin v))) u :=
      (D.b⁻¹ • ContinuousLinearMap.id ℝ ℝ).contDiff.contDiffAt.comp u h3
    have h6 : ContDiffAt ℝ 2
        (fun v => ((2 * D.b)⁻¹ • ContinuousLinearMap.id ℝ ℝ) (D.area v)) u :=
      ((2 * D.b)⁻¹ • ContinuousLinearMap.id ℝ ℝ).contDiff.contDiffAt.comp u h4
    have h7 := h1.add h2
    rw [hF, hess_add (f := fun v => D.main v + D.rem (D.T.spin v) -
        (D.b⁻¹ • ContinuousLinearMap.id ℝ ℝ) (D.lz (D.T.spin v))) (h7.sub h5) h6,
      hess_sub (f := fun v => D.main v + D.rem (D.T.spin v)) h7 h5, hess_add h1 h2,
      hess_clm_comp _ h3, hess_clm_comp _ h4]
    simp only [smul_apply, ContinuousLinearMap.coe_id', id_eq,
      smul_eq_mul]
  have hb1 : D.b⁻¹ ≤ τ ^ 2 := by
    rw [← one_div]
    exact H.b_le
  have hb0 : 0 ≤ D.b⁻¹ := inv_nonneg.mpr H.b_pos.le
  have hτsq : τ ^ 2 ≤ τ := by
    rw [sq]
    exact mul_le_of_le_one_left hτ.le hτ1
  have t3 : |D.b⁻¹ * hess (fun v => D.lz (D.T.spin v)) u (Pi.single x a) (Pi.single y b)| ≤
      τ * (4 * (Ch * ξ x y) + (if x = y then 4 * Ch else 0)) := by
    rw [abs_mul, abs_of_nonneg hb0]
    exact mul_le_mul (hb1.trans hτsq) hL (abs_nonneg _) hτ.le
  have t4 : |(2 * D.b)⁻¹ * hess D.area u (Pi.single x a) (Pi.single y b)| ≤
      τ * (if x = y then 3 else 0) := by
    have hA : |hess D.area u (Pi.single x a) (Pi.single y b)| ≤ if x = y then 6 else 0 := by
      rw [hess_area H hu]
      split_ifs
      · exact abs_hess_areaLog_le (le_half_of_box H hu x) ha hb
      · rw [abs_zero]
    have h8 : (2 * D.b)⁻¹ = 2⁻¹ * D.b⁻¹ := by rw [mul_inv]
    rw [abs_mul, h8, abs_of_nonneg (mul_nonneg (by norm_num) hb0)]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (hb1.trans hτsq) (by norm_num)) hA
      (abs_nonneg _) (by positivity)).trans_eq ?_
    split_ifs <;> ring
  have t2 : |hess (fun v => D.rem (D.T.spin v)) u (Pi.single x a) (Pi.single y b)| ≤
      τ * (4 * Γ x y + (if x = y then 4 * R1 else 0)) := by
    refine hR.trans ?_
    split_ifs
    · have := mul_le_mul_of_nonneg_left hτsq hR1
      linarith
    · linarith
  rw [hexp]
  refine (abs_add_le _ _).trans ?_
  have s1 := abs_sub (hess D.main u (Pi.single x a) (Pi.single y b) +
    hess (fun v => D.rem (D.T.spin v)) u (Pi.single x a) (Pi.single y b))
    (D.b⁻¹ * hess (fun v => D.lz (D.T.spin v)) u (Pi.single x a) (Pi.single y b))
  have s2 := abs_add_le (hess D.main u (Pi.single x a) (Pi.single y b))
    (hess (fun v => D.rem (D.T.spin v)) u (Pi.single x a) (Pi.single y b))
  refine (add_le_add_left (s1.trans (add_le_add_left s2 _)) _).trans ?_
  refine (add_le_add (add_le_add (add_le_add hM t2) t3) t4).trans_eq ?_
  unfold kernel
  split_ifs <;> ring

private theorem abs_fderiv_F_zero_le (H : D.Bounds τ C Km K0 R1 Ch Γ ξ) (x : g.X) {a : Amb d}
    (ha : ‖a‖ ≤ 1) : |fderiv ℝ D.F 0 (Pi.single x a)| ≤ gradConst C K0 R1 Ch * τ ^ 2 := by
  have hu := zero_mem_box H
  have hl := lt_one_of_box H hu
  have hτ := H.τ_pos
  have hs : ContDiffAt ℝ 2 D.T.spin 0 := D.T.contDiffAt_spin hl
  obtain ⟨q, hq, he⟩ := exists_config H hu
  have he' : (fun x => (q x : Amb n)) = D.T.S := he.trans D.T.spin_zero
  have hrem : ContDiffAt ℝ 2 D.rem (D.T.spin 0) :=
    (he ▸ H.rem_smooth q hq).of_le (WithTop.coe_le_coe.mpr le_top)
  have hlz : ContDiffAt ℝ 2 D.lz (D.T.spin 0) :=
    (he ▸ H.lz_smooth q hq).of_le (WithTop.coe_le_coe.mpr le_top)
  have h1 : DifferentiableAt ℝ D.main 0 :=
    (contDiffAt_main H hu (m := 1)).differentiableAt (by norm_num)
  have h2 : DifferentiableAt ℝ (fun v => D.rem (D.T.spin v)) 0 :=
    (hrem.comp 0 hs).differentiableAt (by norm_num)
  have h3 : DifferentiableAt ℝ (fun v => D.lz (D.T.spin v)) 0 :=
    (hlz.comp 0 hs).differentiableAt (by norm_num)
  have h4 : DifferentiableAt ℝ D.area 0 :=
    (contDiffAt_area H hu (m := 1)).differentiableAt (by norm_num)
  have hexp : fderiv ℝ D.F 0 (Pi.single x a) =
      fderiv ℝ D.main 0 (Pi.single x a) +
      fderiv ℝ (fun v => D.rem (D.T.spin v)) 0 (Pi.single x a) -
      D.b⁻¹ * fderiv ℝ (fun v => D.lz (D.T.spin v)) 0 (Pi.single x a) := by
    have hF : D.F = fun v => D.main v + D.rem (D.T.spin v) -
        D.b⁻¹ * D.lz (D.T.spin v) + (2 * D.b)⁻¹ * D.area v := by
      funext v
      simp only [F, div_eq_inv_mul]
    have h5 : DifferentiableAt ℝ (fun v => D.b⁻¹ * D.lz (D.T.spin v)) 0 := h3.const_mul _
    have h6 : DifferentiableAt ℝ (fun v => (2 * D.b)⁻¹ * D.area v) 0 := h4.const_mul _
    have h7 : DifferentiableAt ℝ (fun v => D.main v + D.rem (D.T.spin v)) 0 := h1.add h2
    have h8 : DifferentiableAt ℝ (fun v => D.main v + D.rem (D.T.spin v) -
        D.b⁻¹ * D.lz (D.T.spin v)) 0 := h7.sub h5
    rw [hF, fderiv_fun_add h8 h6, fderiv_fun_sub h7 h5, fderiv_fun_add h1 h2,
      fderiv_const_mul h3, fderiv_const_mul h4]
    simp only [add_apply, sub_apply, smul_apply,
      smul_eq_mul, fderiv_area_zero H, mul_zero, add_zero]
  have hv : ‖D.T.e x a‖ ≤ 1 := (D.T.norm_e x a).trans_le ha
  have hR : fderiv ℝ (fun v => D.rem (D.T.spin v)) 0 (Pi.single x a) =
      fderiv ℝ D.rem (fun x => (q x : Amb n)) (Pi.single x (D.T.e x a)) := by
    rw [D.T.fderiv_comp_spin hl hrem, D.T.lin_zero, he]
  have hL : fderiv ℝ (fun v => D.lz (D.T.spin v)) 0 (Pi.single x a) =
      fderiv ℝ D.lz (fun x => (q x : Amb n)) (Pi.single x (D.T.e x a)) := by
    rw [D.T.fderiv_comp_spin hl hlz, D.T.lin_zero, he]
  have t1 := abs_fderiv_main_zero_le H x ha
  have t2 := H.rem_one q hq x _ hv
  have t3 : |D.b⁻¹ * fderiv ℝ D.lz (fun x => (q x : Amb n)) (Pi.single x (D.T.e x a))| ≤
      τ ^ 2 * Ch := by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr H.b_pos.le)]
    refine mul_le_mul ?_ (H.lz_one q hq x _ hv) (abs_nonneg _) (sq_nonneg _)
    rw [← one_div]
    exact H.b_le
  rw [hexp, hR, hL]
  refine (abs_sub _ _).trans ?_
  refine (add_le_add_left (abs_add_le _ _) _).trans ?_
  refine (add_le_add (add_le_add t1 t2) t3).trans_eq ?_
  unfold gradConst
  ring

/-- The first derivative on the box, by integration from the origin. -/
theorem abs_fderiv_F_le (H : D.Bounds τ C Km K0 R1 Ch Γ ξ) {M : ℝ}
    (hM : ∀ x, ∑ y, D.kernel C Km R1 Ch Γ ξ y x ≤ M) {u : g.X → Amb d} (hu : u ∈ box τ)
    (x : g.X) {a : Amb d} (ha : ‖a‖ ≤ 1) :
    |fderiv ℝ D.F u (Pi.single x a)| ≤ (gradConst C K0 R1 Ch + M) * τ ^ 2 := by
  have hτ := H.τ_pos
  have h0 := zero_mem_box H
  set f : (g.X → Amb d) → ℝ := fun v => fderiv ℝ D.F v (Pi.single x a) with hf
  have hd (v : g.X → Amb d) (hv : v ∈ box τ) : DifferentiableAt ℝ f v :=
    (differentiableAt_fderiv ((contDiffAt_F H hv).of_le
      (WithTop.coe_le_coe.mpr le_top))).clm_apply (differentiableAt_const _)
  have hline (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : t • u ∈ box τ := by
    have h := (convex_box (g := g) (d := d) τ).add_smul_sub_mem h0 hu ht
    simpa using h
  have hder (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivAt (fun s : ℝ => f (s • u)) (fderiv ℝ f (t • u) u) t := by
    have h1 : HasDerivAt (fun s : ℝ => s • u) u t := by
      simpa using (hasDerivAt_id t).smul_const u
    exact HasFDerivAt.comp_hasDerivAt t (l := f) (f := fun s : ℝ => s • u)
      (hd _ (hline t ht)).hasFDerivAt h1
  have hbound (t : ℝ) (ht : t ∈ Set.Ico (0 : ℝ) 1) :
      ‖fderiv ℝ f (t • u) u‖ ≤ τ * τ * M := by
    have hm := hline t (Set.Ico_subset_Icc_self ht)
    have he : fderiv ℝ f (t • u) u = hess D.F (t • u) u (Pi.single x a) :=
      (hess_eq_fderiv ((contDiffAt_F H hm).of_le (WithTop.coe_le_coe.mpr le_top)) _ _).symm
    have hsum : u = ∑ y, Pi.single y (u y) := (univ_sum_single u).symm
    have hexp : hess D.F (t • u) u (Pi.single x a) =
        ∑ y, hess D.F (t • u) (Pi.single y (u y)) (Pi.single x a) := by
      conv_lhs => arg 1; arg 2; rw [hsum]
      rw [map_sum, _root_.sum_apply]
    have hy (y : g.X) : |hess D.F (t • u) (Pi.single y (u y)) (Pi.single x a)| ≤
        τ * D.kernel C Km R1 Ch Γ ξ y x * τ := by
      have h := bilin_bound ((hess D.F (t • u)).bilinearComp
        (ContinuousLinearMap.single ℝ (fun _ : g.X => Amb d) y)
        (ContinuousLinearMap.single ℝ (fun _ : g.X => Amb d) x))
        (fun v w hv hw => abs_hess_F_le H hm y x hv hw) (u y) a
      change |hess D.F (t • u) (Pi.single y (u y)) (Pi.single x a)| ≤
        τ * D.kernel C Km R1 Ch Γ ξ y x * ‖u y‖ * ‖a‖ at h
      have hk : 0 ≤ τ * D.kernel C Km R1 Ch Γ ξ y x :=
        (abs_nonneg _).trans (abs_hess_F_le H hm y x (a := 0) (b := 0) (by simp) (by simp))
      refine h.trans ?_
      have hu' : ‖u y‖ ≤ τ := by linarith [hu y]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hu' hk) ha (norm_nonneg _)
        (mul_nonneg hk hτ.le)).trans_eq (mul_one _)
    rw [Real.norm_eq_abs, he, hexp]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun y _ => hy y).trans ?_)
    have h := mul_le_mul_of_nonneg_left (hM x) (mul_nonneg hτ.le hτ.le)
    rw [mul_sum] at h
    refine le_trans (le_of_eq (sum_congr rfl fun y _ => ?_)) h
    ring
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := fun s : ℝ => f (s • u)) (f' := fun t => fderiv ℝ f (t • u) u)
    (fun t ht => (hder t ht).hasDerivWithinAt) hbound
  simp only [one_smul, zero_smul, Real.norm_eq_abs] at h
  have h1 := abs_fderiv_F_zero_le H x ha
  have h2 := abs_sub_abs_le_abs_sub (f u) (f 0)
  change |f u| ≤ _
  change |f 0| ≤ _ at h1
  calc |f u| ≤ gradConst C K0 R1 Ch * τ ^ 2 + τ * τ * M := by linarith
    _ = (gradConst C K0 R1 Ch + M) * τ ^ 2 := by ring

end Data

end SigmaModel.CentreDiskExtension
