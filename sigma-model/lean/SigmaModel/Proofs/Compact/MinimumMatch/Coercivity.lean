module

public import SigmaModel.Statements.Compact.MinimumForce
public import SigmaModel.Proofs.Compact.MinimumMatch.GridGeometry
public import SigmaModel.Proofs.Compact.MinimumMatch.Prediction
public import SigmaModel.Proofs.Compact.MinimumMatch.WeightedHessian
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Uniform weighted coercivity on the moving tangent ball, P2:L1049–1066.
-/

public section

namespace SigmaModel.CompactMinimumComparison

open Compact Finset

theorem Q_nonneg {φ : ℝ → ℝ} (hφ : IsBump φ) (g : Grid) (Y : g.Y) (x : g.X) :
    0 ≤ g.Q φ Y x := by
  have hr (z : g.X) : 0 ≤ g.raw φ Y z := by
    unfold Grid.raw
    split
    · exact mul_nonneg (hφ.nonneg _) (hφ.nonneg _)
    · exact le_rfl
  exact div_nonneg (hr x) (sum_nonneg fun z _ => hr z)

theorem Q_le_one {φ : ℝ → ℝ} (hφ : IsBump φ) (g : Grid) (Y : g.Y) (x : g.X) :
    g.Q φ Y x ≤ 1 := by
  have hr (z : g.X) : 0 ≤ g.raw φ Y z := by
    unfold Grid.raw
    split
    · exact mul_nonneg (hφ.nonneg _) (hφ.nonneg _)
    · exact le_rfl
  unfold Grid.Q
  by_cases h : (∑ z, g.raw φ Y z) = 0
  · simp [h]
  · have hp : 0 < ∑ z, g.raw φ Y z :=
      lt_of_le_of_ne (sum_nonneg fun z _ => hr z) (Ne.symm h)
    exact (div_le_one hp).2 (single_le_sum (f := fun z => g.raw φ Y z)
      (fun z _ => hr z) (mem_univ x))

theorem Q_support (g : Grid) (φ : ℝ → ℝ) (Y : g.Y) (x : g.X)
    (h : g.index x ≠ Y) : g.Q φ Y x = 0 := by
  simp [Grid.Q, Grid.raw, h]

theorem A_entry {φ : ℝ → ℝ} (hφ : IsBump φ) {g : Grid} (hg : g.Legal)
    (K : Matrix g.X g.X ℝ) {B c : ℝ} (hB : 0 ≤ B) (hc : 0 ≤ c)
    (hK : ∀ x y, |K x y| ≤ B * Real.exp (-c * siteDist x y)) (x y : g.X) :
    |g.A φ K x y| ≤ (B + 1) * Real.exp (-c * siteDist (g.index x) (g.index y)) := by
  have hgram : ((g.Q φ).transpose * g.Q φ) x y =
      g.Q φ (g.index x) x * g.Q φ (g.index x) y := by
    rw [Matrix.mul_apply]
    exact sum_eq_single (g.index x) (fun Y _ hy => by simp [Q_support g φ Y x (Ne.symm hy)])
      (by simp)
  have hk : |K x y| ≤ B * Real.exp (-c * siteDist (g.index x) (g.index y)) :=
    (hK x y).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      have h : (siteDist (g.index x) (g.index y) : ℝ) ≤ siteDist x y :=
        by exact_mod_cast index_dist_le g hg x y
      nlinarith)) hB)
  have hQ : |g.Q φ (g.index x) x * g.Q φ (g.index x) y| ≤
      Real.exp (-c * siteDist (g.index x) (g.index y)) := by
    by_cases h : g.index y = g.index x
    · rw [h]
      simp only [siteDist, sub_self, ZMod.valMinAbs_zero, Int.natAbs_zero, Nat.add_zero,
        Nat.cast_zero, mul_zero, Real.exp_zero]
      rw [abs_of_nonneg (mul_nonneg (Q_nonneg hφ g _ _) (Q_nonneg hφ g _ _))]
      exact (mul_le_mul (Q_le_one hφ g _ _) (Q_le_one hφ g _ _)
        (Q_nonneg hφ g _ _) zero_le_one).trans_eq (one_mul 1)
    · rw [Q_support g φ (g.index x) y h, mul_zero, abs_zero]
      positivity
  change |K x y + ((g.Q φ).transpose * g.Q φ) x y| ≤ _
  rw [hgram]
  calc
    _ ≤ |K x y| + |g.Q φ (g.index x) x * g.Q φ (g.index x) y| := abs_add_le _ _
    _ ≤ _ := by linarith

/-- Scalar coercivity applies componentwise to ambient vector fields. -/
theorem vector_coercivity {X : Type*} [Fintype X] {n : ℕ} (A : Matrix X X ℝ) {a : ℝ}
    (hA : ∀ f : X → ℝ, a * ∑ x, f x ^ 2 ≤ quadratic A f) (v : X → Amb n) :
    a * ∑ x, ‖v x‖ ^ 2 ≤ ∑ x, ∑ y, A x y * inner ℝ (v x) (v y) := by
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n)))
    (fun i _ => hA (fun x => v x i))
  simp only [quadratic, EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial, ← Finset.mul_sum] at *
  convert h using 1
  · rw [Finset.sum_comm]
  · simp_rw [Finset.mul_sum]
    calc
      _ = ∑ x, ∑ i : Fin n, ∑ y, A x y * (v y i * v x i) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        exact Finset.sum_comm
      _ = ∑ i : Fin n, ∑ x, ∑ y, A x y * (v y i * v x i) := Finset.sum_comm
      _ = _ := by
        refine Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        ring

/-- Full bilinear error from the unit-direction estimate. -/
theorem entry_scale {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}
    (T : Config X n) (A : Matrix X X ℝ)
    (H : TangentCoords T →L[ℝ] TangentCoords T →L[ℝ] ℝ)
    (B : X → X → ℝ)
    (h : ∀ x y (v : Bg.SpinTangent (T x)) (w : Bg.SpinTangent (T y)),
      ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
      |H (Pi.single x v) (Pi.single y w) - A x y * inner ℝ (v : Amb n) (w : Amb n)| ≤ B x y) :
    ∀ x y (v : Bg.SpinTangent (T x)) (w : Bg.SpinTangent (T y)),
      |H (Pi.single x v) (Pi.single y w) - A x y * inner ℝ (v : Amb n) (w : Amb n)| ≤
        B x y * ‖v‖ * ‖w‖ := by
  intro x y v w
  by_cases hv : v = 0
  · simp [hv]
  by_cases hw : w = 0
  · simp [hw]
  have hvp : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hwp : 0 < ‖w‖ := norm_pos_iff.mpr hw
  let v' := ‖v‖⁻¹ • v
  let w' := ‖w‖⁻¹ • w
  have hnv : ‖v'‖ ≤ 1 := by
    dsimp only [v']
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hvp.le),
      inv_mul_cancel₀ hvp.ne']
  have hnw : ‖w'‖ ≤ 1 := by
    dsimp only [w']
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hwp.le),
      inv_mul_cancel₀ hwp.ne']
  have hs := h x y v' w' hnv hnw
  have hv' : v = ‖v‖ • v' := by
    dsimp only [v']; rw [smul_smul, mul_inv_cancel₀ hvp.ne', one_smul]
  have hw' : w = ‖w‖ • w' := by
    dsimp only [w']; rw [smul_smul, mul_inv_cancel₀ hwp.ne', one_smul]
  conv_lhs => rw [hv', hw']
  simp only [Pi.single_smul, map_smul, smul_apply, smul_eq_mul,
    Submodule.coe_smul, real_inner_smul_left, real_inner_smul_right]
  rw [show ‖w‖ * (‖v‖ * H (Pi.single x v') (Pi.single y w')) -
      A x y * (‖w‖ * (‖v‖ * inner ℝ (v' : Amb n) (w' : Amb n))) =
      (‖v‖ * ‖w‖) * (H (Pi.single x v') (Pi.single y w') -
        A x y * inner ℝ (v' : Amb n) (w' : Amb n)) by ring]
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖v‖ * ‖w‖)]
  calc
    _ ≤ (‖v‖ * ‖w‖) * B x y := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by ring

/-- Coercivity of a tangent Hessian with small entrywise error. -/
theorem tangent_coercivity {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}
    (T : Config X n) (A : Matrix X X ℝ)
    (H : TangentCoords T →L[ℝ] TangentCoords T →L[ℝ] ℝ)
    (a b : ℝ) (B : X → X → ℝ)
    (hA : ∀ f : X → ℝ, a * ∑ x, f x ^ 2 ≤ quadratic A f)
    (hB : ∀ x y, 0 ≤ B x y) (hrow : ∀ x, ∑ y, B x y ≤ b)
    (hcol : ∀ y, ∑ x, B x y ≤ b)
    (h : ∀ x y (v : Bg.SpinTangent (T x)) (w : Bg.SpinTangent (T y)),
      |H (Pi.single x v) (Pi.single y w) - A x y * inner ℝ (v : Amb n) (w : Amb n)| ≤
        B x y * ‖v‖ * ‖w‖) :
    ∀ v, (a - b) * ∑ x, ‖v x‖ ^ 2 ≤ H v v := by
  intro v
  have hc := vector_coercivity A hA (fun x => (v x : Amb n))
  change a * ∑ x, ‖v x‖ ^ 2 ≤ ∑ x, ∑ y, A x y * inner ℝ (v x : Amb n) (v y : Amb n) at hc
  have he : (∑ x, ∑ y, A x y * inner ℝ (v x : Amb n) (v y : Amb n)) - H v v ≤
      b * ∑ x, ‖v x‖ ^ 2 := by
    calc
      _ = ∑ x, ∑ y, (A x y * inner ℝ (v x : Amb n) (v y : Amb n) -
          H (Pi.single x (v x)) (Pi.single y (v y))) := by
        rw [bilinear_site_sum H v v]
        simp_rw [Finset.sum_sub_distrib]
      _ ≤ ∑ x, ∑ y, B x y * ‖v x‖ * ‖v y‖ := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
        exact (le_abs_self _).trans (by rw [abs_sub_comm]; exact h x y (v x) (v y))
      _ ≤ _ := sum_pair_le_sq B b hB hrow hcol _
  linarith

/-- Uniform exponential mass for the fine labels, measured in block units. -/
theorem fine_exp_mass {c : ℝ} (hc : 0 < c) (L : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ g : Grid, g.Legal → g.L = L → ∀ o : g.Y,
      ∑ x, Real.exp (-c * siteDist o (g.index x)) ≤ B := by
  obtain ⟨B, hB, hmass⟩ := graph_exp_mass hc
  refine ⟨((L + 1 : ℕ) : ℝ)^2 * B, by positivity, ?_⟩
  intro g hg hL o
  have h := block_sum_le g hg (fun Y => Real.exp (-c * siteDist o Y)) (fun _ => by positivity)
  rw [hL] at h
  exact h.trans (mul_le_mul_of_nonneg_left (hmass _ o) (by positivity))

/-- Exponential conjugation error, with spare decay to sum its rows. -/
theorem exp_weight_error {c ε d t : ℝ} (hc : 0 < c) (he : 0 ≤ ε)
    (hec : ε ≤ c / 2) (hd : 0 ≤ d) (ht : |t| ≤ ε * d) :
    |Real.exp t - 1| * Real.exp (-c * d) ≤ (4 * ε / c) * Real.exp (-(c / 4) * d) := by
  have ht' := abs_le.mp ht
  have h1 : |Real.exp t - 1| ≤ Real.exp (ε * d) - 1 := by
    rw [abs_le]
    constructor
    · have h := Real.add_one_le_exp (-(ε * d))
      have h' := Real.exp_le_exp.mpr ht'.1
      have h'' := Real.add_one_le_exp (ε * d)
      linarith
    · have h := Real.exp_le_exp.mpr ht'.2
      linarith
  have h2 : Real.exp (ε * d) - 1 ≤ ε * d * Real.exp (ε * d) := by
    have h := Real.add_one_le_exp (-(ε * d))
    rw [Real.exp_neg] at h
    have h' := mul_le_mul_of_nonneg_right h (Real.exp_pos (ε * d)).le
    rw [add_mul, one_mul, inv_mul_cancel₀ (Real.exp_pos _).ne'] at h'
    linarith
  have h3 : Real.exp (ε * d) * Real.exp (-c * d) ≤ Real.exp (-(c / 2) * d) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith
  have h4 : d * Real.exp (-(c / 4) * d) ≤ 4 / c := by
    have h := Real.add_one_le_exp (c / 4 * d)
    have h' : d ≤ (4 / c) * Real.exp (c / 4 * d) := by
      have h'' : c * d ≤ 4 * Real.exp (c / 4 * d) := by linarith
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      simpa [mul_comm] using h''
    calc
      _ ≤ ((4 / c) * Real.exp (c / 4 * d)) * Real.exp (-(c / 4) * d) :=
        mul_le_mul_of_nonneg_right h' (Real.exp_pos _).le
      _ = _ := by rw [mul_assoc, ← Real.exp_add]; simp
  calc
    _ ≤ (ε * d * Real.exp (ε * d)) * Real.exp (-c * d) :=
      mul_le_mul_of_nonneg_right (h1.trans h2) (Real.exp_pos _).le
    _ ≤ ε * d * Real.exp (-(c / 2) * d) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h3 (mul_nonneg he hd)
    _ = ε * (d * Real.exp (-(c / 4) * d)) * Real.exp (-(c / 4) * d) := by
      rw [mul_assoc ε, mul_assoc ε, mul_assoc d, ← Real.exp_add]
      congr 2
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      calc
        _ ≤ ε * (4 / c) := mul_le_mul_of_nonneg_left h4 he
        _ = _ := by ring

/-- Small exponential weights perturb a decaying Hessian by a summable kernel. -/
theorem exponential_conjugation {g : Grid} {n : ℕ} (T : Config g.X n)
    (H : TangentCoords T →L[ℝ] TangentCoords T →L[ℝ] ℝ)
    {c ε M : ℝ} (hc : 0 < c) (he : 0 < ε) (hec : ε ≤ c / 2) (hM : 0 ≤ M)
    (hH : ∀ x y (u : Bg.SpinTangent (T x)) (v : Bg.SpinTangent (T y)),
      |H (Pi.single x u) (Pi.single y v)| ≤
        M * Real.exp (-c * siteDist (g.index x) (g.index y)) * ‖u‖ * ‖v‖)
    (o : g.Y) (x y : g.X) (u : Bg.SpinTangent (T x)) (v : Bg.SpinTangent (T y)) :
    let w := fun x : g.X => Real.exp (-ε * siteDist o (g.index x))
    |w y / w x - 1| * |H (Pi.single x u) (Pi.single y v)| ≤
      (4 * ε / c * M * Real.exp (-(c / 4) * siteDist (g.index x) (g.index y))) *
        ‖u‖ * ‖v‖ := by
  dsimp only
  rw [← Real.exp_sub]
  have h₁ := Bg.PathGeometry.dist_triangle o (g.index x) (g.index y)
  have h₂ := Bg.PathGeometry.dist_triangle o (g.index y) (g.index x)
  rw [Bg.PathGeometry.dist_comm (g.index y) (g.index x)] at h₂
  have hd₁ : (siteDist o (g.index y) : ℝ) ≤
      (siteDist o (g.index x) : ℝ) + siteDist (g.index x) (g.index y) := by exact_mod_cast h₁
  have hd₂ : (siteDist o (g.index x) : ℝ) ≤
      (siteDist o (g.index y) : ℝ) + siteDist (g.index x) (g.index y) := by exact_mod_cast h₂
  have ht : |-ε * (siteDist o (g.index y) : ℝ) + ε * siteDist o (g.index x)| ≤
      ε * siteDist (g.index x) (g.index y) := by
    rw [abs_le]
    constructor <;> nlinarith
  have herr := exp_weight_error hc he.le hec
    (show 0 ≤ (siteDist (g.index x) (g.index y) : ℝ) by positivity) ht
  calc
    _ ≤ |Real.exp (-ε * siteDist o (g.index y) - -ε * siteDist o (g.index x)) - 1| *
        (M * Real.exp (-c * siteDist (g.index x) (g.index y)) * ‖u‖ * ‖v‖) :=
      mul_le_mul_of_nonneg_left (hH x y u v) (abs_nonneg _)
    _ = M * ‖u‖ * ‖v‖ *
        (|Real.exp (-ε * siteDist o (g.index y) + ε * siteDist o (g.index x)) - 1| *
          Real.exp (-c * siteDist (g.index x) (g.index y))) := by
      rw [show -ε * (siteDist o (g.index y) : ℝ) - -ε * siteDist o (g.index x) =
        -ε * siteDist o (g.index y) + ε * siteDist o (g.index x) by ring]
      ring
    _ ≤ _ := by
      calc
        _ ≤ M * ‖u‖ * ‖v‖ *
            (4 * ε / c * Real.exp (-(c / 4) * siteDist (g.index x) (g.index y))) :=
          mul_le_mul_of_nonneg_left herr (by positivity)
        _ = _ := by ring

/-- A uniformly coercive scalar kernel with decaying Hessian perturbations
gives uniform coercivity when the test vector has a small exponential weight. -/
theorem weighted_hessian {L : ℕ} {a c M : ℝ} (ha : 0 < a) (hc : 0 < c) (hM : 0 < M) :
    ∃ e ε : ℝ, 0 < e ∧ 0 < ε ∧
      ∀ (g : Grid), g.Legal → g.L = L →
      ∀ {n : ℕ} (T : Config g.X n) (A : Matrix g.X g.X ℝ)
        (H : TangentCoords T →L[ℝ] TangentCoords T →L[ℝ] ℝ),
        (∀ f : g.X → ℝ, a * ∑ x, f x ^ 2 ≤ quadratic A f) →
        (∀ x y, |A x y| ≤ M * Real.exp (-c * siteDist (g.index x) (g.index y))) →
        (∀ x y (u : Bg.SpinTangent (T x)) (v : Bg.SpinTangent (T y)),
          ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
          |H (Pi.single x u) (Pi.single y v) - A x y * inner ℝ (u : Amb n) (v : Amb n)| ≤
            e * Real.exp (-c * siteDist (g.index x) (g.index y))) →
        ∀ (o : g.Y) (d : TangentCoords T),
          a / 2 * ∑ x, (Real.exp (-ε * siteDist o (g.index x)) * ‖d x‖) ^ 2 ≤
            H d (fun x => Real.exp (-ε * siteDist o (g.index x)) ^ 2 • d x) := by
  obtain ⟨B, hB, hmass⟩ := fine_exp_mass (show 0 < c / 4 by positivity) L
  let e := min 1 (a / (4 * B))
  let ε := min (c / 2) (a * c / (16 * (M + 1) * B))
  have he : 0 < e := lt_min (by norm_num) (by positivity)
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have he₁ : e ≤ 1 := min_le_left _ _
  have he₂ : e * B ≤ a / 4 := by
    have h := (le_div_iff₀ (show 0 < 4 * B by positivity)).mp (min_le_right 1 _ : e ≤ _)
    linarith
  have hε₁ : ε ≤ c / 2 := min_le_left _ _
  have hε₂ : 4 * ε / c * (M + 1) * B ≤ a / 4 := by
    have h := (le_div_iff₀ (show 0 < 16 * (M + 1) * B by positivity)).mp
      (min_le_right (c / 2) _ : ε ≤ _)
    have hh : (4 * ε / c * (M + 1) * B) * c ≤ a / 4 * c := by
      field_simp
      nlinarith
    exact (mul_le_mul_iff_of_pos_right hc).mp hh
  refine ⟨e, ε, he, hε, ?_⟩
  intro g hg hL n T A H hA hAdec hH o d
  let D (x y : g.X) := e * Real.exp (-c * siteDist (g.index x) (g.index y))
  have hd (x y : g.X) : 0 ≤ D x y := by dsimp [D]; positivity
  have hdr (x : g.X) : ∑ y, D x y ≤ a / 4 := by
    calc
      _ ≤ ∑ y, e * Real.exp (-(c / 4) * siteDist (g.index x) (g.index y)) := by
        refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) he.le
        nlinarith [show 0 ≤ (siteDist (g.index x) (g.index y) : ℝ) by positivity]
      _ ≤ _ := by
        rw [← mul_sum]
        exact (mul_le_mul_of_nonneg_left (hmass g hg hL (g.index x)) he.le).trans he₂
  have hdc (y : g.X) : ∑ x, D x y ≤ a / 4 := by
    simpa only [D, Bg.PathGeometry.dist_comm] using hdr y
  have hentry := entry_scale T A H D hH
  have hcoer := tangent_coercivity T A H a (a / 4) D hA hd hdr hdc hentry
  have hHdec (x y : g.X) (u : Bg.SpinTangent (T x)) (v : Bg.SpinTangent (T y)) :
      |H (Pi.single x u) (Pi.single y v)| ≤
        (M + 1) * Real.exp (-c * siteDist (g.index x) (g.index y)) * ‖u‖ * ‖v‖ := by
    have hinner : |inner ℝ (u : Amb n) (v : Amb n)| ≤ ‖u‖ * ‖v‖ := abs_real_inner_le_norm _ _
    calc
      _ ≤ |H (Pi.single x u) (Pi.single y v) - A x y * inner ℝ (u : Amb n) (v : Amb n)| +
          |A x y * inner ℝ (u : Amb n) (v : Amb n)| := by
        simpa [sub_add_cancel] using abs_add_le
          (H (Pi.single x u) (Pi.single y v) - A x y * inner ℝ (u : Amb n) (v : Amb n))
          (A x y * inner ℝ (u : Amb n) (v : Amb n))
      _ ≤ D x y * ‖u‖ * ‖v‖ +
          (M * Real.exp (-c * siteDist (g.index x) (g.index y))) * (‖u‖ * ‖v‖) := by
        rw [abs_mul]
        exact add_le_add (hentry x y u v) (mul_le_mul (hAdec x y) hinner
          (abs_nonneg _) (by positivity))
      _ ≤ _ := by
        dsimp only [D]
        have h := mul_le_mul_of_nonneg_right he₁
          (show 0 ≤ Real.exp (-c * siteDist (g.index x) (g.index y)) * ‖u‖ * ‖v‖ by positivity)
        calc
          _ = e * (Real.exp (-c * siteDist (g.index x) (g.index y)) * ‖u‖ * ‖v‖) +
              M * (Real.exp (-c * siteDist (g.index x) (g.index y)) * ‖u‖ * ‖v‖) := by
            ring
          _ ≤ 1 * (Real.exp (-c * siteDist (g.index x) (g.index y)) * ‖u‖ * ‖v‖) +
              M * (Real.exp (-c * siteDist (g.index x) (g.index y)) * ‖u‖ * ‖v‖) :=
            add_le_add_left h _
          _ = _ := by ring
  let K (x y : g.X) :=
    4 * ε / c * (M + 1) * Real.exp (-(c / 4) * siteDist (g.index x) (g.index y))
  have hk (x y : g.X) : 0 ≤ K x y := by dsimp [K]; positivity
  have hkr (x : g.X) : ∑ y, K x y ≤ a / 4 := by
    dsimp only [K]
    rw [← mul_sum]
    exact (mul_le_mul_of_nonneg_left (hmass g hg hL (g.index x)) (by positivity)).trans hε₂
  have hkc (y : g.X) : ∑ x, K x y ≤ a / 4 := by
    simpa only [K, Bg.PathGeometry.dist_comm] using hkr y
  have h := weighted_bilinear_lower H (a - a / 4) (a / 4) K hk hkr hkc hcoer
    (fun x => Real.exp (-ε * siteDist o (g.index x))) (fun _ => Real.exp_pos _)
    (exponential_conjugation T H hc hε hε₁ (by positivity) hHdec o) d
  convert h using 1
  ring

end SigmaModel.CompactMinimumComparison
