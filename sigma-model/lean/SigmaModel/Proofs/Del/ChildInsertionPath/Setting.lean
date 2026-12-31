module

public import SigmaModel.Defs.Del.Refinement
public import SigmaModel.Proofs.Del.ChildInsertionPath.Energy
public import SigmaModel.Proofs.Del.ChildInsertionPath.Geometry
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Constants, smallness at large scale and grid data for DelChildInsertionPath

The constants are fixed before the scale (P2:L4020–4022, L4049); `Large` collects the finitely
many inequalities which hold at all large scales, and `Data` the facts of one observation.
-/

public section

namespace SigmaModel.DelChildInsertionPath

open Compact Del Filter

/-- The constants which do not depend on the scale. -/
structure Consts where
  L : ℕ
  D : ℝ
  A : ℝ
  S : ℝ
  B : ℝ
  csp : ℝ
  M4 : ℝ
  Cf : ℝ
  Cq : ℝ
  ac : ℝ
  a : ℝ
  Bp : ℝ
  Cpred : ℝ
  η : ℝ
  s₀ : ℕ
  tests : Tests
  eps : ℝ

structure Consts.Good (c : Consts) : Prop where
  L : 10 ≤ c.L
  D : 1 ≤ c.D
  A : 0 < c.A
  S : 0 ≤ c.S
  B : 0 < c.B
  csp : 0 < c.csp
  M4 : 0 ≤ c.M4
  Cf : 0 ≤ c.Cf
  Cq : 0 ≤ c.Cq
  ac : 0 < c.ac
  a : 0 < c.a
  Bp : 0 < c.Bp
  Cpred : c.Cpred / c.L < 1 / 3
  η : 0 < c.η
  τ : 0 < c.tests.τ
  chordε : 0 < c.tests.ε
  δ : 0 < c.tests.δ
  T : 0 < c.tests.T
  eps : 0 < c.eps

namespace Consts

variable (c : Consts)

@[expose] noncomputable section

def kV : ℝ := 80 * c.D
def kp : ℝ := c.A + 1
def SP : ℝ := c.Bp * expMass c.a
def k1 : ℝ := c.SP * c.kV + 1
def k3 : ℝ := 6 * c.k1
def k2 : ℝ := 2 + c.Bp * c.kp * (expMass (c.a / 2) / (c.a / 2)) + 8 * c.A
def kc : ℝ := c.A + 2 + 8 * c.k2
def kf : ℝ := expMass (c.csp / 16) * (c.kc / (c.csp / 16) + 1)
def kK : ℝ := c.B * expMass c.csp * (c.kc / c.csp + 1)
def kO : ℝ := (13 * c.L * c.D) ^ 2
def e1 : ℝ := c.kO * ((c.S + c.M4) * (4 * c.k3))
def e3 : ℝ := c.kO * (c.kK * c.k2 ^ 2 + c.S / 2 * c.k2 ^ 4 + 4 * c.Cf * c.kf ^ 3 * c.k2)
def err1 (s : ℝ) : ℝ := (s ^ 6)⁻¹ + c.Cq * Real.exp (-c.ac * s) + c.Cq / 2 * (s ^ 8)⁻¹
def err2 (s : ℝ) : ℝ := (s ^ 6)⁻¹ + c.Cq * Real.exp (-c.ac * s) + c.Cq / 2 * (c.kp / s) ^ 2
def errInc (s : ℝ) : ℝ := 64 * (c.L * c.D) ^ 2 * Real.exp c.η * (s ^ 2 * Real.exp (-c.η * s))
def theta : ℝ := min (min (c.tests.τ / 8) (c.tests.ε / 2)) (min c.tests.δ 1)
/-- The speed of the family of exact profiles. -/
def speed : ℝ := c.A * (12 * c.L ^ 2 * c.D + (c.L + 1) * (2 * c.L + 2)) + 28
/-- The length of each of the three arcs. -/
def arc : ℝ := 2 * (c.speed + 4)

end

end Consts

/-- The inequalities which hold at every large scale. -/
structure Large (c : Consts) (s : ℝ) : Prop where
  hundred : 100 ≤ s
  s0 : (c.s₀ : ℝ) ≤ s
  rcut : (c.tests.rcut : ℝ) + 10 ≤ s
  err1 : c.err1 s ≤ (s ^ 4)⁻¹ / 4
  err2 : s * c.err2 s ≤ 1 / 4
  big : 160 * c.D + 10 * c.k3 + 10 ≤ s
  k2 : c.k2 ≤ s
  theta : c.kc / s ≤ c.theta
  tail : s * Real.exp (-(c.csp / 16) * s) ≤ 1 / 2
  budget1 : c.e1 / s ≤ c.eps
  budget3 : c.e3 / s ≤ c.eps
  incr : c.errInc s ≤ c.eps / 4

private theorem tendsto_pow_exp (n : ℕ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun s : ℝ => s ^ n * Real.exp (-a * s)) atTop (nhds 0) := by
  refine (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n : ℝ) a ha).congr fun s => ?_
  rw [Real.rpow_natCast]

private theorem tendsto_inv_pow {n : ℕ} (hn : n ≠ 0) :
    Tendsto (fun s : ℝ => (s ^ n)⁻¹) atTop (nhds 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_pow_atTop hn)

private theorem eventually_div_le (a : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ s : ℝ in atTop, a / s ≤ b :=
  (tendsto_const_nhds.div_atTop tendsto_id).eventually_le_const hb

private theorem eventually_err1 (c : Consts) (hc : c.Good) :
    ∀ᶠ s : ℝ in atTop, c.err1 s ≤ (s ^ 4)⁻¹ / 4 := by
  have h : Tendsto (fun s : ℝ => (s ^ 2)⁻¹ + c.Cq * (s ^ 4 * Real.exp (-c.ac * s)) +
      c.Cq / 2 * (s ^ 4)⁻¹) atTop (nhds (0 + c.Cq * 0 + c.Cq / 2 * 0)) :=
    ((tendsto_inv_pow two_ne_zero).add ((tendsto_pow_exp 4 hc.ac).const_mul _)).add
      ((tendsto_inv_pow four_ne_zero).const_mul _)
  simp only [mul_zero, add_zero] at h
  filter_upwards [h.eventually_le_const (show (0 : ℝ) < 1 / 4 by norm_num),
    eventually_gt_atTop 0] with s hs h0
  have e : c.err1 s = (s ^ 4)⁻¹ * ((s ^ 2)⁻¹ + c.Cq * (s ^ 4 * Real.exp (-c.ac * s)) +
      c.Cq / 2 * (s ^ 4)⁻¹) := by
    unfold Consts.err1
    field_simp
  rw [e]
  exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (by ring)

private theorem eventually_err2 (c : Consts) (hc : c.Good) :
    ∀ᶠ s : ℝ in atTop, s * c.err2 s ≤ 1 / 4 := by
  have h : Tendsto (fun s : ℝ => (s ^ 5)⁻¹ + c.Cq * (s ^ 1 * Real.exp (-c.ac * s)) +
      c.Cq / 2 * c.kp ^ 2 * (s ^ 1)⁻¹) atTop
      (nhds (0 + c.Cq * 0 + c.Cq / 2 * c.kp ^ 2 * 0)) :=
    ((tendsto_inv_pow (by norm_num)).add ((tendsto_pow_exp 1 hc.ac).const_mul _)).add
      ((tendsto_inv_pow one_ne_zero).const_mul _)
  simp only [mul_zero, add_zero] at h
  filter_upwards [h.eventually_le_const (show (0 : ℝ) < 1 / 4 by norm_num),
    eventually_gt_atTop 0] with s hs h0
  refine le_of_eq_of_le ?_ hs
  unfold Consts.err2
  field_simp

theorem large_eventually (c : Consts) (hc : c.Good) : ∀ᶠ s : ℝ in atTop, Large c s := by
  have hθ : 0 < c.theta := by
    have := hc.τ
    have := hc.chordε
    have := hc.δ
    unfold Consts.theta
    refine lt_min (lt_min ?_ ?_) (lt_min ?_ one_pos) <;> linarith
  have h9 : ∀ᶠ s : ℝ in atTop, s * Real.exp (-(c.csp / 16) * s) ≤ 1 / 2 := by
    have ha : 0 < c.csp / 16 := by
      have := hc.csp
      positivity
    refine ((tendsto_pow_exp 1 ha).eventually_le_const
      (show (0 : ℝ) < 1 / 2 by norm_num)).mono fun s hs => ?_
    rwa [pow_one] at hs
  have h12 : ∀ᶠ s : ℝ in atTop, c.errInc s ≤ c.eps / 4 := by
    have h := (tendsto_pow_exp 2 hc.η).const_mul (64 * (c.L * c.D) ^ 2 * Real.exp c.η)
    rw [mul_zero] at h
    exact h.eventually_le_const (by linarith [hc.eps])
  filter_upwards [eventually_ge_atTop (100 : ℝ), eventually_ge_atTop (c.s₀ : ℝ),
    eventually_ge_atTop ((c.tests.rcut : ℝ) + 10), eventually_err1 c hc, eventually_err2 c hc,
    eventually_ge_atTop (160 * c.D + 10 * c.k3 + 10), eventually_ge_atTop c.k2,
    eventually_div_le c.kc hθ, h9, eventually_div_le c.e1 hc.eps,
    eventually_div_le c.e3 hc.eps, h12] with s h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

/-- The facts on one observation, its incoming energy and its regular minimum. -/
structure Data (c : Consts) (s : ℝ) (g : Grid) (φ ψ : ℝ → ℝ) (frame : Sph 3 → Sph 3)
    (U : Config g.X 3 → ℝ) (K : Matrix g.X g.X ℝ)
    (Sstar : Config g.Y 3 → Config g.X 3) : Prop where
  legal : g.Legal
  side : g.L = c.L
  size : 100000 * (c.L * c.D * s + c.s₀ + 1) < g.coarse
  kern : KernelFacts K c.S
  decay : ∀ x y, |K x y| ≤ c.B * Real.exp (-2 * c.csp * siteDist x y)
  smooth : ∀ q ∈ chart (R := g.fine) (n := 3) c.tests.τ,
    DifferentiableAt ℝ (normalizedExtension (remainder K U)) (fun x => (q x : Amb 3))
  crude : ∀ q ∈ chart (R := g.fine) (n := 3) c.tests.τ, ∀ x, ∀ v : Amb 3, ‖v‖ ≤ 1 →
    |jet (remainder K U) q ![x] ![v]| ≤ c.M4
  force : ∀ q ∈ chart (R := g.fine) (n := 3) c.tests.τ, ∀ o, ∀ v : Amb 3, ‖v‖ ≤ 1 →
    |jet (remainder K U) q ![o] ![v]| ≤ c.Cf *
      (∑ x, Real.exp (-(c.csp / 8) * siteDist o x) * ‖(q x : Amb 3) - q o‖) ^ 3
  incr : IncrementMatch true c.tests.τ 1 c.η c.s₀ U U
  weight : ∀ x Y, |g.P φ K x Y| ≤ c.Bp * Real.exp (-c.a * siteDist (g.index x) Y)
  sum_one : ∀ x, ∑ Y, g.P φ K x Y = 1
  predict : ∀ V : Config g.Y 3, ∀ dv : ℝ, 0 ≤ dv → (∀ e : Bond g.coarse, chord V e ≤ dv) →
    ∀ e : Bond g.fine, ‖g.predict φ K V e.1 - g.predict φ K V e.tip‖ ≤ c.Cpred / c.L * dv
  near : ∀ V ∈ chart (R := g.coarse) (n := 3) (4 * c.tests.τ), ∀ dv : ℝ, 0 ≤ dv →
    (∀ e : Bond g.coarse, chord V e ≤ dv) →
    ∀ x, ‖(Sstar V x : Amb 3) - g.predict φ K V x‖ ≤ c.Cq / 2 * dv ^ 2
  local_min : ∀ V ∈ chart (R := g.coarse) (n := 3) (4 * c.tests.τ),
    ∀ V' ∈ chart (R := g.coarse) (n := 3) (4 * c.tests.τ),
    ∀ A : Finset g.Y, A.Nonempty → (∀ Y ∉ A, V Y = V' Y) →
    ∀ x, dist (Sstar V x) (Sstar V' x) ≤
      c.Cq * Real.exp (-c.ac * Hist.setDistance {g.index x} A)
  chordX : ∀ q : Config g.X 3, Ecut c.tests.rate q < 3 * c.tests.T →
    ∀ e, chord q e ≤ c.tests.τ / 8
  chordV : ∀ q : Config g.Y 3, Ecut c.tests.rate q < 3 * c.tests.T →
    ∀ e, chord q e ≤ c.tests.τ / 8
  energy : ∀ t : ℝ, s ≤ t → t ≤ c.L * s → ∀ (p : g.X) (offset : E2), ‖offset‖ ≤ 1 →
    ∀ (b : Sph 3) (phase : Sph 2) (sign : Fin 2),
    |spinEnergy c.tests U (exactInsert ψ (c.D * t) t frame p offset b phase sign (fun _ => b)) -
      spinEnergy c.tests U (fun _ => b) - 4 * Real.pi| ≤ c.eps / 4

/-- The fields of one face: the coarse pair and the two fine outputs, P2:L4012–4015. -/
structure Faces (c : Consts) (s : ℝ) (g : Grid) (ψ : ℝ → ℝ) (frame : Sph 3 → Sph 3)
    (Sstar : Config g.Y 3 → Config g.X 3) (p : g.Y) (V V' : Config g.Y 3)
    (coarsePhase : Sph 2) (sign : Fin 2) (X X' : Config g.X 3) : Prop where
  event : V ∈ insertionEvent c.D s p
  eq : V' = insertionMap ψ (c.D * s) s frame p (baseSite c.D s p) coarsePhase sign V
  cutV : Ecut c.tests.rate V < 3 * c.tests.T
  cutV' : Ecut c.tests.rate V' < 3 * c.tests.T
  cutX : Ecut c.tests.rate X < 3 * c.tests.T
  cutX' : Ecut c.tests.rate X' < 3 * c.tests.T
  agree : agreesOff (ball (refineCorner g p) (Nat.ceil (3 * c.L * c.D * s))) X X'
  window : ∀ x, g.index x ∈ ball p (Nat.ceil (10 * c.D * s)) →
    dist (X x) (Sstar V x) ≤ s ^ (-6 : ℝ) ∧ dist (X' x) (Sstar V' x) ≤ s ^ (-6 : ℝ)

end SigmaModel.DelChildInsertionPath
