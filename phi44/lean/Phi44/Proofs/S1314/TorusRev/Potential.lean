module

public import Phi44.Defs.S1314.TorusDynamics
public import Phi44.Proofs.S1314.TorusRev.Infra.HelfferSjostrand.Potential
import Phi44.Proofs.S7.Convex.Laplacian
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Linarith

/-!
# The torus energy as a potential on the Euclidean field space

The Langevin dynamics of the torus (paper line 4452) is the gradient diffusion
`dφ = -∇H(φ) dt + √2 dB` of the energy `H = gibbsEnergy` of `e.gibbs`, read on
`EuclideanSpace ℝ (TorusSite L)`: the gradient of `H` is minus the drift `Δφ − mφ − gφ³`, its
Hessian is at least `m` (the Laplacian is nonpositive and the quartic term convex), `e^{-H}` is
integrable for `g > 0`, and the Gibbs law of `H` is the torus Gibbs measure.
-/

@[expose] public section

noncomputable section

open MeasureTheory InnerProductSpace Filter
open scoped Gradient ContDiff Matrix Topology

namespace Phi44.Proofs.TorusRev

variable (L : ℕ) [NeZero L]

/-- The Euclidean carrier of the fields of the torus of side `L`. -/
abbrev TorusE := EuclideanSpace ℝ (TorusSite L)

/-- The energy `H` of `e.gibbs` on the Euclidean field space. -/
def torusPot (m g : ℝ) (e : TorusE L) : ℝ := gibbsEnergy L m g (WithLp.ofLp e)

/-- Minus the drift of the torus Langevin equation, on the Euclidean field space. -/
def torusForce (m g : ℝ) (e : TorusE L) : TorusE L :=
  WithLp.toLp 2 (fun x => -torusLangevinDrift L m g (WithLp.ofLp e) x)

variable {L}

private theorem sum_shift (f : TorusSite L → ℝ) (u : TorusSite L) :
    ∑ x, f (x + u) = ∑ x, f x :=
  Equiv.sum_comp (Equiv.addRight u) f

/-- Summation by parts along one direction of the torus. -/
private theorem sum_grad_mul (a b : TorusField L) (u : TorusSite L) :
    ∑ x, (a (x + u) - a x) * (b (x + u) - b x) =
      ∑ x, (2 * a x - a (x + u) - a (x - u)) * b x := by
  have h1 : ∑ x, a (x + u) * b (x + u) = ∑ x, a x * b x := sum_shift (fun x => a x * b x) u
  have h2 : ∑ x, a x * b (x + u) = ∑ x, a (x - u) * b x := by
    rw [← sum_shift (fun x => a (x - u) * b x) u]
    simp only [add_sub_cancel_right]
  have e1 : ∀ x, (a (x + u) - a x) * (b (x + u) - b x) =
      a (x + u) * b (x + u) - a (x + u) * b x - a x * b (x + u) + a x * b x := fun x => by ring
  have e2 : ∀ x, (2 * a x - a (x + u) - a (x - u)) * b x =
      2 * (a x * b x) - a (x + u) * b x - a (x - u) * b x := fun x => by ring
  simp only [e1, e2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h2]
  ring

private theorem inner_apply_sum (a b : TorusE L) : ⟪a, b⟫_ℝ = ∑ x, a x * b x := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun x _ => mul_comm _ _

/-- The gradient of the torus energy is minus the Langevin drift. -/
theorem hasFDerivAt_torusPot (m g : ℝ) (e : TorusE L) :
    HasFDerivAt (torusPot L m g) (toDual ℝ (TorusE L) (torusForce L m g e)) e := by
  have hp : ∀ y, HasFDerivAt (fun e : TorusE L => e y) (PiLp.proj 2 (fun _ : TorusSite L => ℝ) y) e :=
    fun y => PiLp.hasFDerivAt_apply (𝕜 := ℝ) (E := fun _ : TorusSite L => ℝ) 2 e y
  have H := HasFDerivAt.fun_sum (u := Finset.univ) fun x _ =>
    ((((HasFDerivAt.fun_sum (u := Finset.univ) fun k _ =>
        ((hp (x + unitSite k)).sub (hp x)).pow 2).const_mul (1 / 2 : ℝ)).add
      (((hp x).pow 2).const_mul (m / 2))).add (((hp x).pow 4).const_mul (g / 4)))
  convert H using 1
  · funext e'
    simp [torusPot, gibbsEnergy, torusGrad]
  · refine ContinuousLinearMap.ext fun v => ?_
    rw [toDual_apply_apply, inner_apply_sum]
    simp only [torusForce, torusLangevinDrift, laplacian_mulVec_apply, FunLike.coe_sum,
      Finset.sum_apply, add_apply, smul_apply, sub_apply, PiLp.proj_apply, smul_eq_mul,
      nsmul_eq_mul, Pi.sub_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    have hk : ∀ k : Fin 4, ∑ x, (e (x + unitSite k) - e x) * (v (x + unitSite k) - v x) =
        ∑ x, (2 * e x - e (x + unitSite k) - e (x - unitSite k)) * v x :=
      fun k => sum_grad_mul (WithLp.ofLp e) (WithLp.ofLp v) (unitSite k)
    have h1 : ∀ x, (1 / 2 : ℝ) * ∑ k : Fin 4, 2 * (e (x + unitSite k) - e x) *
        (v (x + unitSite k) - v x) =
          ∑ k : Fin 4, (e (x + unitSite k) - e x) * (v (x + unitSite k) - v x) := fun x => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    have hG : ∑ x, (1 / 2 : ℝ) * ∑ k : Fin 4, 2 * (e (x + unitSite k) - e x) *
        (v (x + unitSite k) - v x) =
          ∑ x, (∑ k : Fin 4, (2 * e x - e (x + unitSite k) - e (x - unitSite k))) * v x := by
      simp only [h1]
      rw [Finset.sum_comm]
      simp only [hk]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => by rw [Finset.sum_mul]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hG, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring

theorem gradient_torusPot (m g : ℝ) : ∇ (torusPot L m g) = torusForce L m g :=
  funext fun e => ((hasGradientAt_iff_hasFDerivAt).2 (hasFDerivAt_torusPot m g e)).gradient

theorem contDiff_torusPot (m g : ℝ) : ContDiff ℝ 2 (torusPot L m g) := by
  unfold torusPot gibbsEnergy torusGrad
  fun_prop

theorem contDiff_torusForce (m g : ℝ) : ContDiff ℝ 1 (torusForce L m g) := by
  unfold torusForce torusLangevinDrift
  simp only [laplacian_mulVec_apply]
  refine (PiLp.contDiff_toLp).comp ?_
  refine contDiff_pi.2 fun x => ?_
  fun_prop

/-- Monotonicity of the force: `⟪a - b, F a - F b⟫ ≥ m ‖a - b‖²` for `g ≥ 0`. -/
theorem inner_torusForce_sub_ge (m g : ℝ) (hg : 0 ≤ g) (a b : TorusE L) :
    m * ‖a - b‖ ^ 2 ≤ ⟪a - b, torusForce L m g a - torusForce L m g b⟫_ℝ := by
  set d : TorusField L := fun x => a x - b x with hd
  have hlap := convex_laplacian_energy (N := L) d
  have hlap0 : 0 ≤ d ⬝ᵥ (-laplacian L *ᵥ d) := by
    rw [hlap]; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcube : ∀ x, 0 ≤ d x * (g * a x ^ 3 - g * b x ^ 3) := fun x => by
    have : d x * (g * a x ^ 3 - g * b x ^ 3) =
        g * ((a x - b x) ^ 2 * ((a x + b x / 2) ^ 2 + 3 / 4 * b x ^ 2)) := by
      simp only [hd]; ring
    rw [this]; positivity
  have hlin : (laplacian L *ᵥ WithLp.ofLp a) - (laplacian L *ᵥ WithLp.ofLp b) = laplacian L *ᵥ d := by
    rw [← Matrix.mulVec_sub]; rfl
  rw [inner_apply_sum, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  have hexp : ∀ x, (a - b) x * (torusForce L m g a - torusForce L m g b) x =
      -(d x * (laplacian L *ᵥ d) x) + m * d x ^ 2 + d x * (g * a x ^ 3 - g * b x ^ 3) := by
    intro x
    have hx := congrFun hlin x
    simp only [Pi.sub_apply] at hx
    simp only [torusForce, torusLangevinDrift, PiLp.sub_apply, hd]
    rw [← hx]
    ring
  simp only [hexp, Finset.sum_add_distrib, Real.norm_eq_abs, sq_abs, ← Finset.mul_sum]
  have hl : -(∑ x, d x * (laplacian L *ᵥ d) x) = d ⬝ᵥ (-laplacian L *ᵥ d) := by
    simp only [dotProduct, Matrix.neg_mulVec, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
  have hsq : ∑ x, (a - b) x ^ 2 = ∑ x, d x ^ 2 := rfl
  rw [Finset.sum_neg_distrib, hl, hsq]
  have := Finset.sum_nonneg fun x (_ : x ∈ Finset.univ) => hcube x
  linarith

/-- The Hessian of the torus energy is at least the mass: `Hess H ≥ m`, in the form used by the
gradient diffusion (`-K ‖u‖² ≤ ⟪u, Hess H u⟫` with `K = -m`). -/
theorem torusPot_hess (m g : ℝ) (hg : 0 ≤ g) (x u : TorusE L) :
    -(-m) * ‖u‖ ^ 2 ≤ ⟪u, Infra.HelfferSjostrand.hess (torusPot L m g) x u⟫_ℝ := by
  rw [neg_neg]
  unfold Infra.HelfferSjostrand.hess
  rw [gradient_torusPot]
  set D := fderiv ℝ (torusForce L m g) x
  have hD : HasFDerivAt (torusForce L m g) D x :=
    ((contDiff_torusForce m g).differentiable one_ne_zero x).hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ => x + s • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x
  have hD0 : HasFDerivAt (torusForce L m g) D (x + (0 : ℝ) • u) := by simpa using hD
  have hcomp : HasDerivAt (fun s : ℝ => torusForce L m g (x + s • u)) (D u) 0 :=
    HasFDerivAt.comp_hasDerivAt (l := torusForce L m g) (l' := D) (0 : ℝ) hD0 hline
  have hh : HasDerivAt (fun s : ℝ => ⟪u, torusForce L m g (x + s • u)⟫_ℝ) ⟪u, D u⟫_ℝ 0 :=
    ((hasDerivAt_const (0 : ℝ) u).inner ℝ hcomp).congr_deriv (by simp)
  have hslope := hh.tendsto_slope_zero_right
  refine ge_of_tendsto hslope ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  have hmono := inner_torusForce_sub_ge m g hg (x + s • u) x
  simp only [add_sub_cancel_left, inner_smul_left, norm_smul, Real.norm_eq_abs, abs_of_pos hs,
    conj_trivial, mul_pow, inner_sub_right] at hmono
  simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
  rw [le_inv_mul_iff₀ hs]
  nlinarith

/-- `e^{-H}` is integrable on the field space for `g > 0`. -/
theorem integrable_exp_neg_gibbsEnergy (m g : ℝ) (hg : 0 < g) :
    Integrable (fun s : TorusField L => Real.exp (-gibbsEnergy L m g s)) := by
  let c := (1 - m / 2) ^ 2 / g
  let f (z : ℝ) := Real.exp (c - z ^ 2)
  have hf : Integrable f := by
    simpa only [f, sub_eq_add_neg, Real.exp_add, neg_mul, one_mul] using
      (integrable_exp_neg_mul_sq (b := 1) zero_lt_one).const_mul (Real.exp c)
  have hprod : Integrable (fun s : TorusField L => ∏ i, f (s i)) := by
    rw [volume_pi]
    exact Integrable.fintype_prod (f := fun _ => f) (fun _ => hf)
  apply hprod.mono'
  · unfold gibbsEnergy torusGrad
    fun_prop
  · filter_upwards [] with s
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _), ← Real.exp_sum]
    apply Real.exp_le_exp.mpr
    rw [gibbsEnergy, ← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro i _
    have hq : 0 ≤ g / 4 * (s i ^ 2 - 2 * (1 - m / 2) / g) ^ 2 :=
      mul_nonneg (by positivity) (sq_nonneg _)
    have hgrad : 0 ≤ ∑ j, torusGrad L s i j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : g / 4 * (s i ^ 2 - 2 * (1 - m / 2) / g) ^ 2 =
        g / 4 * s i ^ 4 - (1 - m / 2) * s i ^ 2 + (1 - m / 2) ^ 2 / g := by
      field_simp
      ring
    simp only [c]
    nlinarith

theorem integrable_exp_neg_torusPot (m g : ℝ) (hg : 0 < g) :
    Integrable (fun e : TorusE L => Real.exp (-torusPot L m g e)) :=
  (PiLp.volume_preserving_ofLp _).integrable_comp (integrable_exp_neg_gibbsEnergy m g hg).aestronglyMeasurable |>.2 (integrable_exp_neg_gibbsEnergy m g hg)

/-- The Gibbs law of the Euclidean potential is the torus Gibbs measure, transported. -/
theorem gibbs_torusPot (m g : ℝ) :
    Infra.HelfferSjostrand.gibbs (torusPot L m g) =
      (torusGibbs L m g).map (WithLp.toLp 2) := by
  have hmp := PiLp.volume_preserving_toLp (TorusSite L)
  have hemb : MeasurableEmbedding (WithLp.toLp 2 : TorusField L → TorusE L) :=
    (MeasurableEquiv.toLp 2 (TorusField L)).measurableEmbedding
  have hZ : ∫ e : TorusE L, Real.exp (-torusPot L m g e) =
      ∫ s : TorusField L, Real.exp (-gibbsEnergy L m g s) := by
    rw [← hmp.integral_comp hemb]
    rfl
  ext A hA
  rw [Measure.map_apply hemb.measurable hA, Infra.HelfferSjostrand.gibbs, torusGibbs,
    tilted_apply' _ _ hA, tilted_apply' _ _ (hemb.measurable hA), hZ,
    ← hmp.setLIntegral_comp_preimage_emb hemb]
  rfl

end Phi44.Proofs.TorusRev
