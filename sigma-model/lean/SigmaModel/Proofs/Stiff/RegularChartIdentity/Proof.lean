module

public import SigmaModel.Statements.Stiff.GaussianParts
public import SigmaModel.Defs.Stiff.Input
public import SigmaModel.Proofs.Stiff.RegularChartIdentity.Potential
public import SigmaModel.Proofs.Stiff.RegularChartIdentity.Algebra
import SigmaModel.Proofs.Compact.GridFacts.Weights
import SigmaModel.Proofs.Compact.Quartic.Quadratic

/-!
# `RegularChartIdentity` (P2:L2709–2713, L2728–2735)

`RegularChartIdentity.Stmt` asks for a block side of at least ten. `g.Legal` alone allows block
sides for which a block has no site in the support of the profile, so that a row of `Q` vanishes.
The weights of the paper are normalized. With rows of `Q` of sum one, all three conclusions hold.

The proof: the potential in the common chart is even and smooth at the pole (`Potential.lean`);
the moving frames at the prediction give exactly that potential at `u = y + β w` (`Chart.lean`);
the Taylor terms are read by `Jets.lean`; and the two Gaussian expansions agree by integration
by parts (`Gauss.lean`, `Algebra.lean`).

* `of_rowSum`: the statement with `∀ Y, ∑ x, g.Q D.φ Y x = 1` added.
* `of_ten_le`: the statement for `10 ≤ g.L`, which gives the row sums.
* `proof`: `RegularChartIdentity.Stmt`.
-/

public section

open Filter MvPolynomial SigmaModel.DriftWard SigmaModel.Compact SigmaModel.Stiff
  SigmaModel.Pred
open SigmaModel.ReferenceJetStep (transverse poleEnergy)
open scoped Topology Nat Matrix

namespace SigmaModel.RegularChartIdentity

variable {d : ℕ}

/-! ## The path of the common coordinates -/

section Path

variable {X Y : Type} [Fintype Y] (P : Matrix X Y ℝ) (v : Y → Amb d)

/-- The prediction `P v` of the coarse tangent field. -/
@[expose] noncomputable def wfield (x : X) : Amb d := ∑ Y, P x Y • v Y

/-- The first coordinate of the unnormalized prediction, as a function of `t = s²`. -/
@[expose] noncomputable def nfun (x : X) (t : ℝ) : ℝ := ∑ Y, P x Y * √(1 - t * ‖v Y‖ ^ 2)

/-- `β` at the site `x`. -/
@[expose] noncomputable def beta (y : X → Amb d) (x : X) (t : ℝ) : ℝ :=
  bfun (nfun P v x) (‖wfield P v x‖ ^ 2) (‖y x‖ ^ 2) (inner ℝ (wfield P v x) (y x)) t

/-- The fine coordinate `y + β w` together with the coarse one. -/
@[expose] noncomputable def path (y : X → Amb d) (t : ℝ) : (X → Amb d) × (Y → Amb d) :=
  (fun x => y x + beta P v y x t • wfield P v x, v)

variable (hP : ∀ x, ∑ Y, P x Y = 1)
include hP

theorem nfun_zero (x : X) : nfun P v x 0 = 1 := by
  simp [nfun, hP x]

omit hP in
theorem contDiffAt_nfun (x : X) (n : WithTop ℕ∞) : ContDiffAt ℝ n (nfun P v x) 0 :=
  ContDiffAt.sum fun Y _ => contDiffAt_const.mul
    ((contDiffAt_const.sub (contDiffAt_id.mul contDiffAt_const)).sqrt (by simp))

theorem contDiffAt_beta (y : X → Amb d) (x : X) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (beta P v y x) 0 :=
  contDiffAt_bfun (contDiffAt_nfun P v x n) (nfun_zero P v hP x) _ _ _

theorem contDiffAt_path [Fintype X] (y : X → Amb d) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (path P v y) 0 :=
  (contDiffAt_pi.2 fun x => contDiffAt_const.add
    ((contDiffAt_beta P v hP y x n).smul contDiffAt_const)).prodMk contDiffAt_const

end Path

/-! ## The exact change of variables -/

private theorem sum_driftChart {X Y : Type} [Fintype Y] (P : Matrix X Y ℝ) (v : Y → Amb d)
    (x : X) (s : ℝ) :
    ∑ Y, P x Y • driftChart (s • v Y) =
      nfun P v x (s ^ 2) • pole d + s • transverse d (wfield P v x) := by
  have h (Y : Y) : P x Y • driftChart (s • v Y) =
      (P x Y * √(1 - s ^ 2 * ‖v Y‖ ^ 2)) • pole d + s • transverse d (P x Y • v Y) := by
    rw [driftChart_pole, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, smul_add, smul_smul,
      map_smul, map_smul, smul_comm s]
  simp only [h, Finset.sum_add_distrib, nfun, wfield, map_sum, Finset.sum_smul, Finset.smul_sum]

private theorem euclidSite_smul' {X : Type} (s : ℝ) (z : EuclidCoords X d) (x : X) :
    euclidSite (s • z) x = s • euclidSite z x := rfl

private theorem eventually_le_of_zero {k : ℝ → ℝ} (hk : ContinuousAt k 0) {a : ℝ}
    (h : k 0 < a) : ∀ᶠ s in 𝓝 0, k s ≤ a :=
  hk.tendsto.eventually_le_const h

variable {g : Grid} (D : ConditionalData g d)

/-- Near the pole, the potential in the moving frames is the potential in the common chart at
the point `u = y + β w`. -/
theorem poleCore_eq (hτ : 0 < D.tests.τ)
    (hP : ∀ x, ∑ Y, g.P D.φ D.incoming.K x Y = 1) (v : g.Y → Amb d)
    (z : EuclidCoords g.X d) :
    (fun s : ℝ => D.poleCore (s • v) (s • z)) =ᶠ[𝓝 0] fun s =>
      potential D.incoming.U (g.Q D.φ)
        (s • path (g.P D.φ D.incoming.K) v (euclidSite z) (s ^ 2)) := by
  set P := g.P D.φ D.incoming.K with hPdef
  set y : g.X → Amb d := euclidSite z with hy
  set w : g.X → Amb d := wfield P v with hw
  have hsq : Tendsto (fun s : ℝ => s ^ 2) (𝓝 0) (𝓝 0) :=
    (continuous_pow 2).tendsto' 0 0 (zero_pow two_ne_zero)
  have hsmall (a : Amb d) {b : ℝ} (hb : 0 < b) : ∀ᶠ s : ℝ in 𝓝 0, ‖s • a‖ ≤ b :=
    eventually_le_of_zero (continuous_id.smul continuous_const).norm.continuousAt
      (by simpa using hb)
  have h1 : ∀ᶠ s : ℝ in 𝓝 0, ∀ Y, ‖s • v Y‖ ≤ 1 :=
    eventually_all.2 fun Y => hsmall (v Y) one_pos
  have h2 : ∀ᶠ s : ℝ in 𝓝 0, ∀ x, ‖s • y x‖ ≤ min 1 (D.tests.τ / 32) :=
    eventually_all.2 fun x => hsmall (y x) (lt_min one_pos (by positivity))
  have h3 : ∀ᶠ s : ℝ in 𝓝 0, ∀ x, 0 < nfun P v x (s ^ 2) := by
    refine eventually_all.2 fun x => ?_
    have h := (contDiffAt_nfun P v x 0).continuousAt.tendsto.comp hsq
    rw [nfun_zero P v hP] at h
    exact h.eventually_const_lt one_pos
  have h4 : ∀ᶠ s : ℝ in 𝓝 0, ∀ x, 0 ≤ hfun (nfun P v x) (‖w x‖ ^ 2) (‖y x‖ ^ 2)
      (inner ℝ (w x) (y x)) (s ^ 2) := by
    refine eventually_all.2 fun x => ?_
    have h := (contDiffAt_hfun (n := 0) (contDiffAt_nfun P v x 0) (nfun_zero P v hP x)
      (‖w x‖ ^ 2) (‖y x‖ ^ 2) (inner ℝ (w x) (y x))).continuousAt.tendsto.comp hsq
    have h0 : hfun (nfun P v x) (‖w x‖ ^ 2) (‖y x‖ ^ 2) (inner ℝ (w x) (y x)) 0 = 1 := by
      simp [hfun, cfun_zero]
    rw [h0] at h
    exact h.eventually_const_le one_pos
  have h5 : ∀ᶠ s : ℝ in 𝓝 0, ∀ x, ‖s • (y x + beta P v y x (s ^ 2) • w x)‖ ≤ 1 := by
    refine eventually_all.2 fun x => ?_
    have hb := (contDiffAt_beta P v hP y x 0).continuousAt.tendsto.comp hsq
    have h := ((tendsto_id (α := ℝ) (x := 𝓝 0)).smul
      ((hb.smul_const (w x)).const_add (y x))).norm
    rw [zero_smul, norm_zero] at h
    exact h.eventually_le_const one_pos
  filter_upwards [h1, h2, h3, h4, h5] with s h1 h2 h3 h4 h5
  set γ : g.X → Amb d := fun x => y x + beta P v y x (s ^ 2) • w x with hγ
  have hpath : s • path P v y (s ^ 2) = (s • γ, s • v) := rfl
  -- the coarse field
  let V' : Config g.Y (d + 1) := fun Y => ⟨driftChart (s • v Y), by
    rw [mem_sphere_zero_iff_norm]
    exact norm_driftChart_le (h1 Y)⟩
  let q' : Config g.X (d + 1) := fun x => ⟨driftChart (s • γ x), by
    rw [mem_sphere_zero_iff_norm]
    exact norm_driftChart_le (h5 x)⟩
  -- the predictions
  have hpred (x : g.X) : D.pred V' x =
      hat (nfun P v x (s ^ 2) • pole d + s • transverse d (w x)) := by
    change hat (∑ Y, P x Y • driftChart (s • v Y)) = _
    rw [sum_driftChart]
  have hpred0 (x : g.X) : D.pred (fun _ => Stiff.poleSpin d) x = pole d := by
    change hat (∑ Y, P x Y • pole d) = _
    rw [← Finset.sum_smul, hP, one_smul, hat, norm_pole, inv_one, one_smul]
  set E' := D.localFrame (fun _ => Stiff.poleSpin d) (poleFrame d g.X) V' with hE'
  have hframe (x : g.X) : E' x = fun a => transport (pole d)
      (hat (nfun P v x (s ^ 2) • pole d + s • transverse d (w x))) (transverse d a) := by
    funext a
    rw [hE', ConditionalData.localFrame, hpred0, hpred, poleFrame_eq]
  have hcut (x : g.X) : cutCoord D.trunc D.tests.τ (euclidSite (s • z) x) =
      euclidSite (s • z) x := by
    rw [cutCoord, D.trunc.one, one_smul]
    rw [euclidSite_smul', ← hy, div_le_iff₀ hτ]
    exact (h2 x).trans ((min_le_right _ _).trans_eq (by ring))
  have hq : D.q V' E' (s • z) = fun x => (q' x : Amb (d + 1)) := by
    funext x
    change spinAt (D.pred V' x) (E' x) (cutCoord D.trunc D.tests.τ (euclidSite (s • z) x)) = _
    rw [hcut, hpred, hframe, euclidSite_smul', ← hy]
    exact spin_change (nfun P v x) (w x) (y x) s (h3 x) ((h2 x).trans (min_le_left _ _)) (h4 x)
  -- the potential
  have hW : D.W V' E' (s • z) = D.incoming.U q' + g.Wzero D.φ q' V' +
      (∑ x, Real.log (1 - ‖cutCoord D.trunc D.tests.τ (euclidSite (s • z) x)‖ ^ 2)) /
        (2 * D.b) := by
    unfold ConditionalData.W
    dsimp only
    rw [hq, CompactQuartic.normalizedExtension_coe]
    simp only [hcut]
    rw [show (fun x => euclidSite (s • z) x) = euclidSite (s • z) from rfl,
      add_sub_cancel_right]
  have hpole : D.poleW (s • v) (s • z) = D.W V' E' (s • z) := by
    have h := CompactQuartic.normalizedExtension_coe
      (fun V'' => D.family (fun _ => Stiff.poleSpin d) (poleFrame d g.X) none V'' (s • z)) V'
    exact h
  have henergy : poleEnergy D.incoming.U (s • γ) = D.incoming.U q' :=
    CompactQuartic.normalizedExtension_coe D.incoming.U q'
  have hdisc : driftChartDiscrepancy (g.Q D.φ) (s • γ) (s • v) = g.Wzero D.φ q' V' := by
    unfold driftChartDiscrepancy Grid.Wzero
    rw [Finset.sum_div]
    rfl
  rw [hpath, potential]
  dsimp only
  rw [ConditionalData.poleCore, hpole, hW, henergy, hdisc, add_sub_cancel_right]

/-! ## The two expansions -/

private theorem jet_form {κ : Type*} [Fintype κ] (M : Matrix κ κ ℝ) (hM : Mᵀ = M)
    (k : κ → ℝ → ℝ) (a b c : κ → ℝ) (h : ∀ i, Jet2 (k i) (a i) (b i) (c i)) :
    Jet2 (fun t => 1 / 2 * ∑ i, ∑ j, M i j * (k i t * k j t))
      (1 / 2 * ∑ i, ∑ j, M i j * (a i * a j))
      (∑ i, (∑ j, M i j * a j) * b i)
      ((∑ i, (∑ j, M i j * a j) * c i) + 1 / 2 * ∑ i, ∑ j, M i j * (b i * b j)) := by
  have hsym (i j : κ) : M j i = M i j := by
    conv_rhs => rw [← hM]
    rfl
  have hswap (e : κ → ℝ) : ∑ i, ∑ j, M i j * (e i * a j) = ∑ i, ∑ j, M i j * (a i * e j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [hsym, mul_comm (e j)]
  have hrow (e : κ → ℝ) :
      ∑ i, ∑ j, M i j * (e i * a j) = ∑ i, (∑ j, M i j * a j) * e i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hj := (Jet2.sum Finset.univ fun i _ => Jet2.sum Finset.univ fun j _ =>
    ((h i).mul (h j)).const_mul (M i j)).const_mul (1 / 2)
  have e1 : 1 / 2 * ∑ i, ∑ j, M i j * (a i * b j + b i * a j) =
      ∑ i, (∑ j, M i j * a j) * b i := by
    simp only [mul_add, Finset.sum_add_distrib]
    rw [← hswap b, hrow]
    ring
  have e2 : 1 / 2 * ∑ i, ∑ j, M i j * (a i * c j + b i * b j + c i * a j) =
      (∑ i, (∑ j, M i j * a j) * c i) + 1 / 2 * ∑ i, ∑ j, M i j * (b i * b j) := by
    simp only [mul_add, Finset.sum_add_distrib]
    rw [← hswap c, hrow]
    ring
  rwa [e1, e2] at hj

/-- A scalar form on tangent fields is the sum of the forms of the components. -/
private theorem form_sum {X : Type} [Fintype X] (K : Matrix X X ℝ) (u : X → Amb d) :
    ∑ x, ∑ y, K x y * inner ℝ (u x) (u y) =
      ∑ j, (fun x => u x j) ⬝ᵥ (K *ᵥ fun x => u x j) := by
  have hin (a b : Amb d) : inner ℝ a b = ∑ j, a j * b j := by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun j _ => by simp [mul_comm]
  simp only [hin, dotProduct, Matrix.mulVec, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun j _ => by ring

/-- The quadratic form of the common chart, centred at the prediction. -/
private theorem second_shift {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    (K : Matrix X X ℝ) (Q : Matrix Y X ℝ) (P : Matrix X Y ℝ) (hA : (K + Qᵀ * Q)ᵀ = K + Qᵀ * Q)
    (hAP : (K + Qᵀ * Q) * P = Qᵀ) (v : Y → Amb d) (u : X → Amb d) :
    (∑ x, ∑ y, K x y * inner ℝ (u x) (u y)) + ∑ Y, ‖v Y - ∑ x, Q Y x • u x‖ ^ 2 =
      ((∑ Y, ‖v Y‖ ^ 2) - ∑ j, (fun x => wfield P v x j) ⬝ᵥ
          ((K + Qᵀ * Q) *ᵥ fun x => wfield P v x j)) +
        ∑ j, (fun x => u x j - wfield P v x j) ⬝ᵥ
          ((K + Qᵀ * Q) *ᵥ fun x => u x j - wfield P v x j) := by
  set A := K + Qᵀ * Q with hAdef
  have hcomp (j : Fin d) :
      (fun x => u x j) ⬝ᵥ (K *ᵥ fun x => u x j) +
        ((fun Y => v Y j) - Q *ᵥ fun x => u x j) ⬝ᵥ ((fun Y => v Y j) - Q *ᵥ fun x => u x j) =
      (fun Y => v Y j) ⬝ᵥ (fun Y => v Y j) -
        (fun x => wfield P v x j) ⬝ᵥ (A *ᵥ fun x => wfield P v x j) +
        (fun x => u x j - wfield P v x j) ⬝ᵥ (A *ᵥ fun x => u x j - wfield P v x j) := by
    set a : X → ℝ := fun x => u x j with ha
    set b : Y → ℝ := fun Y => v Y j with hb
    have hwv : (fun x => wfield P v x j) = P *ᵥ b := by
      funext x
      simp [wfield, Matrix.mulVec, dotProduct, hb]
    have hsub : (fun x => u x j - wfield P v x j) = a - P *ᵥ b := by
      rw [← hwv]
      rfl
    have hAw : A *ᵥ (P *ᵥ b) = Qᵀ *ᵥ b := by
      rw [Matrix.mulVec_mulVec, hAP]
    have hQt (e : X → ℝ) : e ⬝ᵥ (Qᵀ *ᵥ b) = (Q *ᵥ e) ⬝ᵥ b := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    have hswap : (P *ᵥ b) ⬝ᵥ (A *ᵥ a) = a ⬝ᵥ (Qᵀ *ᵥ b) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA, hAw, dotProduct_comm]
    have haA : a ⬝ᵥ (A *ᵥ a) = a ⬝ᵥ (K *ᵥ a) + (Q *ᵥ a) ⬝ᵥ (Q *ᵥ a) := by
      rw [hAdef, Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec a Qᵀ, Matrix.vecMul_transpose]
    rw [hwv, hsub, Matrix.mulVec_sub, hAw]
    simp only [sub_dotProduct, dotProduct_sub]
    rw [hswap, haA, hQt a, dotProduct_comm b (Q *ᵥ a)]
    ring
  have hin (a b : Amb d) : inner ℝ a b = ∑ j, a j * b j := by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun j _ => by simp [mul_comm]
  have hK := form_sum K u
  have hsqn (a : Amb d) : ‖a‖ ^ 2 = ∑ j, a j * a j := by
    rw [← real_inner_self_eq_norm_sq, hin]
  have hQ : ∑ Y, ‖v Y - ∑ x, Q Y x • u x‖ ^ 2 =
      ∑ j, ((fun Y => v Y j) - Q *ᵥ fun x => u x j) ⬝ᵥ
        ((fun Y => v Y j) - Q *ᵥ fun x => u x j) := by
    simp only [hsqn, dotProduct]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun Y _ => ?_
    simp [Matrix.mulVec, dotProduct]
  have hv : ∑ Y, ‖v Y‖ ^ 2 = ∑ j, (fun Y => v Y j) ⬝ᵥ (fun Y => v Y j) := by
    simp only [hsqn, dotProduct]
    rw [Finset.sum_comm]
  rw [hK, hQ, hv, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => hcomp j

private theorem block_form {X : Type} [Fintype X] [DecidableEq X] (A : Matrix X X ℝ)
    (e : X × Fin d → ℝ) :
    ∑ c, ∑ c', block d A c c' * (e c * e c') =
      ∑ j, (fun x => e (x, j)) ⬝ᵥ (A *ᵥ fun x => e (x, j)) := by
  have h (c : X × Fin d) : ∑ c', block d A c c' * (e c * e c') =
      e c * ∑ x, A c.1 x * e (x, c.2) := by
    rw [← block_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c' _ => by ring
  simp only [h]
  rw [Fintype.sum_prod_type_right]
  rfl

/-- The expansion of both charts. -/
private theorem identity (hτ : 0 < D.tests.τ)
    (hU : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension D.incoming.U)
      (ambientChart (chart D.tests.τ)))
    (hrot : ∀ a : Amb (d + 1) ≃ₗᵢ[ℝ] Amb (d + 1), ∀ q ∈ chart D.tests.τ,
      D.incoming.U (rotConfig a q) = D.incoming.U q)
    (hK : IsScalarHessian D.incoming.U D.incoming.K)
    (hQ : ∀ Y, ∑ x, g.Q D.φ Y x = 1)
    (hsym : (g.A D.φ D.incoming.K)ᵀ = g.A D.φ D.incoming.K)
    (hpos : ∀ f : g.X → ℝ, f ≠ 0 → 0 < f ⬝ᵥ (g.A D.φ D.incoming.K *ᵥ f))
    (hAP : g.A D.φ D.incoming.K * g.P D.φ D.incoming.K = (g.Q D.φ)ᵀ)
    (hP : ∀ x, ∑ Y, g.P D.φ D.incoming.K x Y = 1) :
    (∀ v z, D.coreTerm 2 v z =
      (∑ x, ∑ y, g.A D.φ D.incoming.K x y * inner ℝ (euclidSite z x) (euclidSite z y))/2 +
        (∑ Y, ∑ Z, GridSchur g D.φ D.incoming.K Y Z * inner ℝ (v Y) (v Z))/2) ∧
    (∀ v z, D.coreTerm 1 v z = 0 ∧ D.coreTerm 3 v z = 0 ∧ D.coreTerm 5 v z = 0) ∧
    ∀ v, gaussianTerms D.covariance (D.actionTerms v) =
      driftGaussianTerms (g.Q D.φ) D.tensors (g.C D.φ D.incoming.K) v := by
  set A := g.A D.φ D.incoming.K with hAdef
  set P := g.P D.φ D.incoming.K with hPdef
  set Q := g.Q D.φ with hQdef
  set H := potential D.incoming.U Q (d := d) with hHdef
  have hH (n : ℕ) : ContDiffAt ℝ n H 0 := contDiffAt_potential hτ hU hQ n
  have hAsym : (block d A)ᵀ = block d A := by
    ext c c'
    have h : A c'.1 c.1 = A c.1 c'.1 := by
      conv_rhs => rw [← hsym]
      rfl
    rw [Matrix.transpose_apply, block_apply, block_apply, h]
    simp only [eq_comm]
  -- the expansion for one coarse field
  have main (v : g.Y → Amb d) : ∃ (g₁ g₂ : g.X → ℝ)
      (P₄ P₆ : MvPolynomial (g.X × Fin d) ℝ),
      (∀ z, D.coreTerm 1 v z = 0 ∧ D.coreTerm 3 v z = 0 ∧ D.coreTerm 5 v z = 0) ∧
      (∀ z, D.coreTerm 2 v z =
        ((∑ Y, ‖v Y‖ ^ 2) - ∑ j, (fun x => wfield P v x j) ⬝ᵥ
            (A *ᵥ fun x => wfield P v x j)) / 2 +
          1 / 2 * ∑ c, ∑ c', block d A c c' * (z c * z c')) ∧
      (∀ z, D.actionTerms v z =
        (eval z (movingTwo (fun x j => wfield P v x j) g₁ A P₄),
          eval z (movingFour (fun x j => wfield P v x j) g₁ g₂ A P₄ P₆))) ∧
      ∀ z : g.X × Fin d → ℝ, driftActionTerms Q D.tensors
          (fun x => wfield P v x + WithLp.toLp 2 (fun a => z (x, a))) v =
        (eval z (commonTwo (fun x j => wfield P v x j) P₄),
          eval z (commonFour (fun x j => wfield P v x j) P₆)) := by
    set w : g.X → Fin d → ℝ := fun x j => wfield P v x j with hw
    set g₁ : g.X → ℝ := fun x => deriv (gfun (nfun P v x) (‖wfield P v x‖ ^ 2)) 0 with hg₁
    set g₂ : g.X → ℝ := fun x =>
      iteratedDeriv 2 (gfun (nfun P v x) (‖wfield P v x‖ ^ 2)) 0 / 2 with hg₂
    -- the two polynomials of the common chart
    set e : g.X × Fin d → (g.X → Amb d) × (g.Y → Amb d) := fun c =>
      (Pi.single c.1 (EuclideanSpace.single c.2 1), 0) with he
    set x₀ : (g.X → Amb d) × (g.Y → Amb d) := (wfield P v, v) with hx₀
    have hpoint (z : g.X × Fin d → ℝ) : x₀ + ∑ c, z c • e c =
        (fun x => wfield P v x + WithLp.toLp 2 (fun a => z (x, a)), v) := by
      refine Prod.ext (funext fun x => ?_) ?_
      · rw [Prod.fst_add, Prod.fst_sum, Pi.add_apply, Finset.sum_apply]
        refine congrArg (wfield P v x + ·) ?_
        ext j
        simp only [he, Prod.smul_fst, Pi.smul_apply, WithLp.ofLp_sum, WithLp.ofLp_smul,
          Finset.sum_apply]
        rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
        · simp [Pi.single_eq_same, PiLp.single_apply]
        · intro x' _ hx'
          simp [Pi.single_eq_of_ne (Ne.symm hx')]
        · exact fun h => absurd (Finset.mem_univ x) h
      · rw [Prod.snd_add, Prod.snd_sum]
        simp [he, hx₀]
    have hpoly (m : ℕ) : ∃ p : MvPolynomial (g.X × Fin d) ℝ, ∀ z : g.X × Fin d → ℝ,
        eval z p = iteratedFDeriv ℝ m H 0
          (fun _ => (fun x => wfield P v x + WithLp.toLp 2 (fun a => z (x, a)), v)) / m ! := by
      obtain ⟨p, hp⟩ := multilinear_polynomial (iteratedFDeriv ℝ m H 0) x₀ e
      refine ⟨C (m ! : ℝ)⁻¹ * p, fun z => ?_⟩
      rw [map_mul, eval_C, hp, hpoint, inv_mul_eq_div]
    obtain ⟨P₄, hP₄⟩ := hpoly 4
    obtain ⟨P₆, hP₆⟩ := hpoly 6
    set c₀ : ℝ := ((∑ Y, ‖v Y‖ ^ 2) - ∑ j, (fun x => wfield P v x j) ⬝ᵥ
      (A *ᵥ fun x => wfield P v x j)) / 2 with hc₀
    -- the expansion at one fine field
    have key (z : g.X × Fin d → ℝ) :
        (D.coreTerm 1 v z = 0 ∧ D.coreTerm 3 v z = 0 ∧ D.coreTerm 5 v z = 0) ∧
        D.coreTerm 2 v z = c₀ + 1 / 2 * ∑ c, ∑ c', block d A c c' * (z c * z c') ∧
        D.coreTerm 4 v z = (∑ c, (∑ c', block d A c c' * z c') * eval z (phi w g₁ c)) +
          eval z P₄ ∧
        D.coreTerm 6 v z = ((∑ c, (∑ c', block d A c c' * z c') * eval z (psi w g₁ g₂ c)) +
            1 / 2 * ∑ c, ∑ c', block d A c c' *
              (eval z (phi w g₁ c) * eval z (phi w g₁ c'))) +
          (∑ c, eval z (pderiv c P₄) * eval z (phi w g₁ c)) + eval z P₆ := by
      set y : g.X → Amb d := euclidSite z with hy
      set k : g.X × Fin d → ℝ → ℝ := fun c t => z c + (beta P v y c.1 t - 1) * w c.1 c.2 with hk
      have hjk (c : g.X × Fin d) :
          Jet2 (k c) (z c) (eval z (phi w g₁ c)) (eval z (psi w g₁ g₂ c)) := by
        have hb := jet_beta (contDiffAt_nfun P v c.1 3) (nfun_zero P v hP c.1)
          (‖wfield P v c.1‖ ^ 2) (‖y c.1‖ ^ 2) (inner ℝ (wfield P v c.1) (y c.1))
        have hr : ‖y c.1‖ ^ 2 = ∑ j, z (c.1, j) ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq]
          rfl
        have hq : ‖wfield P v c.1‖ ^ 2 = qnum w c.1 := by
          rw [EuclideanSpace.real_norm_sq_eq]
          rfl
        have hp : inner ℝ (wfield P v c.1) (y c.1) = ∑ j, w c.1 j * z (c.1, j) := by
          rw [PiLp.inner_apply]
          exact Finset.sum_congr rfl fun j _ => by
            simp [hy, hw, euclidSite, mul_comm]
        have h := (Jet2.const (z c)).add
          ((hb.sub (Jet2.const 1)).mul (Jet2.const (w c.1 c.2)))
        have h' : Jet2 (k c) (z c + (1 - 1) * w c.1 c.2) _ _ := h
        have e0 : z c + (1 - 1) * w c.1 c.2 = z c := by ring
        rw [e0] at h'
        convert h' using 1
        · simp only [phi, map_mul, map_sub, map_add, eval_C, eval_rpoly, eval_ppoly, ← hr, ← hp,
            hg₁]
          ring
        · simp only [psi, map_mul, map_sub, map_add, map_pow, eval_C, eval_rpoly, eval_ppoly,
            ← hr, ← hp, ← hq, hg₁, hg₂]
          ring
      have hpt (t : ℝ) : path P v y t =
          (fun x => wfield P v x + WithLp.toLp 2 (fun a => k (x, a) t), v) := by
        refine Prod.ext (funext fun x => ?_) rfl
        ext j
        simp only [path, hk, hy, hw, euclidSite, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      have h2nd (t : ℝ) : iteratedFDeriv ℝ 2 H 0 (fun _ => path P v y t) / 2 ! =
          c₀ + 1 / 2 * ∑ c, ∑ c', block d A c c' * (k c t * k c' t) := by
        have hsh := second_shift D.incoming.K Q P hsym hAP v (path P v y t).1
        have hdiff : (fun c : g.X × Fin d =>
            (path P v y t).1 c.1 c.2 - wfield P v c.1 c.2) = fun c => k c t := by
          funext c
          rw [hpt]
          simp
        rw [hHdef, potential_second hτ hU hQ hK, show (path P v y t).2 = v from rfl, hsh,
          block_form, hc₀]
        have h' (j : Fin d) : (fun x => (path P v y t).1 x j - wfield P v x j) =
            fun x => k (x, j) t := funext fun x => congrFun hdiff (x, j)
        simp only [h', Nat.factorial_two, Nat.cast_ofNat]
        rw [show D.incoming.K + Qᵀ * Q = A from rfl]
        ring
      have h4th (t : ℝ) : iteratedFDeriv ℝ 4 H 0 (fun _ => path P v y t) / 4 ! =
          eval (fun c => k c t) P₄ := by
        rw [hP₄, hpt]
      have h6th (t : ℝ) : iteratedFDeriv ℝ 6 H 0 (fun _ => path P v y t) / 6 ! =
          eval (fun c => k c t) P₆ := by
        rw [hP₆, hpt]
      obtain ⟨e4, j4⟩ := Jet2.polynomial k _ _ _ hjk P₄
      obtain ⟨e6, j6⟩ := Jet2.polynomial k _ _ _ hjk P₆
      have jq := (Jet2.const c₀).add (jet_form (block d A) hAsym k _ _ _ hjk)
      have jall := (jq.add (Jet2.id.mul j4)).add ((Jet2.id.mul Jet2.id).mul j6)
      have jh : Jet2 (fun t => iteratedFDeriv ℝ 2 H 0 (fun _ => path P v y t) / 2 ! +
            t * (iteratedFDeriv ℝ 4 H 0 (fun _ => path P v y t) / 4 !) +
            t ^ 2 * (iteratedFDeriv ℝ 6 H 0 (fun _ => path P v y t) / 6 !))
          (c₀ + 1 / 2 * ∑ c, ∑ c', block d A c c' * (z c * z c'))
          ((∑ c, (∑ c', block d A c c' * z c') * eval z (phi w g₁ c)) + eval z P₄)
          (((∑ c, (∑ c', block d A c c' * z c') * eval z (psi w g₁ g₂ c)) +
              1 / 2 * ∑ c, ∑ c', block d A c c' *
                (eval z (phi w g₁ c) * eval z (phi w g₁ c'))) +
            (∑ c, eval z (pderiv c P₄) * eval z (phi w g₁ c)) + eval z P₆) := by
        have hfun := jall.congr (l := fun t =>
            iteratedFDeriv ℝ 2 H 0 (fun _ => path P v y t) / 2 ! +
              t * (iteratedFDeriv ℝ 4 H 0 (fun _ => path P v y t) / 4 !) +
              t ^ 2 * (iteratedFDeriv ℝ 6 H 0 (fun _ => path P v y t) / 6 !))
          fun t => by rw [h2nd, h4th, h6th, sq]
        convert hfun using 1 <;> ring
      have heven := potential_even (d := d) (Q := Q) hτ hrot
      have h := even_expansion (hH 7) heven (contDiffAt_path P v hP y _) jh
        (f := fun s => D.poleCore (s • v) (s • z)) (poleCore_eq D hτ hP v z)
      have hcore (m : ℕ) : D.coreTerm m v z =
          iteratedDeriv m (fun s : ℝ => D.poleCore (s • v) (s • z)) 0 / m ! := by
        rw [ConditionalData.coreTerm, iteratedDeriv_eq_iteratedFDeriv]
      obtain ⟨⟨o1, o3, o5⟩, v2, v4, v6⟩ := h
      refine ⟨⟨?_, ?_, ?_⟩, (hcore 2).trans v2, (hcore 4).trans v4, (hcore 6).trans v6⟩
      · rw [hcore, o1, zero_div]
      · rw [hcore, o3, zero_div]
      · rw [hcore, o5, zero_div]
    have hr (z : g.X × Fin d → ℝ) (x : g.X) : ‖euclidSite z x‖ ^ 2 = eval z (rpoly x) := by
      rw [eval_rpoly, EuclideanSpace.real_norm_sq_eq]
      rfl
    refine ⟨g₁, g₂, P₄, P₆, fun z => (key z).1, fun z => (key z).2.1, fun z => ?_, fun z => ?_⟩
    · obtain ⟨-, -, k4, k6⟩ := key z
      have hr4 (x : g.X) : ‖euclidSite z x‖ ^ 4 = eval z (rpoly x) ^ 2 := by
        rw [← hr, ← pow_mul]
      have hlin (c : g.X × Fin d) :
          eval z (linForm (block d A) c) = ∑ c', block d A c c' * z c' := eval_linForm _ _ _
      unfold ConditionalData.actionTerms
      refine Prod.ext ?_ ?_
      · dsimp only
        rw [k4]
        simp only [movingTwo, map_add, map_sub, map_sum, map_mul, eval_C, hlin, hr,
          ← Finset.mul_sum]
        ring
      · dsimp only
        rw [k6]
        have hsw : ∑ i, ∑ c, block d A c i * eval z (phi w g₁ c) * eval z (phi w g₁ i) =
            ∑ c, ∑ c', block d A c c' * (eval z (phi w g₁ c) * eval z (phi w g₁ c')) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ => by ring
        simp only [movingFour, map_add, map_sub, map_sum, map_mul, map_pow, eval_C, hlin, hr4,
          hsw, ← Finset.mul_sum]
        ring
    · set u : g.X → Amb d := fun x => wfield P v x + WithLp.toLp 2 (fun a => z (x, a)) with hu
      have hu2 (x : g.X) : ‖u x‖ ^ 2 = eval z (upoly w x) := by
        rw [eval_upoly, EuclideanSpace.real_norm_sq_eq]
        rfl
      have hu4 (x : g.X) : ‖u x‖ ^ 4 = eval z (upoly w x) ^ 2 := by
        rw [← hu2, ← pow_mul]
      have hterm (m : ℕ) : DriftTensor.diag (poleJet D.incoming.U : DriftTensor d g.X m) u /
            m ! + driftChartTerm m Q u v = iteratedFDeriv ℝ m H 0 (fun _ => (u, v)) / m ! := by
        have hm : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
        rw [diag_poleJet, hHdef, potential_iterated hτ hU hQ, add_div,
          mul_div_cancel_right₀ _ hm]
      have h24 : ((4 ! : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
      have h720 : ((6 ! : ℕ) : ℝ) = 720 := by norm_num [Nat.factorial]
      have t4 := hterm 4
      have t6 := hterm 6
      rw [h24] at t4
      rw [h720] at t6
      have e4 : eval z P₄ = iteratedFDeriv ℝ 4 H 0 (fun _ => (u, v)) / 24 := by
        rw [hP₄, h24]
      have e6 : eval z P₆ = iteratedFDeriv ℝ 6 H 0 (fun _ => (u, v)) / 720 := by
        rw [hP₆, h720]
      unfold driftActionTerms ConditionalData.tensors
      dsimp only
      refine Prod.ext ?_ ?_
      · dsimp only
        rw [t4, ← e4]
        simp only [commonTwo, map_sub, map_sum, map_mul, eval_C, hu2, ← Finset.mul_sum]
        ring
      · dsimp only
        rw [t6, ← e6]
        simp only [commonFour, map_sub, map_sum, map_mul, map_pow, eval_C, hu4,
          ← Finset.mul_sum]
        ring
  refine ⟨fun v z => ?_, fun v z => ?_, fun v => ?_⟩
  · obtain ⟨-, -, -, -, -, h2, -, -⟩ := main v
    have hz : ∑ c, ∑ c', block d A c c' * (z c * z c') =
        ∑ x, ∑ y, A x y * inner ℝ (euclidSite z x) (euclidSite z y) := by
      rw [block_form, form_sum]
      rfl
    have hv : (∑ Y, ‖v Y‖ ^ 2) - ∑ j, (fun x => wfield P v x j) ⬝ᵥ
          (A *ᵥ fun x => wfield P v x j) =
        ∑ Y, ∑ Z, GridSchur g D.φ D.incoming.K Y Z * inner ℝ (v Y) (v Z) := by
      have hcomp (j : Fin d) : (fun x => wfield P v x j) ⬝ᵥ (A *ᵥ fun x => wfield P v x j) =
          (fun Y => v Y j) ⬝ᵥ ((Q * P) *ᵥ fun Y => v Y j) := by
        have hwv : (fun x => wfield P v x j) = P *ᵥ fun Y => v Y j := by
          funext x
          simp [wfield, Matrix.mulVec, dotProduct]
        rw [hwv, Matrix.mulVec_mulVec, hAP, Matrix.dotProduct_mulVec (P *ᵥ fun Y => v Y j),
          Matrix.vecMul_transpose, Matrix.mulVec_mulVec, dotProduct_comm]
      have hin (a b : Amb d) : inner ℝ a b = ∑ j, a j * b j := by
        rw [PiLp.inner_apply]
        exact Finset.sum_congr rfl fun j _ => by simp [mul_comm]
      have hS : GridSchur g D.φ D.incoming.K = 1 - Q * P := rfl
      have hright : ∑ Y, ∑ Z, GridSchur g D.φ D.incoming.K Y Z * inner ℝ (v Y) (v Z) =
          ∑ j, (fun Y => v Y j) ⬝ᵥ ((1 - Q * P) *ᵥ fun Y => v Y j) := by
        simp only [hS, hin, dotProduct, Matrix.mulVec, Finset.mul_sum]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun Y _ => ?_
        conv_rhs => rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun Z _ => Finset.sum_congr rfl fun j _ => by ring
      have hleft : ∑ Y, ‖v Y‖ ^ 2 = ∑ j, (fun Y => v Y j) ⬝ᵥ (fun Y => v Y j) := by
        simp only [← real_inner_self_eq_norm_sq, hin, dotProduct]
        rw [Finset.sum_comm]
      rw [hright, hleft, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hcomp, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
    rw [h2, hz, hv]
    ring
  · obtain ⟨-, -, -, -, h1, -⟩ := main v
    exact h1 z
  · obtain ⟨g₁, g₂, P₄, P₆, -, -, hact, hcom⟩ := main v
    obtain ⟨hAS, hS, -⟩ := block_inverse (d := d) hsym hpos
    have hcov : D.covariance = block d A⁻¹ := by
      ext a b
      rw [block_apply]
      rfl
    change gaussianTerms D.covariance (D.actionTerms v) =
      gaussianTerms D.covariance (fun z => driftActionTerms Q D.tensors
        (fun x => wfield P v x + WithLp.toLp 2 (fun a => z (x, a))) v)
    rw [hcov]
    exact gaussianTerms_change hS hAS _ _ _ _ _ _ (movingTwo_eq _ g₁ A P₄)
      (movingFour_eq _ g₁ g₂ A P₄ P₆) _ _ hact hcom

/-! ## The statement -/

/-- The conclusion of `RegularChartIdentity.Stmt` when the rows of `Q` have sum one. -/
theorem of_rowSum : ∀ d : ℕ, 2 ≤ d → ∀ g : Grid, ∀ D : ConditionalData g d,
    ∀ (c B a csp M' p Cc ac Ch ch vh : ℝ) (M Ader : ℕ → ℝ) (j : ℕ), 0 < c →
    D.Input c B a csp M' p Cc ac Ch ch vh M Ader j →
    (∀ Y, ∑ x, g.Q D.φ Y x = 1) →
    (∀ v z, D.coreTerm 2 v z =
      (∑ x, ∑ y, g.A D.φ D.incoming.K x y * inner ℝ (euclidSite z x) (euclidSite z y))/2 +
        (∑ Y, ∑ Z, GridSchur g D.φ D.incoming.K Y Z * inner ℝ (v Y) (v Z))/2) ∧
    (∀ v z, D.coreTerm 1 v z = 0 ∧ D.coreTerm 3 v z = 0 ∧ D.coreTerm 5 v z = 0) ∧
    ∀ v, gaussianTerms D.covariance (D.actionTerms v) =
      driftGaussianTerms (g.Q D.φ) D.tensors (g.C D.φ D.incoming.K) v := by
  intro d _ g D c B a csp M' p Cc ac Ch ch vh M Ader j hc hin hQ
  obtain ⟨hg, -, htests, hprec, -, hreg, -⟩ := hin
  obtain ⟨hsym, hlow, -, hAP, hP, -⟩ := hprec
  obtain ⟨hU, hrot, hK, -⟩ := hreg
  refine identity D htests.2.2.2.2.1 hU hrot hK hQ hsym (fun f hf => ?_) hAP hP
  have hL : (0 : ℝ) < (g.L : ℝ) := by
    have : 2 ≤ g.L := hg.2.1
    exact_mod_cast (by omega : 0 < g.L)
  have hsum : 0 < ∑ x, f x ^ 2 := by
    obtain ⟨x, hx⟩ := Function.ne_iff.1 hf
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨x, Finset.mem_univ _, sq_pos_of_ne_zero hx⟩
  have h : f ⬝ᵥ (g.A D.φ D.incoming.K *ᵥ f) = quadratic (g.A D.φ D.incoming.K) f := by
    simp only [quadratic, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
  rw [h]
  exact (mul_pos (div_pos hc (pow_pos hL 2)) hsum).trans_le (hlow f)

/-- `RegularChartIdentity.Stmt` for block sides of at least ten. -/
theorem of_ten_le : ∀ d : ℕ, 2 ≤ d → ∀ g : Grid, 10 ≤ g.L → ∀ D : ConditionalData g d,
    ∀ (c B a csp M' p Cc ac Ch ch vh : ℝ) (M Ader : ℕ → ℝ) (j : ℕ), 0 < c →
    D.Input c B a csp M' p Cc ac Ch ch vh M Ader j →
    (∀ v z, D.coreTerm 2 v z =
      (∑ x, ∑ y, g.A D.φ D.incoming.K x y * inner ℝ (euclidSite z x) (euclidSite z y))/2 +
        (∑ Y, ∑ Z, GridSchur g D.φ D.incoming.K Y Z * inner ℝ (v Y) (v Z))/2) ∧
    (∀ v z, D.coreTerm 1 v z = 0 ∧ D.coreTerm 3 v z = 0 ∧ D.coreTerm 5 v z = 0) ∧
    ∀ v, gaussianTerms D.covariance (D.actionTerms v) =
      driftGaussianTerms (g.Q D.φ) D.tensors (g.C D.φ D.incoming.K) v := by
  intro d hd g hL D c B a csp M' p Cc ac Ch ch vh M Ader j hc hin
  exact of_rowSum d hd g D c B a csp M' p Cc ac Ch ch vh M Ader j hc hin
    fun Y => CompactGridFacts.Q_sum hin.2.1 hin.1 hL Y

/-- The quadratic and odd terms of the regular chart and the Gaussian terms at the pole. -/
theorem proof : RegularChartIdentity.Stmt := fun d hd g D c B a csp M' p Cc ac Ch ch vh M Ader j hc hL =>
  of_ten_le d hd g hL D c B a csp M' p Cc ac Ch ch vh M Ader j hc

end SigmaModel.RegularChartIdentity
