module

public import YMFlow.M456.Statements.Local
public import YMFlow.M456.Proofs.MovingMoments.Tree
public import YMFlow.M456.Proofs.MovingMoments.Smooth
public import YMFlow.M456.Proofs.MovingMoments.Prob
public import YMFlow.Lib.Haar.Haar05

/-!
# l.movingmoments: derivatives along the field `𝖵` (13:268-279, 13:291)

For a smooth function the derivative along a vector is the pairing with the gradient; along `c F` with
the field `F` of a field `f` of `ℤ⁴` supported in `Y_r` it is `c Σ_{e ∈ Y_r} ⟨∂_{z+e}Φ, f_e⟩`. The
rooted variables `Z^{q,a} = ⟨Z_{z+q}, u_a⟩` are smooth and invariant under the gauge transformations with
`g(z) = 1` (x.sixth). For a divergence `g` of `𝖵` and such a function `Φ`,
`E[Φ g] = E[∂_{cF}Φ(U^♮)]` (13:291, the integration by parts).
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace YMFlow.M456.Proofs.MovingMoments

open YMFlow YMFlow.M456 YMFlow.Lib.Haar

variable {N : ℕ} {L : ℕ+}

/-- For smooth `F`, the derivative along `v` is the pairing with the gradient (02:106). -/
theorem vDeriv_eq_gradPair {ι : Type} [Fintype ι] [DecidableEq ι] {F : (ι → SU N) → ℝ}
    (hF : HS.IsSmooth F) (U : ι → SU N) (v : ι → Lie N) : HS.vDeriv F U v = HS.gradPair F U v := by
  rw [vDeriv_eq_sum hF, gradPair_eq hF]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

/-- The derivative along `c F`, `F = torusF z r f`. -/
theorem vDeriv_torusF {F : Field (Torus L) (SU N) → ℝ} (hF : HS.IsSmooth F) (U : Field (Torus L) (SU N))
    (c : ℝ) (z : Pt (Torus L)) (r : ℕ) (f : Field ℤ (Lie N)) :
    HS.vDeriv F U (c • torusF z r f) =
      c * ∑ e ∈ YMFlow.Lib.Misc.boxLinks r, inner ℝ (lieGrad F U (linkAt z e)) (f e) := by
  rw [vDeriv_smul_dir hF, vDeriv_eq_gradPair hF, HS.gradPair, sum_inner_torusF]
  rfl

/-- The rooted variable `⟨Z_{z+q}, u_a⟩` (e.rooted, 13:198-201). -/
def Zq (α : ℝ) (z : Pt (Torus L)) (r : ℕ) (q : Plaq ℤ) (a : LieIdx N) (U : Field (Torus L) (SU N)) : ℝ :=
  inner ℝ (rootedPlaq α z r U (plaqAt z q)) (lieBasis N a)

theorem isSmooth_Zq (α : ℝ) (z : Pt (Torus L)) (r : ℕ) (q : Plaq ℤ) (a : LieIdx N) :
    HS.IsSmooth (Zq α z r q a) :=
  isSmooth_rootedPlaq α z r (plaqAt z q) (lieBasis N a)

theorem Zq_eq (α : ℝ) (z : Pt (Torus L)) (r : ℕ) (q : Plaq ℤ) (a : LieIdx N) (U : Field (Torus L) (SU N)) :
    Zq α z r q a U = Real.sqrt α * Fpxi z r (plaqAt z q) (lieBasis N a) U :=
  inner_rootedPlaq α z r U (plaqAt z q) (lieBasis N a)

/-- x.sixth (13:203): `Z_p` does not change under a gauge transformation with `g(z) = 1`. -/
theorem Zq_gauge (hT : Sixth.TreeClaims N) {z : Pt (Torus L)} {r : ℕ} (hr : 1 ≤ r)
    (hL : 4 * r < (L : ℕ)) {q : Plaq ℤ} (hq : PlaqWithin (InCube 0 r) q) (α : ℝ) (a : LieIdx N)
    (g : Gauge (Torus L) N) (hg : g z = 1) (U : Field (Torus L) (SU N)) :
    Zq α z r q a (gaugeAct g U) = Zq α z r q a U := by
  unfold Zq
  rw [(hT.1 L z r hr hL).2.1 α g U q hq, hg, YMFlow.Lib.SUChart.adSU_one]

/-- `Z^{q,a}(U^♮) = Z^{q,a}(U)`. -/
theorem Zq_rooted (hT : Sixth.TreeClaims N) {z : Pt (Torus L)} {r : ℕ} (hr : 1 ≤ r)
    (hL : 4 * r < (L : ℕ)) {q : Plaq ℤ} (hq : PlaqWithin (InCube 0 r) q) (α : ℝ) (a : LieIdx N)
    (U : Field (Torus L) (SU N)) : Zq α z r q a (rootedField z r U) = Zq α z r q a U :=
  Zq_gauge hT hr hL hq α a _ (YMFlow.Lib.Graphs.treeGauge_root z r U) U

/-- The integration by parts (13:291): for a divergence `g` of `𝖵` and a smooth `Φ` invariant under the
gauge transformations with `g(z) = 1`, `E[Φ g] = E[∂_{cF}Φ(U^♮)]`. -/
theorem integral_mul_div {μ : Measure (Field (Torus L) (SU N))} {c : ℝ} {z : Pt (Torus L)} {r : ℕ}
    {F : Field (Torus L) (Lie N)} {g : Field (Torus L) (SU N) → ℝ}
    (hdiv : HS.IsDivergence μ (Vf c z r F) g) {Φ : Field (Torus L) (SU N) → ℝ} (hΦs : HS.IsSmooth Φ)
    (hΦ : ∀ g' : Gauge (Torus L) N, g' z = 1 → ∀ W, Φ (gaugeAct g' W) = Φ W) :
    ∫ U, Φ U * g U ∂μ = ∫ U, HS.vDeriv Φ (rootedField z r U) (c • F) ∂μ := by
  rw [← hdiv.2.2 Φ hΦs]
  congr 1
  funext U
  rw [← vDeriv_eq_gradPair hΦs, vDeriv_Vf hΦ]

/-- `W(U) = Σ_{e ∈ Y_r} ⟨∂_{z+e}F_{q,a}(U^♮), f_e⟩`, the derivative of `F_{q,a}` along `F`. -/
def Wq (z : Pt (Torus L)) (r : ℕ) (q : Plaq ℤ) (a : LieIdx N) (f : Field ℤ (Lie N))
    (U : Field (Torus L) (SU N)) : ℝ :=
  ∑ e ∈ YMFlow.Lib.Misc.boxLinks r, inner ℝ (lieGrad (Fpxi z r (plaqAt z q) (lieBasis N a)) (rootedField z r U) (linkAt z e))
    (f e)

/-- The derivative of `Z^{q,a}` along `α^{-1/2}F` at `U^♮` is `W`. -/
theorem vDeriv_Zq {α : ℝ} (hα : 0 < α) (z : Pt (Torus L)) (r : ℕ) (q : Plaq ℤ) (a : LieIdx N)
    (f : Field ℤ (Lie N)) (U : Field (Torus L) (SU N)) :
    HS.vDeriv (Zq α z r q a) (rootedField z r U) ((Real.sqrt α)⁻¹ • torusF z r f) = Wq z r q a f U := by
  have e : Zq α z r q a = fun W => Real.sqrt α * Fpxi z r (plaqAt z q) (lieBasis N a) W :=
    funext (Zq_eq α z r q a)
  rw [e, vDeriv_const_mul (isSmooth_Fpxi _ _ _ _), vDeriv_torusF (isSmooth_Fpxi _ _ _ _), ← mul_assoc,
    mul_inv_cancel₀ (Real.sqrt_pos.mpr hα).ne', one_mul]
  rfl

end YMFlow.M456.Proofs.MovingMoments
