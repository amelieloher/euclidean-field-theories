module

public import YMFlow.M456.Proofs.QuadTransfer.Moments
import YMFlow.Lib.Misc.XR2

/-!
# l.quadtransfer: the mixed Gram matrix of `F_{p,u_a}` and `c_x`

A generic comparison of Gram sums `Σ_c R_cG R_cG'` with their flat values (`abs_gramGen_sub_le`), and its case
`Γ'(a,x) = Σ_c R_cF_{p,u_a} R_cc_x`: the same at `U` and `U^♮`, and close to `Γ'₀(a,x) = δ_{a,b}Σ_e f_p(e)w_x(e)` in
`L³` (`lpLe_mgram_sub`).
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace YMFlow.M456.Proofs.QuadTransfer

open YMFlow.Lib.Misc (boxLinks mem_boxLinks)

open YMFlow YMFlow.Lib.Haar

variable {N : ℕ}

/-- **A generic Gram comparison.** -/
theorem abs_gramGen_sub_le {L : ℕ+} {R : ℕ} (hL : 2 * R < (L : ℕ)) {G G' : Field (Torus L) (SU N) → ℝ}
    (V : Field (Torus L) (SU N)) (hG0 : ∀ c : HS.VecIdx (Link (Torus L)) N, c.1 ∉ boxT L R → vD G c V = 0)
    {w w' : Link ℤ → LieIdx N → ℝ} {ε ε' : Link ℤ → ℝ} {B B' : ℝ} (hB : 0 ≤ B) (hB' : 0 ≤ B')
    (hw : ∀ e a, |vD G (projLink L e, a) V - w e a| ≤ ε e)
    (hw' : ∀ e a, |vD G' (projLink L e, a) V - w' e a| ≤ ε' e)
    (hwB : ∀ e a, |w e a| ≤ B) (hG'B : ∀ c, |vD G' c V| ≤ B') :
    |∑ c, vD G c V * vD G' c V - ∑ e ∈ boxLinks R, ∑ a, w e a * w' e a| ≤
      ∑ e ∈ boxLinks R, (Fintype.card (LieIdx N) : ℝ) * (B' * ε e + B * ε' e) := by
  rw [sum_torus_box hL _ fun c hc => by rw [hG0 c hc, zero_mul], ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hpt : ∀ a : LieIdx N, |vD G (projLink L e, a) V * vD G' (projLink L e, a) V - w e a * w' e a| ≤
      B' * ε e + B * ε' e := by
    intro a
    have e1 : vD G (projLink L e, a) V * vD G' (projLink L e, a) V - w e a * w' e a =
        (vD G (projLink L e, a) V - w e a) * vD G' (projLink L e, a) V +
          w e a * (vD G' (projLink L e, a) V - w' e a) := by ring
    rw [e1]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, mul_comm]
      exact mul_le_mul (hG'B _) (hw e a) (abs_nonneg _) hB'
    · rw [abs_mul]
      exact mul_le_mul (hwB e a) (hw' e a) (abs_nonneg _) hB
  calc ∑ a : LieIdx N, _ ≤ ∑ _a : LieIdx N, (B' * ε e + B * ε' e) := Finset.sum_le_sum fun a _ => hpt a
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- `F_{p,u_a}` is invariant under the gauge transformations which fix the root. -/
theorem fpxi_gaugeAct_root (hT : Sixth.TreeClaims N) {L : ℕ+} {R : ℕ} (hR : 1 ≤ R) (hL : 4 * R < (L : ℕ))
    {p : Plaq ℤ} (hp : PlaqWithin (InCube 0 R) p) (ξ : Lie N) {g : Gauge (Torus L) N} (hg : g 0 = 1)
    (V : Field (Torus L) (SU N)) :
    Fpxi (0 : Pt (Torus L)) R (plaqAt 0 p) ξ (gaugeAct g V) = Fpxi (0 : Pt (Torus L)) R (plaqAt 0 p) ξ V := by
  have h := (hT.1 L 0 R hR hL).2.1 1 g V p hp
  simp only [rootedPlaq, Real.sqrt_one, one_smul] at h
  rw [Fpxi, Fpxi, h, hg, YMFlow.Lib.SUChart.adSU_one]

/-- The error of (e.rootderivative) for one plaquette. -/
def errF (L : ℕ+) (R : ℕ) (p : Plaq ℤ) (a : LieIdx N) (e : Link ℤ) (U : Field (Torus L) (SU N)) : ℝ :=
  ‖lieGrad (Fpxi (0 : Pt (Torus L)) R (plaqAt 0 p) (lieBasis N a)) (rootedField 0 R U) (linkAt 0 e) -
    curlTest p e • lieBasis N a‖

theorem abs_vD_fpxi_sub_le {L : ℕ+} {R : ℕ} (hL : 2 * R < (L : ℕ)) {p : Plaq ℤ}
    (hp : PlaqWithin (InCube 0 R) p) (a : LieIdx N) (e : Link ℤ) (a' : LieIdx N) (U : Field (Torus L) (SU N)) :
    |vD (Fpxi (0 : Pt (Torus L)) R (plaqAt 0 p) (lieBasis N a)) (linkAt 0 e, a') (rootedField 0 R U) -
      curlTest p e * (if a' = a then 1 else 0)| ≤ errF L R p a e U := by
  rw [vD_eq_inner_lieGrad (isSmooth_fpxi hL hp _)]
  have : curlTest p e * (if a' = a then 1 else 0) = inner ℝ (curlTest p e • lieBasis N a) (lieBasis N a') := by
    rw [real_inner_smul_left, inner_basis]
  rw [this, ← inner_sub_left]
  refine (abs_real_inner_le_norm _ _).trans (le_of_eq ?_)
  rw [(lieBasis N).orthonormal.1 a', mul_one]
  rfl

theorem vD_fpxi_eq_zero {L : ℕ+} {R : ℕ} (hL : 2 * R < (L : ℕ)) {p : Plaq ℤ} (hp : PlaqWithin (InCube 0 R) p)
    (ξ : Lie N) {c : HS.VecIdx (Link (Torus L)) N} (hc : c.1 ∉ boxT L R) (U : Field (Torus L) (SU N)) :
    vD (Fpxi (0 : Pt (Torus L)) R (plaqAt 0 p) ξ) c U = 0 := by
  have : Fpxi (0 : Pt (Torus L)) R (plaqAt 0 p) ξ = wsf (fqW L p ξ) := funext (fpxi_eq hL hp ξ)
  rw [this]
  exact vD_wsf_eq_zero (wsIn_fqW hp ξ) hc U

/-- The mixed Gram matrix `Γ'(a,x)`. -/
def mgram (L : ℕ+) (R : ℕ) (p : Plaq ℤ) (a : LieIdx N) (x : Link ℤ × LieIdx N) (V : Field (Torus L) (SU N)) :
    ℝ := ∑ c, vD (Fpxi (0 : Pt (Torus L)) R (plaqAt 0 p) (lieBasis N a)) c V * vD (cfun L R x) c V

/-- Its flat value `Γ'₀(a,x)`. -/
def mgram0 (R : ℕ) (p : Plaq ℤ) (a : LieIdx N) (x : Link ℤ × LieIdx N) : ℝ :=
  ∑ e ∈ boxLinks R, ∑ a' : LieIdx N, (curlTest p e * (if a' = a then 1 else 0)) *
    (wco x e * (if a' = x.2 then 1 else 0))

theorem mgram_rooted (hT : Sixth.TreeClaims N) {L : ℕ+} {R : ℕ} (hR : 1 ≤ R) (hL : 4 * R < (L : ℕ))
    {p : Plaq ℤ} (hp : PlaqWithin (InCube 0 R) p) (a : LieIdx N) {x : Link ℤ × LieIdx N} (hx : InBox R x.1)
    (U : Field (Torus L) (SU N)) : mgram L R p a x (rootedField 0 R U) = mgram L R p a x U := by
  have hL2 : 2 * R < (L : ℕ) := by omega
  exact gram_gaugeAct (isSmooth_fpxi hL2 hp _) (isSmooth_cfun hL2 hx)
    (fpxi_gaugeAct_root hT hR hL hp _ (torusTreeGauge_root R U))
    (cfun_gaugeAct_root hT hR hL hx (torusTreeGauge_root R U)) U

theorem continuous_mgram {L : ℕ+} {R : ℕ} (hL : 2 * R < (L : ℕ)) {p : Plaq ℤ} (hp : PlaqWithin (InCube 0 R) p)
    (a : LieIdx N) {x : Link ℤ × LieIdx N} (hx : InBox R x.1) : Continuous (mgram (N := N) L R p a x) := by
  unfold mgram
  exact continuous_finsetSum _ fun c _ =>
    (continuous_vD (isSmooth_fpxi hL hp _) c).mul (continuous_vD (isSmooth_cfun hL hx) c)

/-- **`Γ' - Γ'₀` in `L³`.** -/
theorem lpLe_mgram_sub (hT : Sixth.TreeClaims N) {L : ℕ+} {R : ℕ} (hR : 1 ≤ R) (hL : 4 * R < (L : ℕ))
    {μ : Measure (Field (Torus L) (SU N))} {b : ℝ} (hb : 0 ≤ b) {p : Plaq ℤ} (hp : PlaqWithin (InCube 0 R) p)
    (a : LieIdx N) {x : Link ℤ × LieIdx N} (hx : InBox R x.1)
    (hRD : ∀ (e' : Link ℤ) (q : Plaq ℤ) (a : LieIdx N), InBox R e' → PlaqWithin (InCube 0 R) q →
      LpLe μ 3 (fun U => ‖lieGrad (Fpxi (0 : Pt (Torus L)) R (plaqAt 0 q) (lieBasis N a)) (rootedField 0 R U)
        (linkAt 0 e') - curlTest q e' • lieBasis N a‖) b) :
    LpLe μ 3 (fun U => mgram L R p a x U - mgram0 R p a x)
      (∑ _e ∈ boxLinks R, (Fintype.card (LieIdx N) : ℝ) * (cD N R * b + 4 * (4 * R * b))) := by
  have hL2 : 2 * R < (L : ℕ) := by omega
  set E : Field (Torus L) (SU N) → ℝ := fun U =>
    ∑ e ∈ boxLinks R, (Fintype.card (LieIdx N) : ℝ) * (cD N R * errF L R p a e U + 4 * errD L R x e U)
  have hE : LpLe μ 3 E (∑ _e ∈ boxLinks R, (Fintype.card (LieIdx N) : ℝ) * (cD N R * b + 4 * (4 * R * b))) := by
    refine LpLe.sum (by norm_num) _ (fun e he => ?_) (fun e _ => by have := cD_nonneg N R; positivity)
    have h1 : LpLe μ 3 (errF L R p a e) b := hRD e p a (mem_boxLinks.1 he) hp
    have h2 := lpLe_errD hb hx (mem_boxLinks.1 he) hRD
    have := LpLe.add (by norm_num) (Lib.Misc.lpLe_const_mul h1 (cD N R)) (Lib.Misc.lpLe_const_mul h2 4)
      (by have := cD_nonneg N R; positivity) (by positivity)
    have h3 := Lib.Misc.lpLe_const_mul this (Fintype.card (LieIdx N) : ℝ)
    refine LpLe.mono_bound h3 (le_of_eq ?_)
    rw [abs_of_nonneg (cD_nonneg N R), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Fintype.card (LieIdx N) : ℝ))]
  refine Lib.Misc.lpLe_of_le hE ((continuous_mgram hL2 hp a hx).sub continuous_const).aestronglyMeasurable fun U => ?_
  rw [← mgram_rooted hT hR hL hp a hx U]
  have hle : |mgram L R p a x (rootedField 0 R U) - mgram0 R p a x| ≤ E U := by
    refine abs_gramGen_sub_le hL2 (rootedField 0 R U) (fun c hc => vD_fpxi_eq_zero hL2 hp _ hc _)
      (by norm_num : (0 : ℝ) ≤ 4) (cD_nonneg N R) (fun e a' => ?_) (fun e a' => ?_) (fun e a' => ?_)
      (fun c => abs_vD_cfun_le hL2 hx c _)
    · have := abs_vD_fpxi_sub_le hL2 hp a e a' U
      rwa [linkAt_zero] at this
    · have := abs_vD_cfun_sub_le hL2 hx e a' U
      rwa [linkAt_zero] at this
    · rw [abs_mul]
      refine (mul_le_mul_of_nonneg_left (show |(if a' = a then (1 : ℝ) else 0)| ≤ 1 by split_ifs <;> simp)
        (abs_nonneg _)).trans ?_
      rw [mul_one]; exact YMFlow.Lib.Torus.abs_curlTest_le _ _
  exact hle.trans (le_abs_self _)

end YMFlow.M456.Proofs.QuadTransfer
