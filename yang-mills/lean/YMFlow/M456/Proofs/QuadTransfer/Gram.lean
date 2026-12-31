module

public import YMFlow.M456.Proofs.QuadTransfer.Grad
public import YMFlow.M456.Proofs.QuadTransfer.PhiGauge
public import YMFlow.Lib.Torus.PH1
public import YMFlow.Lib.Torus.PA1
import YMFlow.Lib.LatticeSym.XR1
import YMFlow.Lib.Misc.XR2

/-!
# l.quadtransfer: the Gram matrix of the `c_x`

`Γ(x,x')(U) = Σ_c R_c c_x R_c c_{x'}` is the same at `U` and `U^♮` (the tree gauge fixes the root), and at `U^♮`
(e.rootderivative) compares it with `Γ₀(x,x') = Σ_{e',a} w_x(e')δ_{a,b} w_{x'}(e')δ_{a,b'}` in `L³`
(`lpLe_gram_sub`). Sums over the links of the torus of functions which vanish off `Y_R` are sums over
`boxLinks R` (`sum_torus_box`).
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace YMFlow.M456.Proofs.QuadTransfer

open YMFlow.Lib.Misc (boxLinks mem_boxLinks)

open YMFlow YMFlow.Lib.Haar

variable {N : ℕ}

/-- Sums over the frame of the torus of functions vanishing off `Y_R` are sums over `boxLinks R`. -/
theorem sum_torus_box {L : ℕ+} {R : ℕ} (hL : 2 * R < (L : ℕ)) (f : HS.VecIdx (Link (Torus L)) N → ℝ)
    (hf : ∀ c, c.1 ∉ boxT L R → f c = 0) :
    ∑ c, f c = ∑ e ∈ boxLinks R, ∑ a, f (projLink L e, a) := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ (((boxLinks R).image (projLink L)) ×ˢ Finset.univ))]
  · rw [Finset.sum_product, Finset.sum_image]
    intro e he e' he' h
    exact projLink_inj_box hL (mem_boxLinks.1 he) (mem_boxLinks.1 he') h
  · intro c _ hc
    refine hf c fun hb => hc ?_
    obtain ⟨e, he, hce⟩ := hb
    exact Finset.mem_product.2 ⟨Finset.mem_image.2 ⟨e, mem_boxLinks.2 he, hce⟩, Finset.mem_univ _⟩

/-- `|w_x(e')| ≤ 16R`. -/
theorem abs_wco_le {R : ℕ} {x : Link ℤ × LieIdx N} (hx : InBox R x.1) (e' : Link ℤ) :
    |wco x e'| ≤ 16 * R := by
  rw [wco]
  refine (abs_list_sum_le _ _).trans ?_
  have hlen : ((stepsOf x.1).length : ℝ) ≤ 4 * R := by
    exact_mod_cast (Lib.LatticeSym.length_rootSteps_le _ _ _).trans (Lib.LatticeSym.sum_natAbs_le hx)
  refine (list_sum_le_length_mul _ _ (B := 4) fun s hs => ?_).trans (by nlinarith)
  rw [abs_mul]
  rcases rootSteps_sign _ _ _ s hs with h | h <;>
  · rw [h]
    simp only [Int.cast_one, Int.cast_neg, abs_neg, abs_one, one_mul]
    exact YMFlow.Lib.Torus.abs_curlTest_le _ _

/-- The constant `C₁(R)` bounding the derivatives of the `c_x`. -/
def cD (N : ℕ) (R : ℕ) : ℝ := cK0 N * (cU N * (2 * (boxLinks R).card + 4 : ℕ)) * (4 * R * ((1 / (N : ℝ)) * cB N))

theorem cD_nonneg (N R : ℕ) : 0 ≤ cD N R := by
  unfold cD
  have := cK0_nonneg N; have := cU_nonneg N; have := cB_nonneg N
  positivity

theorem abs_vD_cfun_le {L : ℕ+} {R : ℕ} (hL : 2 * R < (L : ℕ)) {x : Link ℤ × LieIdx N} (hx : InBox R x.1)
    (c : HS.VecIdx (Link (Torus L)) N) (U : Field (Torus L) (SU N)) : |vD (cfun L R x) c U| ≤ cD N R :=
  (Finset.single_le_sum (f := fun c => |vD (cfun L R x) c U|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ c)).trans (sum_abs_vD_cfun_le hL hx U)

/-- The Gram matrix `Γ(x,x')`. -/
def gram (L : ℕ+) (R : ℕ) (x x' : Link ℤ × LieIdx N) (V : Field (Torus L) (SU N)) : ℝ :=
  ∑ c, vD (cfun L R x) c V * vD (cfun L R x') c V

/-- The flat Gram matrix `Γ₀(x,x')`. -/
def gram0 (R : ℕ) (x x' : Link ℤ × LieIdx N) : ℝ :=
  ∑ e ∈ boxLinks R, ∑ a : LieIdx N, (wco x e * (if a = x.2 then 1 else 0)) * (wco x' e * (if a = x'.2 then 1 else 0))

theorem cfun_gaugeAct_root (hT : Sixth.TreeClaims N) {L : ℕ+} {R : ℕ} (hR : 1 ≤ R) (hL : 4 * R < (L : ℕ))
    {x : Link ℤ × LieIdx N} (hx : InBox R x.1) {g : Gauge (Torus L) N} (hg : g 0 = 1)
    (V : Field (Torus L) (SU N)) : cfun L R x (gaugeAct g V) = cfun L R x V := by
  rw [cfun, cfun, cvec_gaugeAct hT hR hL hx, hg, YMFlow.Lib.SUChart.adSU_one]

/-- **`Γ` is the same at `U` and `U^♮`.** -/
theorem gram_rooted (hT : Sixth.TreeClaims N) {L : ℕ+} {R : ℕ} (hR : 1 ≤ R) (hL : 4 * R < (L : ℕ))
    {x x' : Link ℤ × LieIdx N} (hx : InBox R x.1) (hx' : InBox R x'.1) (U : Field (Torus L) (SU N)) :
    gram L R x x' (rootedField 0 R U) = gram L R x x' U := by
  have hL2 : 2 * R < (L : ℕ) := by omega
  exact gram_gaugeAct (isSmooth_cfun hL2 hx) (isSmooth_cfun hL2 hx')
    (cfun_gaugeAct_root hT hR hL hx (torusTreeGauge_root R U))
    (cfun_gaugeAct_root hT hR hL hx' (torusTreeGauge_root R U)) U

/-- The pointwise error of `Γ`. -/
def gramErr (L : ℕ+) (R : ℕ) (x x' : Link ℤ × LieIdx N) (U : Field (Torus L) (SU N)) : ℝ :=
  ∑ e ∈ boxLinks R, (Fintype.card (LieIdx N) : ℝ) * (cD N R * errD L R x e U + 16 * R * errD L R x' e U)

theorem abs_gram_sub_le {L : ℕ+} {R : ℕ} (hL : 2 * R < (L : ℕ)) {x x' : Link ℤ × LieIdx N}
    (hx : InBox R x.1) (hx' : InBox R x'.1) (U : Field (Torus L) (SU N)) :
    |gram L R x x' (rootedField 0 R U) - gram0 R x x'| ≤ gramErr L R x x' U := by
  rw [gram, sum_torus_box hL _ fun c hc => by rw [vD_cfun_eq_zero hL hx hc, zero_mul], gram0,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e he => ?_)
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hpt : ∀ a : LieIdx N, |vD (cfun L R x) (projLink L e, a) (rootedField 0 R U) *
      vD (cfun L R x') (projLink L e, a) (rootedField 0 R U) -
      wco x e * (if a = x.2 then 1 else 0) * (wco x' e * (if a = x'.2 then 1 else 0))| ≤
      cD N R * errD L R x e U + 16 * R * errD L R x' e U := by
    intro a
    have h1 := abs_vD_cfun_sub_le hL hx e a U
    have h2 := abs_vD_cfun_sub_le hL hx' e a U
    rw [linkAt_zero] at h1 h2
    set d := vD (cfun L R x) (projLink L e, a) (rootedField 0 R U)
    set d' := vD (cfun L R x') (projLink L e, a) (rootedField 0 R U)
    set w := wco x e * (if a = x.2 then 1 else 0)
    set w' := wco x' e * (if a = x'.2 then 1 else 0)
    have hd' : |d'| ≤ cD N R := abs_vD_cfun_le hL hx' _ _
    have hw : |w| ≤ 16 * R := by
      rw [abs_mul]
      refine (mul_le_mul_of_nonneg_left (show |(if a = x.2 then (1 : ℝ) else 0)| ≤ 1 by split_ifs <;> simp)
        (abs_nonneg _)).trans ?_
      rw [mul_one]; exact abs_wco_le hx e
    have e1 : d * d' - w * w' = (d - w) * d' + w * (d' - w') := by ring
    rw [e1]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, mul_comm]
      exact mul_le_mul hd' h1 (abs_nonneg _) (cD_nonneg N R)
    · rw [abs_mul]
      exact mul_le_mul hw h2 (abs_nonneg _) (by positivity)
  calc ∑ a : LieIdx N, _ ≤ ∑ _a : LieIdx N, (cD N R * errD L R x e U + 16 * R * errD L R x' e U) :=
        Finset.sum_le_sum fun a _ => hpt a
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem continuous_gram {L : ℕ+} {R : ℕ} (hL : 2 * R < (L : ℕ)) {x x' : Link ℤ × LieIdx N}
    (hx : InBox R x.1) (hx' : InBox R x'.1) : Continuous (gram (N := N) L R x x') := by
  unfold gram
  exact continuous_finsetSum _ fun c _ =>
    (continuous_vD (isSmooth_cfun hL hx) c).mul (continuous_vD (isSmooth_cfun hL hx') c)

/-- **`Γ - Γ₀` in `L³`.** -/
theorem lpLe_gram_sub (hT : Sixth.TreeClaims N) {L : ℕ+} {R : ℕ} (hR : 1 ≤ R) (hL : 4 * R < (L : ℕ))
    {μ : Measure (Field (Torus L) (SU N))} {b : ℝ} (hb : 0 ≤ b)
    {x x' : Link ℤ × LieIdx N} (hx : InBox R x.1) (hx' : InBox R x'.1)
    (hRD : ∀ (e' : Link ℤ) (q : Plaq ℤ) (a : LieIdx N), InBox R e' → PlaqWithin (InCube 0 R) q →
      LpLe μ 3 (fun U => ‖lieGrad (Fpxi (0 : Pt (Torus L)) R (plaqAt 0 q) (lieBasis N a)) (rootedField 0 R U)
        (linkAt 0 e') - curlTest q e' • lieBasis N a‖) b) :
    LpLe μ 3 (fun U => gram L R x x' U - gram0 R x x')
      (∑ _e ∈ boxLinks R, (Fintype.card (LieIdx N) : ℝ) * (cD N R * (4 * R * b) + 16 * R * (4 * R * b))) := by
  have hL2 : 2 * R < (L : ℕ) := by omega
  have hE : LpLe μ 3 (gramErr L R x x')
      (∑ _e ∈ boxLinks R, (Fintype.card (LieIdx N) : ℝ) * (cD N R * (4 * R * b) + 16 * R * (4 * R * b))) := by
    refine LpLe.sum (by norm_num) _ (fun e he => ?_) (fun e _ => by have := cD_nonneg N R; positivity)
    have h1 := lpLe_errD hb hx (mem_boxLinks.1 he) hRD
    have h2 := lpLe_errD hb hx' (mem_boxLinks.1 he) hRD
    have := LpLe.add (by norm_num) (Lib.Misc.lpLe_const_mul h1 (cD N R)) (Lib.Misc.lpLe_const_mul h2 (16 * R))
      (by have := cD_nonneg N R; positivity) (by positivity)
    have h3 := Lib.Misc.lpLe_const_mul this (Fintype.card (LieIdx N) : ℝ)
    refine LpLe.mono_bound h3 (le_of_eq ?_)
    rw [abs_of_nonneg (cD_nonneg N R), abs_of_nonneg (by positivity : (0 : ℝ) ≤ 16 * R),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Fintype.card (LieIdx N) : ℝ))]
  refine Lib.Misc.lpLe_of_le hE ((continuous_gram hL2 hx hx').sub continuous_const).aestronglyMeasurable fun U => ?_
  rw [← gram_rooted hT hR hL hx hx' U]
  refine (abs_gram_sub_le hL2 hx hx' U).trans (le_abs_self _)

end YMFlow.M456.Proofs.QuadTransfer
