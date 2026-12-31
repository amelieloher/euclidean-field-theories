module

public import SigmaModel.Statements.Grad.LiftParts
public import SigmaModel.Proofs.Grad.TaylorJetsLaw.Jets

/-!
# GradTaylorJetsLaw: e.grad.rem, the jets in the regular law (P2:L3135–3139)

Target: `GradTaylorJetsLaw.Stmt`, from the three other parts of the local Taylor estimate:
`GradQuarticJets` (jets of order four at every `z`), `GradTaylorJetsZero` (jets at `z = 0`)
and `GradTaylorMinimum` (moments of the coordinates). The jet at `z` is bounded pointwise by
`K·e^{-c·diam}·S(z)^(4-j)` with `S(z) = l_x + Σ_y e^{-κ d_c(x,y)} |z_y|`; Minkowski in
`L^{3r}` and `l_y ≤ e^{α d_c(x,y)} l_x` give the bound of the norm.
-/

public section

namespace SigmaModel

open MeasureTheory Finset
open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Grad
open scoped ENNReal NNReal

namespace GradTaylorJetsLaw

variable {g : Grid} {d : ℕ}

/-- The `L^r` norm of a function bounded by a power, at most three, of `size`. -/
theorem lp_of_pointwise {μ : Measure (EuclidCoords g.X d)} [IsProbabilityMeasure μ]
    (x : g.X) {l κ A : ℝ} (hl : 0 ≤ l) (hA : 0 ≤ A) {r : ℝ≥0} (hr : 1 ≤ r) (M : g.X → ℝ)
    (hM : ∀ y, 0 ≤ M y)
    (hmem : ∀ y, MemLp (fun z : EuclidCoords g.X d => euclidSite z y) ((3*r : ℝ≥0) : ℝ≥0∞) μ)
    (hbd : ∀ y, euclidLp μ (3*r) (fun z => euclidSite z y) ≤ M y)
    {f : EuclidCoords g.X d → ℝ} (hf : Continuous f) {m : ℕ} (hm1 : 1 ≤ m) (hm3 : m ≤ 3)
    (h : ∀ z, |f z| ≤ A * size l κ x z ^ m) :
    MemLp f (r : ℝ≥0∞) μ ∧ euclidLp μ r f ≤
      A * (l + ∑ y, Real.exp (-κ * siteDist (g.index x) (g.index y)) * M y) ^ m := by
  set p : ℝ≥0∞ := ((3*r : ℝ≥0) : ℝ≥0∞) with hp
  set w : g.X → ℝ := fun y => Real.exp (-κ * siteDist (g.index x) (g.index y)) with hw
  set T := l + ∑ y, w y * M y with hT
  have hw0 (y : g.X) : 0 ≤ w y := Real.exp_nonneg _
  have hT0 : 0 ≤ T := add_nonneg hl (sum_nonneg fun y _ => mul_nonneg (hw0 y) (hM y))
  have h3r : (1 : ℝ≥0) ≤ 3*r := hr.trans (le_mul_of_one_le_left' (by norm_num))
  have hp1 : 1 ≤ p := by
    rw [hp]
    exact_mod_cast h3r
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1).ne'
  have hptop : p ≠ ∞ := ENNReal.coe_ne_top
  have hc (y : g.X) : Continuous fun z : EuclidCoords g.X d => euclidSite z y :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a => continuous_apply (y, a))
  set F : g.X → EuclidCoords g.X d → ℝ := fun y z => w y * ‖euclidSite z y‖ with hF
  have hFc (y : g.X) : Continuous (F y) := continuous_const.mul (hc y).norm
  have hsize : size l κ x = (fun _ : EuclidCoords g.X d => l) + ∑ y, F y := by
    funext z
    simp only [size, Pi.add_apply, Finset.sum_apply, hF, hw]
  have hScont : Continuous (size l κ x : EuclidCoords g.X d → ℝ) := by
    rw [hsize]
    exact continuous_const.add (by
      simpa only [← Finset.sum_fn] using continuous_finsetSum univ fun y _ => hFc y)
  have hone (y : g.X) : eLpNorm (F y) p μ ≤ ENNReal.ofReal (w y * M y) := by
    have e : F y = w y • fun z => ‖euclidSite z y‖ := rfl
    rw [e, eLpNorm_const_smul, eLpNorm_norm _ (hc y).aestronglyMeasurable,
      ENNReal.ofReal_mul (hw0 y),
      Real.enorm_of_nonneg (hw0 y)]
    refine mul_le_mul_right ?_ _
    rw [← ENNReal.ofReal_toReal (hmem y).eLpNorm_ne_top]
    exact ENNReal.ofReal_le_ofReal (hbd y)
  have hS : eLpNorm (size l κ x) p μ ≤ ENNReal.ofReal T := by
    rw [hsize]
    refine (eLpNorm_add_le hp1).trans ?_
    rw [hT, ENNReal.ofReal_add hl (sum_nonneg fun y _ => mul_nonneg (hw0 y) (hM y)),
      ENNReal.ofReal_sum_of_nonneg fun y _ => mul_nonneg (hw0 y) (hM y)]
    refine add_le_add (le_of_eq ?_) ?_
    · rw [eLpNorm_const' l hp0 hptop, measure_univ, ENNReal.one_rpow, mul_one,
        Real.enorm_of_nonneg hl]
    · exact (eLpNorm_sum_le hp1).trans (sum_le_sum fun y _ => hone y)
  have hpow : eLpNorm (fun z => size l κ x z ^ m) (r : ℝ≥0∞) μ ≤ ENNReal.ofReal (T^m) := by
    have e : (fun z : EuclidCoords g.X d => size l κ x z ^ m) =
        fun z => ‖size l κ x z‖ ^ (m : ℝ) := by
      funext z
      rw [Real.norm_of_nonneg (hl.trans (le_size _ _ _ _)), Real.rpow_natCast]
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
    rw [e, eLpNorm_norm_rpow _ hScont.aestronglyMeasurable hm0, ENNReal.ofReal_natCast,
      ENNReal.rpow_natCast, ENNReal.ofReal_pow hT0]
    refine pow_le_pow_left' (le_trans ?_ hS) m
    refine eLpNorm_le_eLpNorm_of_exponent_le ?_
    have h1 : r * (m : ℝ≥0) ≤ 3 * r := by
      rw [mul_comm]
      exact mul_le_mul_left (by exact_mod_cast hm3) _
    rw [hp]
    exact_mod_cast h1
  have hmain : eLpNorm f (r : ℝ≥0∞) μ ≤ ENNReal.ofReal (A * T^m) := by
    have h1 : eLpNorm f (r : ℝ≥0∞) μ ≤
        eLpNorm (A • fun z => size l κ x z ^ m) (r : ℝ≥0∞) μ :=
      eLpNorm_mono_real hf.aestronglyMeasurable fun z => by
        rw [Real.norm_eq_abs]
        exact h z
    refine h1.trans ?_
    rw [eLpNorm_const_smul, ENNReal.ofReal_mul hA, Real.enorm_of_nonneg hA]
    exact mul_le_mul_right hpow _
  refine ⟨hmain.trans_lt ENNReal.ofReal_lt_top, ?_⟩
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hA (pow_nonneg hT0 _)) hmain

/-- The weighted sum of the local scales over the fine sites, in terms of one local scale. -/
theorem sum_scale_le (hg : g.Legal) (x : g.X) {κ α l C S : ℝ} (hl : 0 ≤ l) (hC : 0 ≤ C)
    {β : ℝ} (hβ : β ≤ κ - α)
    (hS : ∑ Y, Real.exp (-β * siteDist (g.index x) Y) ≤ S) :
    l + ∑ y : g.X, Real.exp (-κ * siteDist (g.index x) (g.index y)) *
        (C * (Real.exp (α * siteDist (g.index x) (g.index y)) * l)) ≤
      (1 + C * (g.L+1 : ℝ)^2 * S) * l := by
  have h1 : ∑ y : g.X, Real.exp (-β * siteDist (g.index x) (g.index y)) ≤
      (g.L+1 : ℝ)^2 * S :=
    (ConditionalTaylor.sum_block_le g hg
      (fun Y => Real.exp (-β * siteDist (g.index x) Y)) fun _ => Real.exp_nonneg _).trans
      (mul_le_mul_of_nonneg_left hS (by positivity))
  have h2 : ∑ y : g.X, Real.exp (-κ * siteDist (g.index x) (g.index y)) *
        (C * (Real.exp (α * siteDist (g.index x) (g.index y)) * l)) ≤
      C * l * ∑ y : g.X, Real.exp (-β * siteDist (g.index x) (g.index y)) := by
    rw [mul_sum]
    refine sum_le_sum fun y _ => ?_
    have e : Real.exp (-κ * siteDist (g.index x) (g.index y)) *
          (C * (Real.exp (α * siteDist (g.index x) (g.index y)) * l)) =
        C * l * Real.exp (-(κ - α) * siteDist (g.index x) (g.index y)) := by
      rw [show -(κ - α) * (siteDist (g.index x) (g.index y) : ℝ) =
        -κ * siteDist (g.index x) (g.index y) + α * siteDist (g.index x) (g.index y) by ring,
        Real.exp_add]
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hβ) (Nat.cast_nonneg _))) (mul_nonneg hC hl)
  have h3 := h2.trans (mul_le_mul_of_nonneg_left h1 (mul_nonneg hC hl))
  refine (add_le_add le_rfl h3).trans_eq ?_
  ring

end GradTaylorJetsLaw

open GradTaylorJetsLaw in
/-- e.grad.rem, P2:L3135–3139, from the jets of order four, the jets at `z = 0` and the
moments of the coordinates. -/
theorem GradTaylorJetsLaw.proof_of (h₁ : GradQuarticJets.Stmt) (h₂ : GradTaylorJetsZero.Stmt)
    (h₃ : GradTaylorMinimum.Stmt) : GradTaylorJetsLaw.Stmt := by
  intro d L hd hL trunc M M' p a B γ csp ha hB hγ hcsp
  obtain ⟨cQ, CQ, τQ, hcQ, hCQ, hτQ, quart⟩ := h₁ d L hd hL trunc M M' p a B γ csp ha hB hγ hcsp
  obtain ⟨αZ, cZ, CZ, τZ, hαZ, hcZ, hCZ, hτZ, zero⟩ :=
    h₂ d L hd hL trunc M M' p a B γ csp ha hB hγ hcsp
  obtain ⟨αM, CM, τM, hαM, hCM, hτM, mini⟩ := h₃ d L hd hL trunc M M' p a B γ csp ha hB hγ hcsp
  set c := min cQ cZ with hc
  have hc0 : 0 < c := lt_min hcQ hcZ
  set α₀ := min αZ (min αM (c/16)) with hα₀
  have hα₀0 : 0 < α₀ := lt_min hαZ (lt_min hαM (by positivity))
  have hαZ' : α₀ ≤ αZ := min_le_left _ _
  have hαM' : α₀ ≤ αM := (min_le_right _ _).trans (min_le_left _ _)
  have hαc : α₀ ≤ c/16 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨Ct, hCt, hedge⟩ := GradCoordinateMoments.exists_edgeAverage_le hα₀0
  obtain ⟨Sg, hSg, hsum⟩ := CompactLocalCentres.exp_siteDist_sum (a := c/16) (by positivity)
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  set τ₀ := min τQ (min τZ (min τM (min (1 / (4 * (L : ℝ))) (min (1/2) (1/Ct))))) with hτ₀
  have hτ₀0 : 0 < τ₀ := lt_min hτQ (lt_min hτZ (lt_min hτM (lt_min (by positivity)
    (lt_min (by norm_num) (by positivity)))))
  refine ⟨α₀, c/8, τ₀, hα₀0, by positivity, hτ₀0, fun α _ hαα r hr => ?_⟩
  have h3r : (2 : ℝ≥0) ≤ 3*r := hr.trans (le_mul_of_one_le_left' (by norm_num))
  obtain ⟨Cp, hCp, mini⟩ := mini α₀ hα₀0 hαM' (3*r) h3r
  set K := max CQ CZ with hK
  have hK0 : 0 < K := lt_max_of_lt_left hCQ
  set N := max CM Cp with hN
  have hN0 : 0 < N := lt_max_of_lt_left hCM
  set Λ := 1 + N * (L+1 : ℝ)^2 * Sg with hΛ
  have hΛ1 : 1 ≤ Λ := le_add_of_nonneg_right
    (mul_nonneg (by positivity) (zero_le_one.trans hSg))
  refine ⟨K * Λ^3, mul_pos hK0 (pow_pos (lt_of_lt_of_le one_pos hΛ1) _), fun τ hτ hττ => ?_⟩
  have hτQ' : τ ≤ τQ := hττ.trans (min_le_left _ _)
  have hτZ' : τ ≤ τZ := hττ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hτM' : τ ≤ τM :=
    hττ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hτ4 : τ₀ ≤ min (1 / (4 * (L : ℝ))) (min (1/2) (1/Ct)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hτL : τ ≤ 1 / (4 * (L : ℝ)) := hττ.trans (hτ4.trans (min_le_left _ _))
  have hτ2 : τ ≤ 1/2 := hττ.trans (hτ4.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hτC : τ ≤ 1/Ct := hττ.trans (hτ4.trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨bZ, hbZ, zero⟩ := zero α₀ hα₀0 hαZ' τ hτ hτZ'
  obtain ⟨bM, hbM, mini⟩ := mini τ hτ hτM'
  refine ⟨max bZ bM, le_max_of_le_left hbZ, fun g D hgL htests htrunc hb V hV E hin => ?_⟩
  intro μ j hj1 hj3 I x hx v hv decay Jf
  have hb' := max_le_iff.mp hb
  obtain ⟨hprob, -, hmom⟩ := mini g D hgL htests htrunc hb'.2 V hV E hin
  have hfield : GradCoordinateMoments.Field D V E :=
    GradCoordinateMoments.field_of_input hin (htests ▸ hτ) (htests ▸ hτ2)
      (by rw [htests, hgL]; exact hτL)
  have hb0 : 0 ≤ D.b := (zero_le_one.trans hbZ).trans hb'.1
  set l := localScale D α₀ V x with hl
  have hl0 : 0 ≤ l := Grad.localScale_nonneg D hb0 α₀ V x
  have hpoint : ∀ z, |J D V E I v z| ≤
      K * Real.exp (-(c/8) * Compact.diameter (blockLabel g ∘ I)) *
        size l (c/8) x z ^ (4-j) := by
    refine pointwise hfield x hK0.le hc0.le hl0 ?_ ?_ hj1 hj3 I hx v hv
    · intro I' hI' v' hv' z
      have hleft : ∃ i, (I' i).isLeft := by
        obtain ⟨i, hi⟩ := hI'
        exact ⟨i, by rw [hi]; rfl⟩
      have h := quart g D hgL (htests ▸ hτQ') htrunc V (htests ▸ hV) E hin z 4 (by norm_num)
        le_rfl I' hleft v' hv'
      rw [Nat.sub_self, pow_zero, mul_one] at h
      refine h.trans (mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr ?_)
        (Real.exp_nonneg _) hK0.le)
      exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (Nat.cast_nonneg _)
    · intro j' h1 h3 I' hI' v' hv'
      have h := (zero g D hgL htests htrunc hb'.1 V hV E hin j' h1 h3 I' x hI' v' hv').1
      refine h.trans ?_
      rw [mul_right_comm K]
      refine mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hl0 _))
        (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) (mul_nonneg hK0.le (pow_nonneg hl0 _))
      exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (Nat.cast_nonneg _)
  set t : g.X → ℝ := fun y => edgeAverage α₀ (Bg.ambientConfig V) (g.index y) with ht
  set Mm : g.X → ℝ := fun y =>
    N * (Real.exp (α₀ * siteDist (g.index x) (g.index y)) * l) with hMm
  have hg0 : 0 ≤ D.b ^ (-(1/2 : ℝ)) := Real.rpow_nonneg hb0 _
  have hmomb (y : g.X) : euclidLp μ (3*r) (fun z => euclidSite z y) ≤ Mm y := by
    have ht0 : 0 ≤ t y := Grad.edgeAverage_nonneg _ _ _
    have ht1 : t y ≤ 1 := by
      refine (hedge g.coarse (d+1) τ hτ.le V hV (g.index y)).trans ?_
      refine (mul_le_mul_of_nonneg_left hτC hCt.le).trans_eq ?_
      field_simp
    have ht3 : t y ^ 3 ≤ t y := pow_le_of_le_one ht0 ht1 (by norm_num)
    have hshift : D.b ^ (-(1/2 : ℝ)) + t y ≤
        Real.exp (α₀ * siteDist (g.index x) (g.index y)) * l := by
      have h1 := GradCoordinateMoments.edgeAverage_shift hα₀0.le (Bg.ambientConfig V)
        (g.index x) (g.index y)
      have h2 : D.b ^ (-(1/2 : ℝ)) ≤
          Real.exp (α₀ * siteDist (g.index x) (g.index y)) * D.b ^ (-(1/2 : ℝ)) :=
        le_mul_of_one_le_left hg0 (Real.one_le_exp (mul_nonneg hα₀0.le (Nat.cast_nonneg _)))
      rw [hl, localScale, mul_add]
      exact add_le_add h2 h1
    refine (hmom y).2.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hshift hN0.le))
    have h1 : CM * t y ^ 3 ≤ N * t y :=
      mul_le_mul (le_max_left _ _) ht3 (pow_nonneg ht0 _) hN0.le
    have h2 : Cp * D.b ^ (-(1/2 : ℝ)) ≤ N * D.b ^ (-(1/2 : ℝ)) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hg0
    rw [mul_add, add_comm (N * _)]
    exact add_le_add h1 h2
  have hA0 : 0 ≤ K * Real.exp (-(c/8) * Compact.diameter (blockLabel g ∘ I)) :=
    mul_nonneg hK0.le (Real.exp_nonneg _)
  have hlp := lp_of_pointwise (μ := μ) x hl0 hA0 (le_trans (by norm_num) hr) Mm
    (fun y => mul_nonneg hN0.le (mul_nonneg (Real.exp_nonneg _) hl0)) (fun y => (hmom y).1)
    hmomb (continuous_J hfield I v) (by omega : 1 ≤ 4-j) (by omega : 4-j ≤ 3) hpoint
  refine ⟨hlp.1, hlp.2.trans ?_⟩
  have hsumx : l + ∑ y : g.X, Real.exp (-(c/8) * siteDist (g.index x) (g.index y)) * Mm y ≤
      Λ * l := by
    have h := sum_scale_le hin.1 x (κ := c/8) (α := α₀) (β := c/16) hl0 hN0.le
      (by linarith) (hsum g.coarse (g.index x))
    rwa [hgL] at h
  have hT0 : 0 ≤ l + ∑ y : g.X, Real.exp (-(c/8) * siteDist (g.index x) (g.index y)) * Mm y :=
    add_nonneg hl0 (sum_nonneg fun y _ => mul_nonneg (Real.exp_nonneg _)
      (mul_nonneg hN0.le (mul_nonneg (Real.exp_nonneg _) hl0)))
  have hscale : l ^ (4-j) ≤ localScale D α V x ^ (4-j) :=
    pow_le_pow_left₀ hl0 (GradCoordinateMoments.localScale_anti hαα x) _
  calc _ ≤ K * Real.exp (-(c/8) * Compact.diameter (blockLabel g ∘ I)) * (Λ * l) ^ (4-j) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT0 hsumx _) hA0
    _ = K * Λ ^ (4-j) * l ^ (4-j) * decay := by
        rw [mul_pow]
        ring
    _ ≤ K * Λ ^ 3 * localScale D α V x ^ (4-j) * decay := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
        refine mul_le_mul ?_ hscale (pow_nonneg hl0 _)
          (mul_nonneg hK0.le (pow_nonneg (zero_le_one.trans hΛ1) _))
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hΛ1 (by omega)) hK0.le

end SigmaModel
