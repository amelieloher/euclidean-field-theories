module

public import YMFlow.M2.Proofs.ScalingAll.One.Bloch2
public import YMFlow.Lib.OneStep.OneStep05
public import YMFlow.Lib.Torus.Torus06

/-!
# Part (i) of l.scaling: the bound on the symbol through `𝓕`

`|Σ_ps Hs| ≤ #cell · (4|v₀|κ) · W ∏|X_s| ∏_{s≥1} (4|v_s|κ)` with `κ` the bound of
`|Σ_y curl(J1_{(y,d)})(p) e^{ik·y}|` and `W` the fibre sums of `𝓕`.
-/

public section

noncomputable section

open scoped ENNReal

namespace YMFlow.M2.Proofs.ScalingAll

open YMFlow

variable {N : ℕ}

theorem Uw_split {J : Kern} {p : Plaq ℤ} (hs : Summable fun e => |Cj J p e|) (k : Dir → ℝ)
    (w : Dir → ℂ) : Uw J k w p = ∑ d, w d * Lib.Torus.tser (fun y => (Cj J p (y, d) : ℂ)) k := by
  have hf : Summable fun e : Link ℤ => (Cj J p e : ℂ) * w e.2 * ewave k e.1 :=
    (summable_Uw_term hs k w).of_norm
  unfold Uw
  rw [hf.tsum_prod]
  simp_rw [tsum_fintype]
  have hd : ∀ d : Dir, Summable fun y : Pt ℤ => (Cj J p (y, d) : ℂ) * w d * ewave k y := fun d =>
    hf.comp_injective (i := fun y : Pt ℤ => (y, d)) fun _ _ h => (Prod.mk.inj h).1
  rw [Summable.tsum_finsetSum (fun d _ => hd d)]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Lib.Torus.tser_apply, ← tsum_mul_left]
  refine tsum_congr fun y => ?_
  ring

theorem norm_sum_tser_le {J : Kern} {κ : ℝ}
    (hκ : ∀ p d k, ‖Lib.Torus.tser (fun y => (Cj J p (y, d) : ℂ)) k‖ ≤ κ) (w : Dir → ℂ) (k : Dir → ℝ)
    (p : Plaq ℤ) :
    ‖∑ d, w d * Lib.Torus.tser (fun y => (Cj J p (y, d) : ℂ)) k‖ ≤ Fintype.card Dir * ‖w‖ * κ := by
  refine (norm_sum_le _ _).trans ?_
  have hκ0 : 0 ≤ κ := (norm_nonneg _).trans (hκ p 0 k)
  calc ∑ d, ‖w d * Lib.Torus.tser (fun y => (Cj J p (y, d) : ℂ)) k‖ ≤ ∑ _d : Dir, ‖w‖ * κ := by
        refine Finset.sum_le_sum fun d _ => ?_
        rw [norm_mul]
        exact mul_le_mul (norm_le_pi_norm w d) (hκ p d k) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

theorem psi_tsum {L : ℕ} {J : Kern} (hJ : CovBy L J) (hs : ∀ p, Summable fun e => |Cj J p e|)
    {m : ℕ} (ks : Fin m → Dir → ℝ) (v0 : Dir → ℂ) (c : Plaq ℤ) :
    ∑' z, u0 J v0 (c.shift (coarseZ L z)) * ∏ s, ewave (ks s) z =
      ∑ d, v0 d * Lib.Torus.tser (fun y => (Cj J c (y, d) : ℂ)) (-(∑ s, ks s)) := by
  simp_rw [u0_cov hJ, ← ewave_sum_mom, Finset.sum_mul]
  rw [Summable.tsum_finsetSum (fun d _ => ?_)]
  · refine Finset.sum_congr rfl fun d _ => ?_
    rw [Lib.Torus.tser_apply, ← tsum_mul_left]
    conv_rhs => rw [← (Equiv.neg (Pt ℤ)).tsum_eq]
    refine tsum_congr fun z => ?_
    simp only [Equiv.neg_apply]
    rw [ewave_neg_pt, neg_neg]
    ring
  · refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun z => ?_)
      (((hs c).comp_injective (i := fun z : Pt ℤ => ((-z, d) : Link ℤ))
        fun _ _ h => neg_injective (Prod.mk.inj h).1).mul_right ‖v0 d‖))
    rw [norm_mul, norm_mul, norm_ewave, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact le_rfl

theorem norm_Phi_le {m : ℕ} {J : Kern} {𝓕 : PForm N (m + 1)} (ks : Fin m → Dir → ℝ)
    (v : Fin (m + 1) → Dir → ℂ) (Xs : Fin (m + 1) → Lie N) (hs : ∀ p, Summable fun e => |Cj J p e|)
    {κ : ℝ} (hκ : ∀ p d k, ‖Lib.Torus.tser (fun y => (Cj J p (y, d) : ℂ)) k‖ ≤ κ) {c : Plaq ℤ} {W : ℝ}
    (hW : Summable (fun x : {ps : Fin (m + 1) → Plaq ℤ // ps 0 = c} => ‖𝓕 x.1‖) ∧
      ∑' x : {ps : Fin (m + 1) → Plaq ℤ // ps 0 = c}, ‖𝓕 x.1‖ ≤ W) :
    ‖∑' x : {ps : Fin (m + 1) → Plaq ℤ // ps 0 = c},
        ((𝓕 x.1 Xs : ℝ) : ℂ) * ∏ s, Uw J (ks s) (v s.succ) (x.1 s.succ)‖ ≤
      W * ((∏ s, ‖Xs s‖) * ∏ s : Fin m, (Fintype.card Dir * ‖v s.succ‖ * κ)) := by
  have hκ0 : 0 ≤ κ := (norm_nonneg _).trans (hκ c 0 0)
  set B := (∏ s, ‖Xs s‖) * ∏ s : Fin m, (Fintype.card Dir * ‖v s.succ‖ * κ)
  have hB : 0 ≤ B := by positivity
  refine (tsum_of_norm_bounded (hW.1.mul_right B).hasSum fun x => ?_).trans
    (by rw [tsum_mul_right]; exact mul_le_mul_of_nonneg_right hW.2 hB)
  rw [norm_mul, norm_prod, Complex.norm_real, Real.norm_eq_abs]
  have h1 : |(𝓕 x.1) Xs| ≤ ‖𝓕 x.1‖ * ∏ s, ‖Xs s‖ := (Real.norm_eq_abs _).symm.le.trans ((𝓕 x.1).le_opNorm Xs)
  have h2 : ∏ s, ‖Uw J (ks s) (v s.succ) (x.1 s.succ)‖ ≤ ∏ s : Fin m, (Fintype.card Dir * ‖v s.succ‖ * κ) :=
    Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun s _ => by
      rw [Uw_split (hs _)]; exact norm_sum_tser_le hκ _ _ _
  calc |(𝓕 x.1) Xs| * ∏ s, ‖Uw J (ks s) (v s.succ) (x.1 s.succ)‖
      ≤ (‖𝓕 x.1‖ * ∏ s, ‖Xs s‖) * ∏ s : Fin m, (Fintype.card Dir * ‖v s.succ‖ * κ) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = ‖𝓕 x.1‖ * B := by ring

/-- **The Bloch bound** on `Σ_ps Hs`. -/
theorem norm_tsum_Hs_le {m L : ℕ} [NeZero L] {J : Kern} (hJ : CovBy L J) {𝓕 : PForm N (m + 1)}
    (h𝓕 : 𝓕.TransInv) (ks : Fin m → Dir → ℝ) (v : Fin (m + 1) → Dir → ℂ) (Xs : Fin (m + 1) → Lie N)
    (hs : ∀ p, Summable fun e => |Cj J p e|) (hH : Summable fun ps => ‖Hs J 𝓕 ks v Xs ps‖)
    {κ : ℝ} (hκ : ∀ p d k, ‖Lib.Torus.tser (fun y => (Cj J p (y, d) : ℂ)) k‖ ≤ κ) {W : ℝ}
    (hW : ∀ p, Summable (fun x : {ps : Fin (m + 1) → Plaq ℤ // ps 0 = p} => ‖𝓕 x.1‖) ∧
      ∑' x : {ps : Fin (m + 1) → Plaq ℤ // ps 0 = p}, ‖𝓕 x.1‖ ≤ W) :
    ‖∑' ps, Hs J 𝓕 ks v Xs ps‖ ≤ (Fintype.card ((Dir → Fin L) × Lib.OneStep.PI) : ℝ) *
      ((Fintype.card Dir * ‖v 0‖ * κ) *
        (W * ((∏ s, ‖Xs s‖) * ∏ s : Fin m, (Fintype.card Dir * ‖v s.succ‖ * κ)))) := by
  have hHs : Summable (Hs J 𝓕 ks v Xs) := hH.of_norm
  have hσ := (Equiv.sigmaFiberEquiv (fun ps : Fin (m + 1) → Plaq ℤ => ps 0)).summable_iff.2 hHs
  have e1 : ∑' ps, Hs J 𝓕 ks v Xs ps = ∑' p : Plaq ℤ,
      ∑' x : {ps : Fin (m + 1) → Plaq ℤ // ps 0 = p}, Hs J 𝓕 ks v Xs x.1 := by
    rw [← (Equiv.sigmaFiberEquiv (fun ps : Fin (m + 1) → Plaq ℤ => ps 0)).tsum_eq]
    exact hσ.tsum_sigma
  have hfs : Summable fun p : Plaq ℤ =>
      ∑' x : {ps : Fin (m + 1) → Plaq ℤ // ps 0 = p}, Hs J 𝓕 ks v Xs x.1 := hσ.sigma
  have e2 : ∑' p : Plaq ℤ, ∑' x : {ps : Fin (m + 1) → Plaq ℤ // ps 0 = p}, Hs J 𝓕 ks v Xs x.1 =
      ∑ ro : (Dir → Fin L) × Lib.OneStep.PI, ∑' z : Pt ℤ,
        ∑' x : {ps : Fin (m + 1) → Plaq ℤ // ps 0 = plaqEquiv L (ro, z)}, Hs J 𝓕 ks v Xs x.1 := by
    have h2 : Summable fun y : ((Dir → Fin L) × Lib.OneStep.PI) × Pt ℤ =>
        ∑' x : {ps : Fin (m + 1) → Plaq ℤ // ps 0 = plaqEquiv L y}, Hs J 𝓕 ks v Xs x.1 :=
      (plaqEquiv L).summable_iff.2 hfs
    rw [← (plaqEquiv L).tsum_eq, h2.tsum_prod, tsum_fintype]
  have e3 : ∀ ro z, ∑' x : {ps : Fin (m + 1) → Plaq ℤ // ps 0 = plaqEquiv L (ro, z)},
      Hs J 𝓕 ks v Xs x.1 = (u0 J (v 0) ((cellP ro).shift (coarseZ L z)) * ∏ s, ewave (ks s) z) *
        ∑' x : {ps : Fin (m + 1) → Plaq ℤ // ps 0 = cellP ro},
          ((𝓕 x.1 Xs : ℝ) : ℂ) * ∏ s, Uw J (ks s) (v s.succ) (x.1 s.succ) := by
    intro ro z
    rw [plaqEquiv_apply, tsum_fib_shift, ← tsum_mul_left]
    exact tsum_congr fun x => Hs_shift hJ h𝓕 ks v Xs z x.1 x.2
  rw [e1, e2]
  simp_rw [e3, tsum_mul_right, psi_tsum hJ hs]
  refine (norm_sum_le _ _).trans ?_
  have hb : ∀ ro : (Dir → Fin L) × Lib.OneStep.PI, ‖(∑ d, v 0 d * Lib.Torus.tser (fun y => (Cj J (cellP ro) (y, d) : ℂ))
      (-(∑ s, ks s))) * ∑' x : {ps : Fin (m + 1) → Plaq ℤ // ps 0 = cellP ro},
        ((𝓕 x.1 Xs : ℝ) : ℂ) * ∏ s, Uw J (ks s) (v s.succ) (x.1 s.succ)‖ ≤
      (Fintype.card Dir * ‖v 0‖ * κ) *
        (W * ((∏ s, ‖Xs s‖) * ∏ s : Fin m, (Fintype.card Dir * ‖v s.succ‖ * κ))) := fun ro => by
    rw [norm_mul]
    exact mul_le_mul (norm_sum_tser_le hκ _ _ _) (norm_Phi_le ks v Xs hs hκ (hW _))
      (norm_nonneg _) (by have := (norm_nonneg _).trans (hκ (cellP ro) 0 0); positivity)
  refine (Finset.sum_le_sum fun ro _ => hb ro).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end YMFlow.M2.Proofs.ScalingAll
