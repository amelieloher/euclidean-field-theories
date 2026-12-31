module

public import YMFlow.M2.Statements.OneLoop
public import YMFlow.M2.Proofs.CritCoeff.Lat.Chart
public import YMFlow.Lib.Critical.Critical01
public import YMFlow.Lib.Critical.Critical03
import YMFlow.Lib.Critical.Critical06
public import YMFlow.Lib.Poly.Poly01
public import YMFlow.Lib.Resolvent.Resolvent02
public import YMFlow.Lib.Resolvent.Resolvent05
import YMFlow.Lib.Resolvent.Resolvent06
import YMFlow.Lib.Taylor.Taylor02

/-!
# Exponentially decaying coefficients

A function of the coarse field which is an `Ob` in the logarithm of the coarse field has exponentially decaying
coefficients of every order (`coeff_bound`): the derivative along `f_1,…,f_n` is small when `f_i` is far from the anchor,
because the function and its value with the direction `i` switched off differ little there (`interp`).
-/

@[expose] public section

noncomputable section

open scoped ENNReal Topology
open Filter

namespace YMFlow.M2.Proofs.CritCoeff

theorem offL_same {n : ℕ} (i : Fin n) (t : Fin n → ℝ) : Lib.Critical.offL i t i = 0 := by
  unfold Lib.Critical.offL; rw [ContinuousLinearMap.pi_apply, if_pos rfl]; rfl

theorem offL_ne {n : ℕ} {i j : Fin n} (hj : j ≠ i) (t : Fin n → ℝ) : Lib.Critical.offL i t j = t j := by
  unfold Lib.Critical.offL; rw [ContinuousLinearMap.pi_apply, if_neg hj]; rfl

theorem norm_offL_le {n : ℕ} (i : Fin n) : ‖Lib.Critical.offL i‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t => ?_
  rw [one_mul]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg t)).2 fun j => ?_
  by_cases hj : j = i
  · rw [hj, offL_same, norm_zero]; exact norm_nonneg t
  · rw [offL_ne hj]; exact norm_le_pi_norm t j

/-- From the distances to the anchor to the diameter. -/
theorem diam_bound {Rc : Type} [CommRing Rc] [CoordAbs Rc] (hpd : Lib.Resolvent.PDist fun x y : Pt Rc => (pdist x y : ℝ)) {m : ℕ}
    (hm : 0 < m) (x : Pt Rc) (y : Fin m → Pt Rc) (q : Fin m → ℝ) {a l T Q : ℝ} (hl : 0 ≤ l) (hQ : 0 ≤ Q)
    (hq : ∀ j, (pdist x (y j) : ℝ) ≤ q j + a) (hT : ∀ j, T ≤ Q * Real.exp (-(l * q j))) :
    T ≤ Q * Real.exp (l * a) * Real.exp (-(l / 2 * ptDiam y)) := by
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨st, -, hst⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin m × Fin m)) Finset.univ_nonempty
    fun st => pdist (y st.1) (y st.2)
  have h1 : (ptDiam y : ℝ) ≤ (q st.1 + a) + (q st.2 + a) := by
    have h2 : ptDiam y = pdist (y st.1) (y st.2) := hst
    rw [h2]
    have h3 := hpd.tri (y st.1) x (y st.2)
    rw [hpd.symm (y st.1) x] at h3
    linarith [hq st.1, hq st.2]
  rw [mul_assoc, ← Real.exp_add]
  rcases le_total (q st.1) (q st.2) with h | h
  · refine (hT st.2).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hQ)
    nlinarith
  · refine (hT st.1).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hQ)
    nlinarith

variable {N : ℕ} {R Rc : Type} [CommRing R] [CommRing Rc] [DecidableEq Rc]

/-- The constant in front of the interpolated bounds. -/
def cBc (C ρB : ℝ) : ℝ := 1 + C + C * (2 * ρB)

/-- The bound of the derivatives. -/
def cMc (M Kb : ℕ → ℝ) (n : ℕ) : ℝ := 2 * Lib.Resolvent.mS (Lib.Resolvent.cC M Kb) (n + 1)

/-- The bound of the normalized coefficients. -/
def cQc (M Kb : ℕ → ℝ) (C ρB δ : ℝ) (n : ℕ) : ℝ := cBc C ρB * Lib.Poly.cL (cMc M Kb n) n δ

theorem cBc_one_le {C ρB : ℝ} (hC : 0 ≤ C) (hρ : 0 ≤ ρB) : 1 ≤ cBc C ρB := by
  unfold cBc; nlinarith [mul_nonneg hC hρ]

theorem bound_le_cMc {M Kb : ℕ → ℝ} {C ρB : ℝ} (hC : 0 ≤ C) (hρ : 0 ≤ ρB) {k n : ℕ} (hk : k ≤ n + 1) {v : ℝ}
    (hv : v ≤ 2 * Lib.Resolvent.cC M Kb k) : v ≤ cBc C ρB * |cMc M Kb n| := by
  have h1 := Lib.Resolvent.le_mS (Lib.Resolvent.cC M Kb) hk
  have h2 : v ≤ |cMc M Kb n| := (hv.trans (by unfold cMc; linarith)).trans (le_abs_self _)
  exact h2.trans (le_mul_of_one_le_left (abs_nonneg _) (cBc_one_le hC hρ))

theorem cQc_nonneg (M Kb : ℕ → ℝ) {C ρB δ : ℝ} (hC : 0 ≤ C) (hρ : 0 ≤ ρB) (hδ : 0 < δ) (n : ℕ) : 0 ≤ cQc M Kb C ρB δ n :=
  mul_nonneg (zero_le_one.trans (cBc_one_le hC hρ)) (Lib.Poly.cL_nonneg _ n δ hδ)

section Norm

variable {L : Lib.Critical.Lat R Rc} {ρB C l δ : ℝ} {M Kb : ℕ → ℝ} {e₀ e₁ : Link R} {F : lp (fun _ : Link Rc => Lie N) ∞ → ℝ}

theorem Ob.bd_beta (hF : Ob L ρB M C l e₀ e₁ F) (hc : Chart N ρB δ Kb) {V₀ : Field Rc (SU N)} (hV : ∀ f, absSU (V₀ f) < δ)
    {n : ℕ} (fs : Fin n → Link Rc) (Xs : Fin n → Lie N) (hX : ∑ i, ‖Xs i‖ ≤ 1) :
    Lib.Resolvent.BD (Lib.Resolvent.cC M Kb) (fun t => F (betaF V₀ fs Xs t)) (Metric.ball 0 δ) :=
  Lib.Resolvent.bd_comp Metric.isOpen_ball Metric.isOpen_ball hF.bd (hc.bd V₀ hV fs Xs hX)
    fun t ht => mem_ball_zero_iff.2 (hc.mem V₀ hV fs Xs hX t ht).1

theorem norm_single_prod {n : ℕ} : ∏ i : Fin n, ‖(Pi.single i 1 : Fin n → ℝ)‖ ≤ 1 :=
  Finset.prod_le_one (fun _ _ => norm_nonneg _) fun i _ => by rw [Pi.norm_single, norm_one]

/-- The decay in the distance of the anchors. -/
theorem Ob.coeff_anchor (hF : Ob L ρB M C l e₀ e₁ F) (hC : 0 ≤ C) (hl : 0 ≤ l) (hρ : 0 ≤ ρB) (hc : Chart N ρB δ Kb)
    {V₀ : Field Rc (SU N)} (hV : ∀ f, absSU (V₀ f) < δ) {n : ℕ} (fs : Fin n → Link Rc) (Xs : Fin n → Lie N)
    (hX : ∑ i, ‖Xs i‖ ≤ 1) :
    |iteratedFDeriv ℝ n (fun t => F (betaF V₀ fs Xs t)) 0 fun i => Pi.single i 1| ≤
      cQc M Kb C ρB δ n * Real.exp (-(l * L.d e₀ e₁ / 2 ^ n)) := by
  have hb := hF.bd_beta hc hV fs Xs hX
  have hB := cBc_one_le hC hρ
  have h1 := Lib.Poly.interp_CritCoeff (M := cMc M Kb n) n (x₀ := (0 : Fin n → ℝ)) hc.pos (mul_nonneg hl (L.pd.nonneg e₀ e₁))
    (zero_le_one.trans hB) hb.smooth (fun t ht => ?_) fun k hk t ht => ?_
  · refine ((ContinuousMultilinearMap.le_opNorm _ _).trans (mul_le_of_le_one_right (norm_nonneg _)
      norm_single_prod)).trans h1
  · refine (hF.dec _ (hc.mem V₀ hV fs Xs hX t ht).1).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    unfold cBc; nlinarith [mul_nonneg hC hρ]
  · have h2 := hb.bound k t ht
    exact bound_le_cMc hC hρ hk (h2.trans (by linarith [(norm_nonneg _).trans h2]))

/-- The decay in the distance of a coarse link from the anchor. -/
theorem Ob.coeff_slot (hF : Ob L ρB M C l e₀ e₁ F) (hC : 0 ≤ C) (hl : 0 ≤ l) (hρ : 0 ≤ ρB) (hc : Chart N ρB δ Kb)
    {V₀ : Field Rc (SU N)} (hV : ∀ f, absSU (V₀ f) < δ) {n : ℕ} (fs : Fin n → Link Rc) (Xs : Fin n → Lie N)
    (hX : ∑ i, ‖Xs i‖ ≤ 1) (i : Fin n) :
    |iteratedFDeriv ℝ n (fun t => F (betaF V₀ fs Xs t)) 0 fun i => Pi.single i 1| ≤
      cQc M Kb C ρB δ n * Real.exp (-(l * L.d e₀ (L.rdQ (fs i) lk1) / 2 ^ n)) := by
  have hb := hF.bd_beta hc hV fs Xs hX
  set g : (Fin n → ℝ) → ℝ := fun t => F (betaF V₀ fs Xs t)
  have hst : ∀ t ∈ Metric.ball (0 : Fin n → ℝ) δ, Lib.Critical.offL i t ∈ Metric.ball (0 : Fin n → ℝ) δ := fun t ht =>
    mem_ball_zero_iff.2 (((Lib.Critical.offL i).le_of_opNorm_le (norm_offL_le i) t).trans_lt
      (by rw [one_mul]; exact mem_ball_zero_iff.1 ht))
  have hb2 : Lib.Resolvent.BD (Lib.Resolvent.cC M Kb) (fun t => g (Lib.Critical.offL i t)) (Metric.ball 0 δ) := hb.comp_clm Metric.isOpen_ball _ (norm_offL_le i) hst
  have hB := cBc_one_le hC hρ
  have h0 : (0 : Fin n → ℝ) ∈ Metric.ball (0 : Fin n → ℝ) δ := Metric.mem_ball_self hc.pos
  have hsub : ∀ k, ∀ t ∈ Metric.ball (0 : Fin n → ℝ) δ, iteratedFDeriv ℝ k (fun t => g t - g (Lib.Critical.offL i t)) t =
      iteratedFDeriv ℝ k g t - iteratedFDeriv ℝ k (fun t => g (Lib.Critical.offL i t)) t := fun k t ht =>
    iteratedFDeriv_sub_apply (hb.contDiffAt Metric.isOpen_ball ht k) (hb2.contDiffAt Metric.isOpen_ball ht k)
  have h1 := Lib.Poly.interp_CritCoeff (M := cMc M Kb n) n (x₀ := (0 : Fin n → ℝ)) hc.pos
    (mul_nonneg hl (L.pd.nonneg e₀ (L.rdQ (fs i) lk1))) (zero_le_one.trans hB) (hb.smooth.sub hb2.smooth)
    (fun t ht => ?_) fun k hk t ht => ?_
  · have h2 : iteratedFDeriv ℝ n (fun t => g (Lib.Critical.offL i t)) 0 (fun i => Pi.single i 1) = 0 := by
      have h3 := Lib.Taylor.iteratedFDeriv_comp_clm_at (Lib.Critical.offL i) (x := (0 : Fin n → ℝ))
        (by rw [map_zero]; exact hb.contDiffAt Metric.isOpen_ball h0 n) le_rfl
      change iteratedFDeriv ℝ n (g ∘ Lib.Critical.offL i) 0 _ = 0
      rw [h3, ContinuousMultilinearMap.compContinuousLinearMap_apply]
      refine ContinuousMultilinearMap.map_coord_zero _ i ?_
      funext j
      by_cases hj : j = i
      · rw [hj, offL_same]; rfl
      · rw [offL_ne hj, Pi.single_eq_of_ne hj]; rfl
    have h4 := hsub n 0 h0
    have h5 : iteratedFDeriv ℝ n g 0 (fun i => Pi.single i 1) =
        iteratedFDeriv ℝ n (fun t => g t - g (Lib.Critical.offL i t)) 0 fun i => Pi.single i 1 := by
      rw [h4, sub_apply, h2, sub_zero]
    rw [h5]
    exact ((ContinuousMultilinearMap.le_opNorm _ _).trans (mul_le_of_le_one_right (norm_nonneg _)
      norm_single_prod)).trans h1
  · have hm1 := (hc.mem V₀ hV fs Xs hX t ht).1
    have hm2 := (hc.mem V₀ hV fs Xs hX _ (hst t ht)).1
    set w := l * L.d e₀ (L.rdQ (fs i) lk1)
    have h6 := hF.loc (2 * ρB * Real.exp (-w)) (mul_nonneg (by linarith) (Real.exp_pos _).le) _ _ hm1 hm2 fun f => by
      by_cases hf : f = fs i
      · rw [hf, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        refine (Lib.Critical.norm_coord_le _ _).trans ((norm_sub_le _ _).trans (by linarith))
      · rw [hc.sub_eq_zero hV hX ht (hst t ht) fun j hj => (offL_ne (fun hji => hf (by rw [← hj, hji])) t).symm, norm_zero]
        exact mul_nonneg (mul_nonneg (by linarith) (Real.exp_pos _).le) (Real.exp_pos _).le
    refine h6.trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    unfold cBc; linarith
  · rw [hsub k t ht]
    refine bound_le_cMc hC hρ hk ((norm_sub_le _ _).trans ?_)
    linarith [hb.bound k t ht, hb2.bound k t ht]

end Norm

section Scale

/-- The normalized directions. -/
def nrmX {n : ℕ} (Ys : Fin n → Lie N) (i : Fin n) : Lie N := ((n : ℝ) * ‖Ys i‖)⁻¹ • Ys i

theorem nrmX_smul {n : ℕ} (Ys : Fin n → Lie N) (i : Fin n) : ((n : ℝ) * ‖Ys i‖) • nrmX Ys i = Ys i := by
  unfold nrmX
  by_cases h0 : Ys i = 0
  · rw [h0, smul_zero, smul_zero]
  · have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (Fin.pos i).ne'
    rw [smul_smul, mul_inv_cancel₀ (mul_ne_zero hn (norm_ne_zero_iff.2 h0)), one_smul]

theorem sum_nrmX_le {n : ℕ} (Ys : Fin n → Lie N) : ∑ i, ‖nrmX Ys i‖ ≤ 1 := by
  have h1 : ∀ i, ‖nrmX Ys i‖ ≤ (n : ℝ)⁻¹ := fun i => by
    unfold nrmX
    rw [norm_smul, norm_inv, norm_mul, norm_norm, Real.norm_natCast, mul_inv, mul_assoc]
    exact mul_le_of_le_one_right (by positivity) (inv_mul_le_one)
  refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_inv_le_one

/-- The scaling of the parameters. -/
def sclL {n : ℕ} (a : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun j => a j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j

theorem sclL_apply {n : ℕ} (a t : Fin n → ℝ) (j : Fin n) : sclL a t j = a j * t j := rfl

theorem sclL_single {n : ℕ} (a : Fin n → ℝ) (i : Fin n) : sclL a (Pi.single i 1) = a i • (Pi.single i 1 : Fin n → ℝ) := by
  funext j
  rw [sclL_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hj : j = i
  · rw [hj]
  · rw [Pi.single_eq_of_ne hj, mul_zero, mul_zero]

omit [CommRing Rc] in
theorem dir_scale {n : ℕ} (fs : Fin n → Link Rc) (Ys : Fin n → Lie N) (t : Fin n → ℝ) :
    ∑ i, t i • atLink (fs i) (Ys i) = ∑ i, (sclL (fun i => (n : ℝ) * ‖Ys i‖) t) i • atLink (fs i) (nrmX Ys i) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  funext f
  rw [Pi.smul_apply, Pi.smul_apply, sclL_apply]
  by_cases hf : f = fs i
  · rw [hf, atLink, atLink, Pi.single_eq_same, Pi.single_eq_same, mul_comm, mul_smul, nrmX_smul]
  · rw [atLink, atLink, Pi.single_eq_of_ne hf, Pi.single_eq_of_ne hf, smul_zero, smul_zero]

/-- **The coefficients in terms of the normalized directions.** -/
theorem dirDeriv_eq {c₁ : ℝ} (h : Lib.Critical.SUFacts N c₁) {ρB δ : ℝ} {Kb Mg : ℕ → ℝ} (hc : Chart N ρB δ Kb) {𝓕 : Field Rc (SU N) → ℝ}
    {F : lp (fun _ : Link Rc => Lie N) ∞ → ℝ} {r' : ℝ} (hF : ∀ V, (∀ f, absSU (V f) ≤ r') → 𝓕 V = F (Lib.Critical.logC V))
    {V₀ : Field Rc (SU N)} (hV : ∀ f, absSU (V₀ f) < r') {n : ℕ} (fs : Fin n → Link Rc) (Ys : Fin n → Lie N)
    (hb : Lib.Resolvent.BD Mg (fun t => F (betaF V₀ fs (nrmX Ys) t)) (Metric.ball 0 δ)) :
    dirDeriv (coarseChart 𝓕 V₀) 0 fs Ys = (∏ i, ((n : ℝ) * ‖Ys i‖)) *
      iteratedFDeriv ℝ n (fun t => F (betaF V₀ fs (nrmX Ys) t)) 0 fun i => Pi.single i 1 := by
  set a : Fin n → ℝ := fun i => (n : ℝ) * ‖Ys i‖
  have e1 : (fun t : Fin n → ℝ => coarseChart 𝓕 V₀ (0 + ∑ i, t i • atLink (fs i) (Ys i))) =ᶠ[𝓝 0]
      (fun t => F (betaF V₀ fs (nrmX Ys) t)) ∘ sclL a := by
    filter_upwards [Lib.Critical.slice_ball h hV fs Ys] with t ht
    rw [zero_add]
    change 𝓕 (expMul _ V₀) = F (Lib.Critical.logC (expMul (∑ i, (sclL a t) i • atLink (fs i) (nrmX Ys i)) V₀))
    rw [hF _ ht, dir_scale]
  unfold dirDeriv
  rw [(Filter.EventuallyEq.iteratedFDeriv ℝ e1 n).eq_of_nhds, Lib.Taylor.iteratedFDeriv_comp_clm_at (sclL a)
    (by rw [map_zero]; exact hb.contDiffAt Metric.isOpen_ball (Metric.mem_ball_self hc.pos) n) le_rfl, map_zero,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  simp only [sclL_single]
  rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul]

end Scale

/-- The bound of the coefficients. -/
def cCf (M Kb : ℕ → ℝ) (C ρB δ l a : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) ^ n * (cQc M Kb C ρB δ n * Real.exp (l / 2 ^ n * a))

/-- **Exponentially decaying coefficients.** -/
theorem coeff_bound [CoordAbs Rc] {L : Lib.Critical.Lat R Rc} {ρB C l δ a r' c₁ : ℝ} {M Kb : ℕ → ℝ} {e₀ e₁ : Link R}
    {F : lp (fun _ : Link Rc => Lie N) ∞ → ℝ} (h : Lib.Critical.SUFacts N c₁) (hF : Ob L ρB M C l e₀ e₁ F) (hC : 0 ≤ C) (hl : 0 ≤ l)
    (hρ : 0 ≤ ρB) (hc : Chart N ρB δ Kb) (hδ : δ < c₁) (hpd : Lib.Resolvent.PDist fun x y : Pt Rc => (pdist x y : ℝ))
    {𝓕 : Field Rc (SU N) → ℝ} (hr : r' ≤ δ) (h𝓕 : ∀ V, (∀ f, absSU (V f) ≤ r') → 𝓕 V = F (Lib.Critical.logC V))
    {V₀ : Field Rc (SU N)} (hV : ∀ f, absSU (V₀ f) < r') (x : Pt Rc) {m : ℕ} (hm : 0 < m) (xs : Fin m → Pt Rc)
    (hx : ∀ j, (pdist x (xs j) : ℝ) ≤ L.d e₀ e₁ + a)
    (hf : ∀ f : Link Rc, (pdist x f.1 : ℝ) ≤ L.d e₀ (L.rdQ f lk1) + a) (n : ℕ) :
    CoeffBound (coarseChart 𝓕 V₀) 0 xs n (l / 2 ^ n / 2) (cCf M Kb C ρB δ l a n) := by
  have hVδ : ∀ f, absSU (V₀ f) < δ := fun f => (hV f).trans_le hr
  refine ⟨fun k es Xs => ?_, fun fs Ys => ?_⟩
  · have h1 := Lib.Critical.slice_smooth h (hr.trans_lt hδ) hV es Xs
    have h2 : ‖Lib.Critical.logC (expMul (∑ i, (0 : Fin k → ℝ) i • atLink (es i) (Xs i)) V₀)‖ < ρB := by
      have h3 := (hc.mem V₀ hVδ (k := 0) Fin.elim0 Fin.elim0 (by simp) 0 (Metric.mem_ball_self hc.pos)).1
      unfold betaF at h3
      have e1 : ∑ i, (0 : Fin k → ℝ) i • atLink (es i) (Xs i) = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [Pi.zero_apply, zero_smul]
      rw [e1]
      simpa using h3
    have hF1 := hF.bd.contDiffAt Metric.isOpen_ball (mem_ball_zero_iff.2 h2) n
    have h1' := h1.of_le (show ((n : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) by exact_mod_cast le_top)
    have h4 := ContDiffAt.comp (g := F)
      (f := fun t : Fin k → ℝ => Lib.Critical.logC (expMul (∑ i, t i • atLink (es i) (Xs i)) V₀)) (0 : Fin k → ℝ) hF1 h1'
    refine h4.congr_of_eventuallyEq ?_
    filter_upwards [Lib.Critical.slice_ball h hV es Xs] with t ht
    rw [zero_add]
    exact h𝓕 _ ht
  · have hb := hF.bd_beta hc hVδ fs (nrmX Ys) (sum_nrmX_le Ys)
    rw [dirDeriv_eq h hc h𝓕 hV fs Ys hb, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun i _ => by positivity),
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hp : (0 : ℝ) < 2 ^ n := by positivity
    have h5 := diam_bound hpd (m := m + n) (by omega) x (Fin.append xs fun i => (fs i).1)
      (Fin.append (fun _ => L.d e₀ e₁) fun i => L.d e₀ (L.rdQ (fs i) lk1)) (a := a) (l := l / 2 ^ n)
      (T := |iteratedFDeriv ℝ n (fun t => F (betaF V₀ fs (nrmX Ys) t)) 0 fun i => Pi.single i 1|)
      (Q := cQc M Kb C ρB δ n) (by positivity) (cQc_nonneg M Kb hC hρ hc.pos n)
      (fun j => by
        refine Fin.addCases (fun j => ?_) (fun i => ?_) j
        · rw [Fin.append_left, Fin.append_left]; exact hx j
        · rw [Fin.append_right, Fin.append_right]; exact hf _)
      (fun j => by
        refine Fin.addCases (fun j => ?_) (fun i => ?_) j
        · rw [Fin.append_left, div_mul_eq_mul_div]
          exact hF.coeff_anchor hC hl hρ hc hVδ fs _ (sum_nrmX_le Ys)
        · rw [Fin.append_right, div_mul_eq_mul_div]
          exact hF.coeff_slot hC hl hρ hc hVδ fs _ (sum_nrmX_le Ys) i)
    have hP : (0 : ℝ) ≤ (n : ℝ) ^ n * ∏ i, ‖Ys i‖ := mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => norm_nonneg _)
    refine (mul_le_mul_of_nonneg_left h5 hP).trans (le_of_eq ?_)
    unfold cCf; ring

end YMFlow.M2.Proofs.CritCoeff
