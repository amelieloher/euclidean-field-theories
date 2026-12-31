import YMFlowBridge.Statements.Admissible
import YM.Gauge.Chart
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
Grouping by support preserves locality, smoothness and the weighted derivative bounds.
-/

noncomputable section

open YMFlow Filter Set
open scoped NNReal Topology ContDiff Matrix.Norms.Frobenius

namespace Bridge.T10_2c2

private def coord (n : ℕ) : (G n).Color →ₗ[ℝ] Lie (n + 2) where
  toFun c := ⟨(G n).colorMat c, YM.HS.SU.mem.mp ((G n).colorMat_mem c)⟩
  map_add' c d := Subtype.ext (map_add _ c d)
  map_smul' r c := Subtype.ext (map_smul _ r c)

private theorem exp_coord (n : ℕ) (c : (G n).Color) :
    toEl (expSU (coord n c)) = (G n).lieExp c := by
  apply (G n).mat_injective
  rw [YM.Gauge.mat_lieExp, mat_toEl]
  rfl

private theorem chart_smooth {n : ℕ} {X : Finset (Link ℤ)}
    {f : Field ℤ (SU (n + 2)) → ℝ} (hf : IsCk ∞ f X) (U : Field ℤ (SU (n + 2))) :
    ContDiff ℝ ∞ (chart f X U) := by
  classical
  rw [contDiff_iff_contDiffAt]
  intro a
  let V := expMul (extendZero X a) U
  let q (b : X → Lie (n + 2)) (e : X) :=
    toEl (expSU (b e)) * (toEl (expSU (a e)))⁻¹
  have qa (e : X) : q a e = 1 := mul_inv_cancel _
  have qs (e : X) : ContDiff ℝ ∞ (fun b => (G n).mat (q b e)) := by
    change ContDiff ℝ ∞ (fun (b : X → Lie (n + 2)) => (NormedSpace.exp : (G n).Mat → (G n).Mat) (Lie.mat (b e)) *
      (G n).mat ((toEl (expSU (a e)))⁻¹))
    let L : Lie (n + 2) →ₗ[ℝ] (G n).Mat :=
      { toFun := Lie.mat, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    exact (((G n).contDiff_exp.of_le le_top).comp
      (L.toContinuousLinearMap.contDiff.comp (contDiff_apply ℝ _ e))).mul contDiff_const
  have qc (e : X) : Continuous (q · e) := by
    apply ((G n).continuous_mat.isClosedEmbedding (G n).mat_injective).isEmbedding.continuous_iff.mpr
    exact (qs e).continuous
  let p (b : X → Lie (n + 2)) (e : X) := coord n ((G n).plog ((G n).mat (q b e)))
  have pa : p a = 0 := by
    ext e
    simp [p, qa]
  have ps : ContDiffAt ℝ ∞ p a := by
    apply contDiffAt_pi.mpr
    intro e
    have hp : ContDiffAt ℝ ∞ (G n).plog ((G n).mat (q a e)) := by
      rw [qa]
      simpa using (G n).plog_diff.of_le (show (∞ : WithTop ℕ∞) ≤ ω from le_top)
    have hcomp : ContDiffAt ℝ ∞ (fun b => (G n).plog ((G n).mat (q b e))) a :=
      hp.comp (g := (G n).plog) a (qs e).contDiffAt
    exact (coord n).toContinuousLinearMap.contDiff.contDiffAt.comp a hcomp
  have he : ∀ᶠ b in 𝓝 a, ∀ e : X, (G n).lieExp ((G n).plog ((G n).mat (q b e))) = q b e := by
    rw [Filter.eventually_all]
    intro e
    have h := (qc e).continuousAt (x := a)
    rw [ContinuousAt, qa] at h
    exact h.eventually (G n).plog_right
  have hs := (hf V)
  change ContDiffAt ℝ ∞ (chart f X V) 0 at hs
  rw [← pa] at hs
  apply (hs.comp a ps).congr_of_eventuallyEq
  filter_upwards [he] with b hb
  change f (expMul (extendZero X b) U) = f (expMul (extendZero X (p b)) V)
  congr 1
  funext e
  by_cases hm : e ∈ X
  · let i : X := ⟨e, hm⟩
    have h := hb i
    rw [← exp_coord] at h
    apply (elEquiv n).injective
    simp only [elEquiv, MulEquiv.coe_mk, Equiv.coe_fn_mk, expMul, extendZero, hm, dif_pos, V]
    change toEl (expSU (b i) * U e) = toEl (expSU (p b i) * (expSU (a i) * U e))
    simp only [toEl_mul, p, h, q, mul_assoc, inv_mul_cancel_left]
  · simp [expMul, extendZero, hm, V, expSU, show (0 : Lie (n + 2)).mat = 0 from rfl]


private theorem series_on_ball {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ι → E → ℝ} {j : ℕ} {r : ℝ} (hr : 0 < r)
    (hg : ∀ i, ContDiff ℝ ∞ (g i)) {v : ℕ → ι → ℝ}
    (hv : ∀ k ≤ j, Summable (v k))
    (hb : ∀ k ≤ j, ∀ i x, x ∈ Metric.ball (0 : E) r →
      ‖iteratedFDeriv ℝ k (g i) x‖ ≤ v k i) :
    ContDiffAt ℝ j (fun x => ∑' i, g i x) 0 ∧
      iteratedFDeriv ℝ j (fun x => ∑' i, g i x) 0 = ∑' i, iteratedFDeriv ℝ j (g i) 0 := by
  let s := Metric.ball (0 : E) r
  let G := fun x => ∑' i, g i x
  let D := fun (k : ℕ) (x : E) => ∑' i, iteratedFDeriv ℝ k (g i) x
  have hs : IsOpen s := Metric.isOpen_ball
  have h0 : (0 : E) ∈ s := Metric.mem_ball_self hr
  have hd (k : ℕ) (hk : k < j) (x : E) (hx : x ∈ s) :
      HasFDerivAt (D k) (∑' i, fderiv ℝ (iteratedFDeriv ℝ k (g i)) x) x := by
    have hbound (i : ι) (y : E) (hy : y ∈ s) :
        ‖fderiv ℝ (iteratedFDeriv ℝ k (g i)) y‖ ≤ v (k + 1) i := by
      simpa only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply,
        LinearIsometryEquiv.norm_map] using hb (k + 1) hk i y hy
    exact hasFDerivAt_tsum_of_isPreconnected (hv (k + 1) hk) hs
      (convex_ball (0 : E) r).isPreconnected
      (fun i y _ => ((hg i).differentiable_iteratedFDeriv (WithTop.coe_lt_coe.mpr (ENat.coe_lt_top _))).differentiableAt.hasFDerivAt)
      hbound h0 (.of_norm_bounded (hv k hk.le) fun i => hb k hk.le i 0 h0) hx
  have he (k : ℕ) (hk : k ≤ j) : EqOn (iteratedFDeriv ℝ k G) (D k) s := by
    induction k with
    | zero =>
      intro x _
      simp only [G, D, iteratedFDeriv_zero_eq_comp, Function.comp_apply]
      exact (continuousMultilinearCurryFin0 ℝ E ℝ).symm.toContinuousLinearEquiv.map_tsum
    | succ k ih =>
      intro x hx
      have hh := (hd k hk x hx).congr_of_eventuallyEq
        (Filter.eventuallyEq_iff_exists_mem.mpr ⟨s, hs.mem_nhds hx, ih (Nat.le_of_succ_le hk)⟩)
      simp only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, hh.fderiv, D]
      exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) ℝ).symm.toContinuousLinearEquiv.map_tsum
  refine ⟨?_, he j le_rfl h0⟩
  apply ContDiffOn.contDiffAt _ (hs.mem_nhds h0)
  rw [contDiffOn_nat_iff_continuousOn_differentiableOn hs.uniqueDiffOn]
  constructor
  · intro k hk
    refine (continuousOn_tsum (fun i => ((hg i).continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)).continuousOn)
      (hv k hk) (hb k hk)).congr ?_
    exact (iteratedFDerivWithin_of_isOpen k hs).trans (he k hk)
  · intro k hk
    have hD : DifferentiableOn ℝ (D k) s :=
      fun x hx => (hd k hk x hx).differentiableAt.differentiableWithinAt
    apply hD.congr
    exact (iteratedFDerivWithin_of_isOpen k hs).trans (he k hk.le)


open scoped ENNReal

private theorem centre_le {N : ℕ} (f : Field ℤ (SU N) → ℝ) (X : Finset (Link ℤ))
    (U : Field ℤ (SU N)) {k j : ℕ} (hk : k ≤ j) :
    (‖derivX f X U k‖₊ : ℝ≥0∞) ≤ cNorm f X j :=
  (le_iSup (fun V => (‖derivX f X V k‖₊ : ℝ≥0∞)) U).trans
    (le_iSup₂_of_le k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) le_rfl)

private theorem common_radius (r : ℕ → ℝ) (hr : ∀ k, 0 < r k) (j : ℕ) :
    ∃ d : ℝ, 0 < d ∧ ∀ k ≤ j, d ≤ r k := by
  induction j with
  | zero => exact ⟨r 0, hr 0, fun k hk => by rw [Nat.eq_zero_of_le_zero hk]⟩
  | succ j ih =>
    obtain ⟨d, hd, hle⟩ := ih
    refine ⟨min d (r (j + 1)), lt_min hd (hr _), fun k hk => ?_⟩
    rcases Nat.lt_or_eq_of_le hk with h | rfl
    · exact (min_le_left ..).trans (hle k (Nat.le_of_lt_succ h))
    · exact min_le_right ..

private theorem fibre_series (h0 : T10_0.Stmt) {n : ℕ} {ι : Type}
    {X : Finset (Link ℤ)} {f : ι → Field ℤ (SU (n + 2)) → ℝ}
    (hf : ∀ i, IsCk ∞ (f i) X)
    (hfin : ∀ j, (∑' i, cNorm (f i) X j) ≠ ⊤)
    (U : Field ℤ (SU (n + 2))) (j : ℕ) :
    ContDiffAt ℝ j (chart (fun V => ∑' i, f i V) X U) 0 ∧
      derivX (fun V => ∑' i, f i V) X U j = ∑' i, derivX (f i) X U j := by
  choose r hr K hK using fun k => h0 (n + 2) k (by omega)
  obtain ⟨d, hd, hle⟩ := common_radius r hr j
  let v (k : ℕ) (i : ι) := (max (K k) 0 * (k + 1)) * (cNorm (f i) X j).toReal
  have hs : Summable (fun i => (cNorm (f i) X j).toReal) := ENNReal.summable_toReal (hfin j)
  apply series_on_ball hd (fun i => chart_smooth (hf i) U) (v := v)
    (fun k _ => hs.mul_left (max (K k) 0 * (k + 1)))
  intro k hk i a ha
  have hcentre (l : ℕ) (hl : l ∈ Finset.range (k + 1)) :
      ‖derivX (f i) X (expMul (extendZero X a) U) l‖ ≤ (cNorm (f i) X j).toReal := by
    have hl' : l ≤ j := (Nat.le_of_lt_succ (Finset.mem_range.mp hl)).trans hk
    exact ENNReal.toReal_mono (ENNReal.ne_top_of_tsum_ne_top (hfin j) i)
      (centre_le (f i) X _ hl')
  have ha' : ‖a‖ ≤ r k :=
    (show ‖a‖ < d by simpa [Metric.mem_ball, dist_zero_right] using ha).le.trans (hle k hk)
  refine (hK k X (f i) U a ha' ((hf i _).of_le (by exact_mod_cast le_top))).trans ?_
  have hsum := Finset.sum_le_sum (fun l hl => hcentre l hl)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hsum
  calc
    _ ≤ max (K k) 0 * ∑ l ∈ Finset.range (k + 1),
        ‖derivX (f i) X (expMul (extendZero X a) U) l‖ :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (Finset.sum_nonneg fun l _ => norm_nonneg (derivX (f i) X (expMul (extendZero X a) U) l))
    _ ≤ _ := by
      unfold v
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hsum (le_max_right _ _)

private theorem fibre_norm {N : ℕ} {ι : Type} {X : Finset (Link ℤ)}
    {f : ι → Field ℤ (SU N) → ℝ} {j : ℕ}
    (hfin : (∑' i, cNorm (f i) X j) ≠ ⊤)
    (he : ∀ U k, k ≤ j →
      derivX (fun V => ∑' i, f i V) X U k = ∑' i, derivX (f i) X U k) :
    cNorm (fun V => ∑' i, f i V) X j ≤ ∑' i, cNorm (f i) X j := by
  conv_lhs => unfold cNorm supDeriv
  refine iSup_le fun k => iSup_le fun hk => iSup_le fun U => ?_
  have hkj := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  rw [he U k hkj]
  have hs := ENNReal.hasSum_toReal hfin
  have hb (i : ι) : ‖derivX (f i) X U k‖ ≤ (cNorm (f i) X j).toReal :=
    ENNReal.toReal_mono (ENNReal.ne_top_of_tsum_ne_top hfin i) (centre_le (f i) X U hkj)
  let D (i : ι) := derivX (f i) X U k
  have hn : Summable (fun i => ‖D i‖) :=
    hs.summable.of_nonneg_of_le (fun i => norm_nonneg (D i)) hb
  have hnorm : ‖∑' i, D i‖ ≤ ∑' i, ‖D i‖ := norm_tsum_le_tsum_norm (f := D) hn
  have hmono : (∑' i, ‖D i‖) ≤ ∑' i, (cNorm (f i) X j).toReal :=
    hn.tsum_le_tsum hb hs.summable
  calc
    _ = ENNReal.ofReal ‖∑' i, D i‖ :=
      (ENNReal.ofReal_eq_coe_nnreal (norm_nonneg (∑' i, D i))).symm
    _ ≤ ENNReal.ofReal (∑' i, (cNorm (f i) X j).toReal) :=
      ENNReal.ofReal_le_ofReal (hnorm.trans hmono)
    _ = _ := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => ENNReal.toReal_nonneg) hs.summable]
      exact tsum_congr fun i => ENNReal.ofReal_toReal (ENNReal.ne_top_of_tsum_ne_top hfin i)

theorem proof (h0 : T10_0.Stmt) : T10_2c2.Stmt := by
  classical
  intro N hN T c Cj f S hc F
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  let I (X : Finset (Link ℤ)) := {t : T // S t = X}
  let g (X : Finset (Link ℤ)) (i : I X) := f i.1
  let a (X : Finset (Link ℤ)) (V : Field ℤ (SU (n + 2))) := ∑' i : I X, g X i V
  let w (X : Finset (Link ℤ)) := ENNReal.ofReal (Real.exp (c * dOrigin X))
  have hw (X : Finset (Link ℤ)) : 1 ≤ w X := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (mul_nonneg hc.le (by positivity)))
  have hweight (j : ℕ) :
      (∑' X, w X * ∑' i : I X, cNorm (g X i) X j) ≤ ENNReal.ofReal (Cj j) := by
    simp_rw [← ENNReal.tsum_mul_left]
    have h := ENNReal.tsum_fiberwise (fun t => w (S t) * cNorm (f t) (S t) j) S
    refine le_trans ?_ (F.summable j)
    rw [← h]
    apply ENNReal.tsum_le_tsum
    intro X
    change (∑' i : I X, _) ≤ ∑' i : I X, _
    apply ENNReal.tsum_le_tsum
    intro i
    dsimp [g]
    rw [i.property]
  have hfin (X : Finset (Link ℤ)) (j : ℕ) : (∑' i : I X, cNorm (g X i) X j) ≠ ⊤ := by
    apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    calc
      _ ≤ w X * ∑' i : I X, cNorm (g X i) X j := by
        simpa only [one_mul] using mul_le_mul_left (hw X) (∑' i : I X, cNorm (g X i) X j)
      _ ≤ _ := (ENNReal.le_tsum (f := fun Y => w Y * ∑' i : I Y, cNorm (g Y i) Y j) X).trans (hweight j)
  have hs (X : Finset (Link ℤ)) (i : I X) : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) (g X i) X := by
    simpa only [i.property] using F.smooth i.1
  refine ⟨⟨hc, a, ?_, ?_, ?_, ?_⟩, rfl⟩
  · intro X U V hUV
    exact tsum_congr fun i => F.dep i.1 U V (by simpa only [i.property] using hUV)
  · intro X U
    exact contDiffAt_infty.mpr fun j => (fibre_series h0 (hs X) (hfin X) U j).1
  · intro X U k
    exact tsum_congr fun i => F.gauge i.1 U k
  · intro j
    refine (ENNReal.tsum_le_tsum fun X => mul_le_mul_right ?_ (w X)).trans (hweight j)
    exact fibre_norm (hfin X j) (fun U k _ => (fibre_series h0 (hs X) (hfin X) U k).2)

end Bridge.T10_2c2
