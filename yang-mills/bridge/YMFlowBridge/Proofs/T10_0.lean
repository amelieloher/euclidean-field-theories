import YMFlowBridge.Statements.Admissible
import YM.Gauge.Chart
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Proof of T10.0 (chart transfer)

The change of chart `exp(a + h) U = exp(Θ(h, a)) exp(a) U` with `Θ(h, y) = log(exp(y + h) exp(y)⁻¹)` acts link by link; `Θ` is
analytic near `h = 0` (OpenAI's `plog`), so its derivatives at `h = 0` are bounded for `‖y‖ ≤ 1`, independently of the set `X`.
Faà di Bruno (`norm_iteratedFDerivWithin_comp_le`) then bounds the derivatives of the chart at `a` by those at the centre.

-/

noncomputable section

open YMFlow Filter Set
open scoped NNReal Topology ContDiff Matrix.Norms.Frobenius

namespace Bridge.T10_0

/-! ### The local logarithm -/

private def coord (n : ℕ) : (G n).Color →ₗ[ℝ] Lie (n + 2) where
  toFun c := ⟨(G n).colorMat c, YM.HS.SU.mem.mp ((G n).colorMat_mem c)⟩
  map_add' c d := Subtype.ext (map_add _ c d)
  map_smul' r c := Subtype.ext (map_smul _ r c)

private theorem exp_coord (n : ℕ) (c : (G n).Color) :
    toEl (expSU (coord n c)) = (G n).lieExp c := by
  apply (G n).mat_injective
  rw [YM.Gauge.mat_lieExp, mat_toEl]
  rfl

private theorem expSU_zero (n : ℕ) : expSU (0 : Lie (n + 2)) = 1 := by
  apply Subtype.ext
  simp [expSU, show (0 : Lie (n + 2)).mat = 0 from rfl]

/-- `exp(y + h) exp(y)⁻¹`, as an element of OpenAI's group. -/
private def qq (n : ℕ) (p : Lie (n + 2) × Lie (n + 2)) : (G n).El :=
  toEl (expSU (p.2 + p.1)) * (toEl (expSU p.2))⁻¹

private theorem qq_zero (n : ℕ) (y : Lie (n + 2)) : qq n (0, y) = 1 := by
  simp [qq]

private theorem qq_mat (n : ℕ) (p : Lie (n + 2) × Lie (n + 2)) :
    (G n).mat (qq n p) =
      (NormedSpace.exp : (G n).Mat → (G n).Mat) (Lie.mat (p.2 + p.1)) *
        star ((NormedSpace.exp : (G n).Mat → (G n).Mat) (Lie.mat p.2)) := by
  simp only [qq, (G n).mat_mul, (G n).mat_inv, mat_toEl]
  rfl

private theorem qq_smooth (n : ℕ) : ContDiff ℝ ω (fun p => (G n).mat (qq n p)) := by
  simp only [qq_mat]
  let L : Lie (n + 2) →ₗ[ℝ] (G n).Mat :=
    { toFun := Lie.mat, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hL : ContDiff ℝ ω (fun z : Lie (n + 2) => (NormedSpace.exp : (G n).Mat → (G n).Mat) (Lie.mat z)) :=
    (G n).contDiff_exp.comp L.toContinuousLinearMap.contDiff
  refine (hL.comp (contDiff_snd.add contDiff_fst)).mul ?_
  exact (show (G n).Mat ≃L[ℝ] (G n).Mat from starL ℝ).contDiff.comp (hL.comp contDiff_snd)

private theorem qq_cont (n : ℕ) : Continuous (qq n) := by
  apply ((G n).continuous_mat.isClosedEmbedding (G n).mat_injective).isEmbedding.continuous_iff.mpr
  exact (qq_smooth n).continuous

/-- The local logarithm `Θ(h, y) = log(exp(y + h) exp(y)⁻¹)`. -/
private def Th (n : ℕ) (p : Lie (n + 2) × Lie (n + 2)) : Lie (n + 2) :=
  coord n ((G n).plog ((G n).mat (qq n p)))

private theorem Th_zero (n : ℕ) (y : Lie (n + 2)) : Th n (0, y) = 0 := by
  simp [Th, qq_zero]

private theorem Th_diff (n : ℕ) (y : Lie (n + 2)) : ContDiffAt ℝ ω (Th n) (0, y) := by
  have hp : ContDiffAt ℝ ω (G n).plog ((G n).mat (qq n (0, y))) := by
    rw [qq_zero]
    simpa using (G n).plog_diff
  have h2 : ContDiffAt ℝ ω (fun p => (G n).plog ((G n).mat (qq n p))) (0, y) :=
    ContDiffAt.comp (g := (G n).plog) (0, y) hp (qq_smooth n).contDiffAt
  exact ((coord n).toContinuousLinearMap.contDiff.contDiffAt (x := (G n).plog ((G n).mat (qq n (0, y))))).comp
    (0, y) h2

private theorem Th_exp (n : ℕ) (y : Lie (n + 2)) :
    ∀ᶠ h in 𝓝 (0 : Lie (n + 2)), expSU (Th n (h, y)) * expSU y = expSU (y + h) := by
  have hc : Continuous fun h : Lie (n + 2) => qq n (h, y) :=
    (qq_cont n).comp (continuous_id.prodMk continuous_const)
  have h0 := hc.continuousAt (x := 0)
  rw [ContinuousAt, qq_zero] at h0
  filter_upwards [h0.eventually (G n).plog_right] with h hh
  have e1 : toEl (expSU (Th n (h, y))) = qq n (h, y) := by
    rw [Th, exp_coord]; exact hh
  have e2 : toEl (expSU (Th n (h, y)) * expSU y) = toEl (expSU (y + h)) := by
    rw [toEl_mul, e1, qq]; simp
  simpa using congrArg fromEl e2

/-! ### Derivatives in one variable of a function of two -/

private theorem partial_iter {D E F H : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (A : D →L[ℝ] E) (f : E × F → H) (y : F) (i : ℕ) (hf : ContDiffAt ℝ i f (0, y)) :
    iteratedFDeriv ℝ i (fun h => f (A h, y)) 0 =
      (iteratedFDeriv ℝ i f (0, y)).compContinuousLinearMap
        fun _ => (ContinuousLinearMap.inl ℝ E F).comp A := by
  obtain ⟨t, ht, hto, h0t⟩ := eventually_nhds_iff.mp (hf.eventually (by simp))
  have hfu : ContDiffOn ℝ i f t := fun z hz => (ht z hz).contDiffWithinAt
  let s : Set (E × F) := (fun z => z + ((0 : E), y)) ⁻¹' t
  have hso : IsOpen s := hto.preimage (continuous_id.add continuous_const)
  have hs0 : (0 : E × F) ∈ s := by simpa [s] using h0t
  let T : E × F → H := fun z => f (z + ((0 : E), y))
  have hT : ContDiffOn ℝ i T s :=
    hfu.comp (contDiff_id.add contDiff_const).contDiffOn (fun z hz => hz)
  let inl := (ContinuousLinearMap.inl ℝ E F).comp A
  have hfun : (fun h : D => f (A h, y)) = T ∘ inl := by
    funext h; simp [T, inl]
  have hs' : IsOpen (inl ⁻¹' s) := hso.preimage inl.continuous
  have h0 : (0 : D) ∈ inl ⁻¹' s := by simpa using hs0
  rw [hfun, ← iteratedFDerivWithin_of_isOpen i hs' h0,
    inl.iteratedFDerivWithin_comp_right hT hso.uniqueDiffOn hs'.uniqueDiffOn (by simpa using hs0) le_rfl,
    iteratedFDerivWithin_of_isOpen i hso (by simpa using hs0)]
  simp only [T, map_zero, iteratedFDeriv_comp_add_right, zero_add]
  rfl

/-- The joint derivatives of `Θ` on `(0, y)` are bounded for `‖y‖ ≤ 1`. -/
private theorem Th_bound (n i : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ y : Lie (n + 2), ‖y‖ ≤ 1 →
    ‖iteratedFDeriv ℝ i (Th n) (0, y)‖ ≤ B := by
  have hd (y : Lie (n + 2)) : ContDiffAt ℝ i (Th n) (0, y) :=
    (Th_diff n y).of_le (WithTop.coe_le_coe.mpr (le_top : (i : ℕ∞) ≤ ⊤) |>.trans le_top)
  have hc : Continuous fun y : Lie (n + 2) => iteratedFDeriv ℝ i (Th n) (0, y) := by
    rw [continuous_iff_continuousAt]
    intro y
    have h1 : ContinuousAt (iteratedFDeriv ℝ i (Th n)) (0, y) :=
      ((hd y).iteratedFDeriv_right (m := 0) (by simp)).continuousAt
    exact h1.comp (f := fun y : Lie (n + 2) => ((0 : Lie (n + 2)), y)) (by fun_prop)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Lie (n + 2)) 1).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun y hy => ?_⟩
  exact (hC y (by simpa using hy)).trans (le_max_left _ _)

/-- The change of coordinates `h ↦ (e ↦ Θ(h e, a e))`, link by link. -/
private def Phi (n : ℕ) {ι : Type} (a : ι → Lie (n + 2)) (h : ι → Lie (n + 2)) : ι → Lie (n + 2) :=
  fun e => Th n (h e, a e)

private theorem Phi_zero (n : ℕ) {ι : Type} (a : ι → Lie (n + 2)) : Phi n a 0 = 0 := by
  funext e; exact Th_zero n (a e)

private theorem Phi_diff (n : ℕ) {ι : Type} [Fintype ι] (a : ι → Lie (n + 2)) (i : ℕ) :
    ContDiffAt ℝ i (Phi n a) 0 := by
  refine contDiffAt_pi.mpr fun e => ?_
  have h1 : ContDiffAt ℝ i (Th n) ((0 : ι → Lie (n + 2)) e, a e) :=
    (Th_diff n (a e)).of_le (WithTop.coe_le_coe.mpr (le_top : (i : ℕ∞) ≤ ⊤) |>.trans le_top)
  exact h1.comp (0 : ι → Lie (n + 2)) ((contDiff_apply ℝ _ e).contDiffAt.prodMk contDiffAt_const)

private theorem Phi_bound (n : ℕ) {ι : Type} [Fintype ι] (a : ι → Lie (n + 2)) (ha : ‖a‖ ≤ 1) (i : ℕ)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ y : Lie (n + 2), ‖y‖ ≤ 1 → ‖iteratedFDeriv ℝ i (Th n) (0, y)‖ ≤ B) :
    ‖iteratedFDeriv ℝ i (Phi n a) 0‖ ≤ B := by
  refine ContinuousMultilinearMap.opNorm_le_bound hB0 fun m => ?_
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun e => ?_
  have h1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => Lie (n + 2)) e).iteratedFDeriv_comp_left
    (Phi_diff n a i) (le_refl _)
  have h2 : (iteratedFDeriv ℝ i (Phi n a) 0 m) e =
      iteratedFDeriv ℝ i (fun h : ι → Lie (n + 2) => Th n (h e, a e)) 0 m := by
    change _ = iteratedFDeriv ℝ i (⇑(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => Lie (n + 2)) e) ∘
      Phi n a) 0 m
    rw [h1]; rfl
  have h3 := partial_iter (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => Lie (n + 2)) e) (Th n)
    (a e) i ((Th_diff n (a e)).of_le (WithTop.coe_le_coe.mpr (le_top : (i : ℕ∞) ≤ ⊤) |>.trans le_top))
  rw [h2]
  change ‖(iteratedFDeriv ℝ i (fun h : ι → Lie (n + 2) => Th n ((ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : ι => Lie (n + 2)) e) h, a e)) 0) m‖ ≤ _
  rw [h3]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  have hae : ‖a e‖ ≤ 1 := (norm_le_pi_norm a e).trans ha
  gcongr with k
  · exact hB _ hae
  · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, ContinuousLinearMap.proj_apply,
      Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
    exact norm_le_pi_norm (m k) e

/-! ### The change of chart and the transfer -/

private theorem chart_eq {R : Type} [CommRing R] [DecidableEq R] (n : ℕ) (X : Finset (Link R))
    (f : Field R (SU (n + 2)) → ℝ) (U : Field R (SU (n + 2))) (a : X → Lie (n + 2)) :
    ∀ᶠ h in 𝓝 (0 : X → Lie (n + 2)),
      chart f X U (a + h) = chart f X (expMul (extendZero X a) U) (Phi n a h) := by
  have he : ∀ᶠ h in 𝓝 (0 : X → Lie (n + 2)), ∀ e : X,
      expSU (Phi n a h e) * expSU (a e) = expSU (a e + h e) := by
    rw [Filter.eventually_all]
    intro e
    have : Tendsto (fun h : X → Lie (n + 2) => h e) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_apply e).tendsto (0 : X → Lie (n + 2))
    exact this.eventually (Th_exp n (a e))
  filter_upwards [he] with h hh
  change f (expMul (extendZero X (a + h)) U) =
    f (expMul (extendZero X (Phi n a h)) (expMul (extendZero X a) U))
  congr 1
  funext e
  by_cases hm : e ∈ X
  · have h1 := hh ⟨e, hm⟩
    simp only [expMul, extendZero, hm, dif_pos]
    rw [← mul_assoc]
    exact congrArg (· * U e) h1.symm
  · simp [expMul, extendZero, hm, expSU_zero]

private theorem main (n j : ℕ) : ∃ K : ℝ, ∀ {R : Type} [CommRing R] [DecidableEq R]
    (X : Finset (Link R)) (f : Field R (SU (n + 2)) → ℝ) (U : Field R (SU (n + 2))) (a : X → Lie (n + 2)),
    ‖a‖ ≤ 1 → ContDiffAt ℝ j (chart f X (expMul (extendZero X a) U)) 0 →
    ‖iteratedFDeriv ℝ j (chart f X U) a‖ ≤
      K * ∑ k ∈ Finset.range (j + 1), ‖derivX f X (expMul (extendZero X a) U) k‖ := by
  choose B hB0 hB using Th_bound n
  let D : ℝ := max 1 (∑ i ∈ Finset.range (j + 1), B i)
  refine ⟨(j.factorial : ℝ) * D ^ j, ?_⟩
  intro R _ _ X f U a ha hg
  set V := expMul (extendZero X a) U with hV
  set g := chart f X V with hgdef
  obtain ⟨t, ht, hto, h0t⟩ := eventually_nhds_iff.mp (hg.eventually (by simp))
  have hgt : ContDiffOn ℝ j g t := fun z hz => (ht z hz).contDiffWithinAt
  have hPhi_ev : ∀ᶠ h in 𝓝 (0 : X → Lie (n + 2)), ContDiffAt ℝ j (Phi n a) h :=
    (Phi_diff n a j).eventually (by simp)
  have hmap : ∀ᶠ h in 𝓝 (0 : X → Lie (n + 2)), Phi n a h ∈ t :=
    (Phi_diff n a j).continuousAt.eventually_mem (by rw [Phi_zero]; exact hto.mem_nhds h0t)
  obtain ⟨s, hs, hso, h0s⟩ :=
    eventually_nhds_iff.mp ((hPhi_ev.and hmap).and (chart_eq n X f U a))
  have hPhiOn : ContDiffOn ℝ j (Phi n a) s := fun z hz => (hs z hz).1.1.contDiffWithinAt
  have hmaps : MapsTo (Phi n a) s t := fun z hz => (hs z hz).1.2
  have hC : ∀ i, i ≤ j → ‖iteratedFDerivWithin ℝ i g t (Phi n a 0)‖ ≤
      ∑ k ∈ Finset.range (j + 1), ‖derivX f X V k‖ := by
    intro i hi
    rw [Phi_zero, iteratedFDerivWithin_of_isOpen i hto h0t]
    exact Finset.single_le_sum (f := fun k => ‖derivX f X V k‖) (fun k _ => norm_nonneg (derivX f X V k))
      (Finset.mem_range.2 (by omega))
  have hD : ∀ i, 1 ≤ i → i ≤ j → ‖iteratedFDerivWithin ℝ i (Phi n a) s 0‖ ≤ D ^ i := by
    intro i h1 hi
    rw [iteratedFDerivWithin_of_isOpen i hso h0s]
    calc _ ≤ B i := Phi_bound n a ha i (hB0 i) (hB i)
      _ ≤ D := (Finset.single_le_sum (f := B) (fun k _ => hB0 k) (Finset.mem_range.2 (by omega))).trans
          (le_max_right _ _)
      _ ≤ D ^ i := le_self_pow₀ (le_max_left _ _) (by omega)
  have hF := norm_iteratedFDerivWithin_comp_le (𝕜 := ℝ) (g := g) (f := Phi n a) (n := j) (s := s) (t := t)
    (x := 0) (N := j) hgt hPhiOn (le_refl _) hto.uniqueDiffOn hso.uniqueDiffOn hmaps h0s hC hD
  have e1 : iteratedFDeriv ℝ j (chart f X U) a = iteratedFDeriv ℝ j (fun h => chart f X U (a + h)) 0 := by
    rw [iteratedFDeriv_comp_add_left]; simp
  have e2 : iteratedFDeriv ℝ j (chart f X U) a = iteratedFDerivWithin ℝ j (g ∘ Phi n a) s 0 := by
    rw [e1, ← iteratedFDerivWithin_of_isOpen j hso h0s]
    exact iteratedFDerivWithin_congr (fun h hh => (hs h hh).2) h0s j
  rw [e2]
  calc _ ≤ _ := hF
    _ = _ := by ring

/-- **T10.0.** Chart transfer, with `r = 1` and `K = j! D^j`. -/
theorem proof : T10_0.Stmt := by
  intro N j hN
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  obtain ⟨K, hK⟩ := main n j
  exact ⟨1, one_pos, K, fun X f U a ha hg => hK X f U a ha hg⟩

end Bridge.T10_0
