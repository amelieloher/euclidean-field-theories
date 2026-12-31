module

public import YMFlow.M456.Proofs.CgmMatrix.Chain
public import YMFlow.Lib.SUChart.SUChart11
public import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.Lib.SUChart.SUChart07
public import YMFlow.Lib.Taylor.Taylor01
public import YMFlow.M1.Statements.Facts

/-!
# c.matrix, helper: the coordinates `Ω(y)_e = log(exp(y_e) exp(a_e))` (04:111)

For `|a| < r` the map `Ω` is `C²` at `0`, `exp Ω(y) = e^y exp(a)` near `0`, `Ω'(0)` is the identity up to
`M|a|` and `Ω''(0)` is at most `M|a|`, link by link.
-/

public section

noncomputable section

namespace YMFlow.M456.Proofs.CgmMatrix

open YMFlow Filter Topology
open scoped Matrix.Norms.Frobenius

variable {N : ℕ}

/-- `log(exp(y) exp(a))` as a function of both arguments. -/
def lnk (N : ℕ) (z : Lie N × Lie N) : Lie N := logSU (expSU z.1 * expSU z.2)

theorem lnk_smooth {c₁ : ℝ} (hc : LogRadius N c₁) (hN : 0 < N) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (lnk N) 0 ∧
      ∀ᶠ z in 𝓝 (0 : Lie N × Lie N), expSU (lnk N z) = expSU z.1 * expSU z.2 := by
  refine YMFlow.Lib.SUChart.log_smooth hc hN (P := fun z : Lie N × Lie N => expSU z.1 * expSU z.2) ?_
    (by simp [YMFlow.Lib.SUChart.expSU_zero'])
  have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun z : Lie N × Lie N => NormedSpace.exp (YMFlow.Lib.SUChart.iota N z.1)) :=
    YMFlow.Lib.Taylor.contDiff_expM.comp ((YMFlow.Lib.SUChart.iota N).contDiff.comp contDiff_fst)
  have h2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun z : Lie N × Lie N => NormedSpace.exp (YMFlow.Lib.SUChart.iota N z.2)) :=
    YMFlow.Lib.Taylor.contDiff_expM.comp ((YMFlow.Lib.SUChart.iota N).contDiff.comp contDiff_snd)
  exact (h1.mul h2).contDiffAt

/-- The partial derivatives in the first argument. -/
theorem lnk_partial {a : Lie N} (ha : ContDiffAt ℝ 3 (lnk N) (0, a)) :
    ContDiffAt ℝ 2 (fun y => lnk N (y, a)) 0 ∧ ∀ B : Lie N,
      fderiv ℝ (fun y => lnk N (y, a)) 0 B = fderiv ℝ (lnk N) (0, a) (B, 0) ∧
      iteratedFDeriv ℝ 2 (fun y => lnk N (y, a)) 0 ![B, B] =
        iteratedFDeriv ℝ 2 (lnk N) (0, a) ![(B, 0), (B, 0)] := by
  have ha2 : ContDiffAt ℝ 2 (lnk N) (0, a) := ha.of_le (by norm_num)
  have hj : ContDiff ℝ 2 (fun y : Lie N => (y, a)) := contDiff_id.prodMk contDiff_const
  have hjd : ∀ y, HasFDerivAt (fun y : Lie N => (y, a)) (ContinuousLinearMap.inl ℝ (Lie N) (Lie N)) y :=
    fun y => hasFDerivAt_prodMk_left y a
  have hj' : fderiv ℝ (fun y : Lie N => (y, a)) =
      fun _ => ContinuousLinearMap.inl ℝ (Lie N) (Lie N) := funext fun y => (hjd y).fderiv
  refine ⟨ContDiffAt.comp (g := lnk N) (f := fun y : Lie N => (y, a)) 0 ha2 hj.contDiffAt,
    fun B => ⟨?_, ?_⟩⟩
  · have := (ha2.differentiableAt (by norm_num)).hasFDerivAt.comp (0 : Lie N) (hjd 0)
    have h2 : fderiv ℝ (fun y => lnk N (y, a)) 0 = _ := this.fderiv
    rw [h2]; simp
  · have h := hess_comp (g := lnk N) (f := fun y : Lie N => (y, a)) (x := 0) ha2 hj.contDiffAt B
    have h2 : iteratedFDeriv ℝ 2 (fun y : Lie N => (y, a)) 0 ![B, B] = 0 := by
      rw [iteratedFDeriv_two_apply, hj']; simp
    rw [h2, map_zero, add_zero, (hjd 0).fderiv] at h
    simpa [Function.comp_def] using h

/-- The partial derivatives at `a = 0`, where the map is the identity. -/
theorem lnk_zero (hs3 : ContDiffAt ℝ 3 (lnk N) 0) (B : Lie N) : fderiv ℝ (lnk N) (0, 0) (B, 0) = B ∧
    iteratedFDeriv ℝ 2 (lnk N) (0, 0) ![(B, 0), (B, 0)] = 0 := by
  have h3 : ContDiffAt ℝ 3 (lnk N) ((0 : Lie N), (0 : Lie N)) := hs3
  obtain ⟨-, h⟩ := lnk_partial h3
  have hlog : ∀ᶠ a in 𝓝 (0 : Lie N), logSU (expSU a) = a := YMFlow.Lib.SUChart.eventually_logSU_expSU
  have hid : (fun y => lnk N (y, (0 : Lie N))) =ᶠ[𝓝 0] fun y => y := by
    filter_upwards [hlog] with y hy
    simp [lnk, YMFlow.Lib.SUChart.expSU_zero', hy]
  have hid' : (fun y => lnk N (y, (0 : Lie N))) =ᶠ[𝓝 0] ⇑(ContinuousLinearMap.id ℝ (Lie N)) := hid
  constructor
  · rw [← (h B).1, hid'.fderiv_eq, ContinuousLinearMap.fderiv]; rfl
  · rw [← (h B).2, (hid'.iteratedFDeriv ℝ 2).eq_of_nhds, hess_clm]

/-- The map of one link. -/
theorem exists_link {c₁ : ℝ} (hc : LogRadius N c₁) (hN : 0 < N) :
    ∃ r M : ℝ, 0 < r ∧ 0 ≤ M ∧ ∀ a : Lie N, ‖a‖ < r →
      ContDiffAt ℝ 2 (fun y => lnk N (y, a)) 0 ∧
      (∀ᶠ y in 𝓝 (0 : Lie N), expSU (lnk N (y, a)) = expSU y * expSU a) ∧
      lnk N (0, a) = a ∧
      ∀ B : Lie N, ‖fderiv ℝ (fun y => lnk N (y, a)) 0 B - B‖ ≤ M * ‖a‖ * ‖B‖ ∧
        ‖iteratedFDeriv ℝ 2 (fun y => lnk N (y, a)) 0 ![B, B]‖ ≤ M * ‖a‖ * ‖B‖ ^ 2 := by
  obtain ⟨hs, hexp⟩ := lnk_smooth hc hN
  have hs3 : ContDiffAt ℝ 3 (lnk N) 0 := hs.of_le (WithTop.coe_le_coe.2 (le_top : (3 : ℕ∞) ≤ ⊤))
  have hi : ContDiff ℝ 1 (fun a : Lie N => ((0 : Lie N), a)) := contDiff_const.prodMk contDiff_id
  have hD1 : ContDiffAt ℝ 1 (fun a : Lie N => fderiv ℝ (lnk N) (0, a)) 0 :=
    ContDiffAt.comp (g := fderiv ℝ (lnk N)) (f := fun a : Lie N => ((0 : Lie N), a)) 0
      (hs3.fderiv_right (by norm_num)) hi.contDiffAt
  have hD2 : ContDiffAt ℝ 1 (fun a : Lie N => iteratedFDeriv ℝ 2 (lnk N) (0, a)) 0 :=
    ContDiffAt.comp (g := iteratedFDeriv ℝ 2 (lnk N)) (f := fun a : Lie N => ((0 : Lie N), a)) 0
      (hs3.iteratedFDeriv_right (by norm_num)) hi.contDiffAt
  obtain ⟨K₁, t₁, ht₁, hL₁⟩ := hD1.exists_lipschitzOnWith
  obtain ⟨K₂, t₂, ht₂, hL₂⟩ := hD2.exists_lipschitzOnWith
  have hcont : Tendsto (fun a : Lie N => ((0 : Lie N), a)) (𝓝 0) (𝓝 (0 : Lie N × Lie N)) :=
    hi.continuous.tendsto' 0 0 rfl
  have hlog : ∀ᶠ a in 𝓝 (0 : Lie N), logSU (expSU a) = a := YMFlow.Lib.SUChart.eventually_logSU_expSU
  have hall : ∀ᶠ a in 𝓝 (0 : Lie N), a ∈ t₁ ∧ a ∈ t₂ ∧ logSU (expSU a) = a ∧
      ContDiffAt ℝ 3 (lnk N) (0, a) ∧
      ∀ᶠ z in 𝓝 ((0 : Lie N), a), expSU (lnk N z) = expSU z.1 * expSU z.2 := by
    filter_upwards [ht₁, ht₂, hlog, hcont.eventually (hs3.eventually (by simp)),
      hcont.eventually hexp.eventually_nhds] with a h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.1 hall
  have h0t₁ : (0 : Lie N) ∈ t₁ := mem_of_mem_nhds ht₁
  have h0t₂ : (0 : Lie N) ∈ t₂ := mem_of_mem_nhds ht₂
  have hpart := fun (a : Lie N) ha => lnk_partial (a := a) ha
  have hzero := lnk_zero hs3
  refine ⟨r, max K₁ K₂, hr, le_max_of_le_left K₁.2, fun a ha => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hr' (by simpa using ha)
  obtain ⟨hc2, hB⟩ := hpart a h4
  have hBn : ∀ B : Lie N, ‖(B, (0 : Lie N))‖ = ‖B‖ := fun B => by simp
  refine ⟨hc2, ?_, by simp [lnk, YMFlow.Lib.SUChart.expSU_zero', h3], fun B => ⟨?_, ?_⟩⟩
  · have hcy : Tendsto (fun y : Lie N => (y, a)) (𝓝 0) (𝓝 ((0 : Lie N), a)) :=
      (continuous_id.prodMk continuous_const).tendsto' 0 _ rfl
    exact hcy.eventually h5
  · rw [(hB B).1]
    nth_rewrite 2 [← (hzero B).1]
    rw [← sub_apply]
    have hl : ‖fderiv ℝ (lnk N) (0, a) - fderiv ℝ (lnk N) (0, 0)‖ ≤ K₁ * ‖a‖ := by
      have := hL₁.dist_le_mul a h1 0 h0t₁
      simpa [dist_eq_norm] using this
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [hBn]
    gcongr
    exact hl.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · have hd : iteratedFDeriv ℝ 2 (lnk N) (0, a) ![(B, 0), (B, 0)] =
        (iteratedFDeriv ℝ 2 (lnk N) (0, a) - iteratedFDeriv ℝ 2 (lnk N) (0, 0)) ![(B, 0), (B, 0)] := by
      rw [sub_apply, (hzero B).2, sub_zero]
    rw [(hB B).2, hd]
    have hl : ‖iteratedFDeriv ℝ 2 (lnk N) (0, a) - iteratedFDeriv ℝ 2 (lnk N) (0, 0)‖ ≤ K₂ * ‖a‖ := by
      have := hL₂.dist_le_mul a h2 0 h0t₂
      simpa [dist_eq_norm] using this
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    rw [Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hBn, ← sq]
    gcongr
    exact hl.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

/-- **The coordinates of `e^y exp(a)`** on the fields of a torus. -/
theorem exists_omega {c₁ : ℝ} (hc : LogRadius N c₁) (hN : 0 < N) :
    ∃ r M : ℝ, 0 < r ∧ 0 ≤ M ∧ ∀ (L : ℕ+) (a : Field (Torus L) (Lie N)), ‖a‖ < r →
      ∃ Om : Field (Torus L) (Lie N) → Field (Torus L) (Lie N), ContDiffAt ℝ 2 Om 0 ∧ Om 0 = a ∧
        (∀ᶠ y in 𝓝 (0 : Field (Torus L) (Lie N)), expField (Om y) = expMul y (expField a)) ∧
        ∀ (B : Field (Torus L) (Lie N)) (e : Link (Torus L)),
          ‖fderiv ℝ Om 0 B e - B e‖ ≤ M * ‖a‖ * ‖B e‖ ∧
          ‖iteratedFDeriv ℝ 2 Om 0 ![B, B] e‖ ≤ M * ‖a‖ * ‖B e‖ ^ 2 := by
  obtain ⟨r, M, hr, hM, h⟩ := exists_link hc hN
  refine ⟨r, M, hr, hM, fun L a ha => ?_⟩
  have hae : ∀ e, ‖a e‖ < r := fun e => (norm_le_pi_norm a e).trans_lt ha
  let pr : Link (Torus L) → Field (Torus L) (Lie N) →L[ℝ] Lie N := fun e =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Link (Torus L) => Lie N) e
  let Om : Field (Torus L) (Lie N) → Field (Torus L) (Lie N) := fun y e => lnk N (y e, a e)
  have hcomp : ∀ e, ContDiffAt ℝ 2 (fun y : Field (Torus L) (Lie N) => lnk N (y e, a e)) 0 := fun e =>
    ContDiffAt.comp (g := fun y => lnk N (y, a e)) (f := ⇑(pr e)) 0 (by simpa using (h _ (hae e)).1)
      (pr e).contDiff.contDiffAt
  have hOm : ContDiffAt ℝ 2 Om 0 := contDiffAt_pi.2 hcomp
  have hOmd := (hOm.differentiableAt (by norm_num)).hasFDerivAt
  refine ⟨Om, hOm, funext fun e => (h _ (hae e)).2.2.1, ?_, fun B e => ?_⟩
  · have : ∀ e, ∀ᶠ y in 𝓝 (0 : Field (Torus L) (Lie N)),
        expSU (lnk N (y e, a e)) = expSU (y e) * expSU (a e) := fun e =>
      ((pr e).continuous.tendsto' 0 0 (map_zero _)).eventually (h _ (hae e)).2.1
    filter_upwards [Filter.eventually_all.2 this] with y hy
    funext e
    exact hy e
  · obtain ⟨hc2, -, -, hb⟩ := h _ (hae e)
    have hc2' : ContDiffAt ℝ 2 (fun y => lnk N (y, a e)) (pr e 0) := by simpa using hc2
    have e0 : (⇑(pr e) ∘ Om) = (fun y => lnk N (y, a e)) ∘ ⇑(pr e) := rfl
    have e1 : fderiv ℝ Om 0 B e = fderiv ℝ (fun y => lnk N (y, a e)) 0 (B e) := by
      have h1 := ((pr e).hasFDerivAt.comp (0 : Field (Torus L) (Lie N)) hOmd).fderiv
      have h2 := ((hc2'.differentiableAt (by norm_num)).hasFDerivAt.comp
        (0 : Field (Torus L) (Lie N)) (pr e).hasFDerivAt).fderiv
      rw [e0, h2] at h1
      have h3 := congrArg (fun T => T B) h1
      simpa [pr] using h3.symm
    have e2 : iteratedFDeriv ℝ 2 Om 0 ![B, B] e =
        iteratedFDeriv ℝ 2 (fun y => lnk N (y, a e)) 0 ![B e, B e] := by
      have h1 := hess_comp (g := ⇑(pr e)) (f := Om) (x := 0) (pr e).contDiff.contDiffAt hOm B
      have h2 := hess_comp (g := fun y => lnk N (y, a e)) (f := ⇑(pr e)) (x := 0) hc2'
        (pr e).contDiff.contDiffAt B
      rw [hess_clm, zero_add, e0, h2, hess_clm, map_zero (fderiv ℝ _ _), add_zero,
        ContinuousLinearMap.fderiv, ContinuousLinearMap.fderiv] at h1
      simpa [pr] using h1.symm
    rw [e1, e2]
    obtain ⟨b1, b2⟩ := hb (B e)
    have hMa : M * ‖a e‖ ≤ M * ‖a‖ := mul_le_mul_of_nonneg_left (norm_le_pi_norm a e) hM
    exact ⟨b1.trans (mul_le_mul_of_nonneg_right hMa (norm_nonneg _)),
      b2.trans (mul_le_mul_of_nonneg_right hMa (by positivity))⟩

end YMFlow.M456.Proofs.CgmMatrix
