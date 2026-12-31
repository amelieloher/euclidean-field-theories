module

public import YMFlow.M2.Proofs.BackstepM.Point

/-!
# BackstepM, helper: the estimate in `‖·‖_{p,𝒰}`

The pointwise estimate on `𝒰`, Minkowski's inequality, x.jensen for the bad event and Step 3 give
`‖𝓔_V[P(B_{m'})] - 𝒮_{m'}[s,ϱ]P(B_{m'+1})‖_{p,𝒰} ≤ C β_m^{-(n+1)/2+ε₁}`.
-/

public section

namespace YMFlow.M2.Proofs.BackstepM

open MeasureTheory Filter YMFlow M2 YMFlow.Lib.Misc YMFlow.Lib.OneStep YMFlow.Lib.Poly
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem measurable_err3 (hB : FormalZ.PartBound K) (hA : FormalZ.PartAlg K) (hCL : CondLaw.PartA N ε K)
    (H : HaarChart N) {n : ℕ} (Fd : PertFlow K n)
    {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ} {χ₀ : ℝ → ℝ} (hc : LogRadius N c₁) (hχ : CutoffSpec χ₀)
    (S : EventSetting F m hm1 c₁ χ₀ 10) {Q : ZPoly N} {D : ℕ} (hQ : Good Q D) : Measurable (err3 H Fd S Q) := by
  have hQ' := hQ
  obtain ⟨hd, hS, ν, hν, hn⟩ := hQ
  refine (measurable_avg_zres hCL hc hχ S _ hd hS hν.le hn).sub
    (Finset.measurable_fun_sum _ fun j _ => measurable_const.mul ?_)
  exact measurable_eval_boxField hc S (good_avg K H Fd hB hA hQ' m j).1

theorem normPU_abs {X : Type} [MeasurableSpace X] {P : Measure X} {𝒰 : Set X} {p : ℝ} (f : X → ℝ) :
    normPU P 𝒰 p (fun V => |f V|) = normPU P 𝒰 p f := by
  unfold normPU
  simp

/-- The sum of the errors: from the pointwise bound to the norm. -/
theorem normPU_collect {X : Type} [MeasurableSpace X] {P : Measure X} {𝒰 : Set X} {p : ℝ} (hp : 1 ≤ p)
    (h𝒰 : MeasurableSet 𝒰) (h0 : P 𝒰 ≠ 0) (hT : P 𝒰 ≠ ⊤) {Φ w : X → ℝ} {n : ℕ} {e : ℕ → X → ℝ} {M b y β : ℝ}
    {C : ℕ → ℝ} (hw : Measurable w) (he : ∀ k, Measurable (e k)) (hM : 0 ≤ M) (hb : 0 ≤ b) (hy : 0 ≤ y)
    (hC : ∀ k, 0 ≤ C k) (hwb : normPU P 𝒰 p w ≤ ENNReal.ofReal β) (hMβ : M * β ≤ y)
    (hek : ∀ k ∈ Finset.range (n + 1), normPU P 𝒰 p (e k) ≤ ENNReal.ofReal (C k * y))
    (h : ∀ V ∈ 𝒰, |Φ V| ≤ |M * w V + (∑ k ∈ Finset.range (n + 1), |e k V|)| + b) :
    normPU P 𝒰 p Φ ≤ ENNReal.ofReal ((1 + ∑ k ∈ Finset.range (n + 1), C k) * y + b) := by
  have m1 : Measurable fun V => M * w V := measurable_const.mul hw
  have m2 : ∀ k, Measurable fun V => |e k V| := fun k => (he k).abs
  have m3 : Measurable fun V => ∑ k ∈ Finset.range (n + 1), |e k V| :=
    Finset.measurable_fun_sum _ fun k _ => m2 k
  have hs : 0 ≤ ∑ k ∈ Finset.range (n + 1), C k := Finset.sum_nonneg fun k _ => hC k
  refine (normPU_le_add_const hp h𝒰 h0 hT (m1.add m3).aemeasurable h).trans ?_
  rw [abs_of_nonneg hb, ENNReal.ofReal_add (by positivity) hb]
  refine add_le_add ((normPU_add_le hp m1.aemeasurable m3.aemeasurable).trans ?_) le_rfl
  rw [add_mul, one_mul, ENNReal.ofReal_add hy (by positivity)]
  refine add_le_add ?_ ?_
  · rw [normPU_const_mul (by linarith), abs_of_nonneg hM]
    refine (mul_le_mul' le_rfl hwb).trans ?_
    rw [← ENNReal.ofReal_mul hM]
    exact ENNReal.ofReal_le_ofReal hMβ
  · have hmk := eLpNorm'_sum_le (μ := muU P 𝒰) (q := p) (s := Finset.range (n + 1))
      (f := fun k V => |e k V|) (fun k _ => aestronglyMeasurable_muU (m2 k).aemeasurable) hp
    rw [Finset.sum_fn] at hmk
    simp_rw [← normPU_eq] at hmk
    refine hmk.trans ?_
    rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun k _ => mul_nonneg (hC k) hy]
    exact Finset.sum_le_sum fun k hk => (normPU_abs (e k)).trans_le (hek k hk)

/-- **The estimate on `𝒰`.** -/
theorem diffV_norm (hPo : Polynomials.Stmt N ε K) (hE : Energy.Orders N ε K)
    (hFZ : FormalZ.Stmt N ε K) (hFT : FormalTorus.Stmt N ε K) (hTP : TreePolyN.Stmt N) (hTG : TreeGauge.Stmt N)
    (hJ : JensenP.PartBad N ε K) (hCL : CondLaw.PartA N ε K) {n : ℕ}
    (Fd : PertFlow K n) (H : HaarChart N) {c₁ : ℝ} (hc : LogRadius N c₁) {χ₀ : ℝ → ℝ} (hχ : CutoffSpec χ₀)
    (d : ℕ) {ν p ε₁ : ℝ} (hν : 0 < ν) (hp : 1 ≤ p) (hε : 0 < ε₁) :
    ∃ A₀ C : ℝ, 0 ≤ C ∧ ∀ (F : Flow K) (m m' : ℕ) (hm1 : F.Def (m' + 1)) (X₀ : Lie N) (cB : ℝ)
      (S : EventSetting F m' hm1 c₁ χ₀ 10), ‖X₀‖ = 1 → IsGood F m X₀ cB S → A₀ ≤ F.βs m →
      10 ≤ Real.log (F.βs m) → F.βs m / 2 ≤ F.βs m' → F.βs m' ≤ F.βs m →
      ∀ P : ZPoly N, P.DegLE d → P.IsSymm → ZPoly.wnorm ν P ≤ 1 →
      normPU (F.law (m' + 1) hm1) S.𝒰 p (diffV H Fd F m' hm1 c₁ X₀ S.RY P) ≤
        ENNReal.ofReal (C * F.βs m ^ (-((n : ℝ) + 1) / 2 + ε₁)) := by
  obtain ⟨A₂, h2⟩ := step2 hTP hTG hc hχ hν d n hε
  obtain ⟨ν₁, C₁, hν₁, hC₁, hU⟩ := exists_unif hTP hFZ.1 hFZ.2.1 Fd hν d
  choose A₃ C₃ hC₃ h3 using fun k => step3k hPo hE hFZ hFT hTP Fd H hc hχ d k hν hp hε
  obtain ⟨A₄, h4⟩ := normPU_badP_le hJ hc χ₀
  set a : ℝ := -((n : ℝ) + 1) / 2 + ε₁ with ha
  have hev : ∀ᶠ x : ℝ in atTop, 2 ≤ x ∧ A₂ ≤ x ∧ 2 * A₄ ≤ x ∧ (∀ k ∈ Finset.range (n + 1), A₃ k ≤ x) ∧
      (∀ α, x / 2 ≤ α → α ≤ x →
        ((n : ℝ) + 1) ^ 2 * C₁ * (1 + Real.log α ^ (10 : ℝ)) ^ (d + 2 * n) ≤ x ^ ε₁) ∧
      ∀ α, x / 2 ≤ α → α ≤ x → 1 * (1 + 2 * Real.sqrt α) ^ d *
        Real.exp ((Real.log α ^ (10 : ℝ) - Real.log α ^ ((10 : ℝ) + 1)) * (1 / p)) ≤ x ^ (- -a) := by
    refine (eventually_ge_atTop _).and ((eventually_ge_atTop _).and ((eventually_ge_atTop _).and
      (((Finset.range (n + 1)).eventually_all.2 fun k _ => eventually_ge_atTop _).and
        ((ev_polylog _ (by positivity) _ hε).and (ev_bad (by linarith) 1 zero_le_one d _)))))
  obtain ⟨A, hA⟩ := eventually_atTop.1 hev
  refine ⟨A, (1 + ∑ k ∈ Finset.range (n + 1), C₃ k) + (1 + 2 ^ |-((n : ℝ) + 1) / 2|), ?_,
    fun F m m' hm1 X₀ cB S hX hG hx hL h1 h1' P hd hS hP => ?_⟩
  · have := Finset.sum_nonneg fun k (_ : k ∈ Finset.range (n + 1)) => hC₃ k
    positivity
  obtain ⟨hx2, hxA₂, hxA₄, hxA₃, hlog, hbad⟩ := hA _ hx
  set x := F.βs m with hxdef
  have hx0 : 0 < x := by linarith
  have hα1 : 1 ≤ F.βs m' := by linarith
  have hlα := (log_between (by linarith) h1 h1' hx0).1
  have hs0 : 0 ≤ S.s := Real.rpow_nonneg (by linarith) _
  have hs1 : S.s ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hα1 (by norm_num)
  have hgood : ∀ k, Good (compWPoly P k) (d + k) :=
    good_compWPoly (tpf hTP) ⟨hd, hS, ν, hν, ne_top_of_le_ne_top ENNReal.one_ne_top hP⟩
  have hRY : Real.log x ^ 6 ≤ S.RY := by rw [hG.RY_eq]; exact Nat.le_ceil _
  have hside : S.RY ≤ (F.side m' : ℕ) := by
    have h5 := hG.side_lt
    rw [F.side_succ hm1]
    have := Nat.le_mul_of_pos_left (F.side (m' + 1) : ℕ) K.b_pos
    omega
  haveI := isProbabilityMeasure_law F (m' + 1) hm1
  set T : ℝ := C₁ * (1 + Real.log (F.βs m') ^ (10 : ℝ)) ^ (d + 2 * n) with hTdef
  have hl10 : 0 ≤ Real.log (F.βs m') ^ (10 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hT0 : 0 ≤ T := by positivity
  have hxa : 0 ≤ x ^ a := Real.rpow_nonneg hx0.le _
  have hTV : ∀ V, ∀ k ≤ n, ∀ j ≤ n,
      |(avgLevel K H n Fd.W m' (compWPoly P k) j).eval (boxField S.RY (S.Bfld V))| ≤ T := by
    intro V k hk j hj
    obtain ⟨u1, u2, u3⟩ := hU H m' P hd hS hP k hk j hj
    refine (zeval_le u2 u3 hν₁.le hC₁ u1 (M := Real.log (F.βs m') ^ (10 : ℝ)) fun e => ?_).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by omega)) hC₁)
    by_cases he : InBox S.RY e
    · rw [boxField_of _ he]
      exact Bfld_le S (by linarith) V _
    · rw [boxField_of_not _ he, norm_zero]
      exact hl10
  have hrest : S.s ^ (n + 1) * (((n : ℝ) + 1) ^ 2 * T) ≤ 2 ^ |-((n : ℝ) + 1) / 2| * x ^ a := by
    have e1 : S.s ^ (n + 1) = F.βs m' ^ (-((n : ℝ) + 1) / 2) := rpow_half_pow (by linarith) n
    rw [e1, hTdef, ← mul_assoc (((n : ℝ) + 1) ^ 2), ha, Real.rpow_add hx0]
    have g := mul_le_mul (rpow_between hx0 h1 h1' (-((n : ℝ) + 1) / 2)) (hlog _ h1 h1') (by positivity)
      (by positivity)
    linarith
  have hpt := fun V (hV : V ∈ S.𝒰) => diffV_le hTP hFZ.2.1 hCL H Fd hc hχ hX hG (by linarith) hs0 hs1 hν hd hS hP
    hxa hT0 (h2 F m m' hm1 X₀ cB S hG hxA₂ hL hx0 h1 h1' P hd hS hP) hV (hTV V)
  refine (normPU_collect hp S.𝒰_meas (YMFlow.Lib.Misc.law_ne_zero S) (measure_ne_top _ _) (measurable_badP hCL hc S)
    (fun k => measurable_err3 hFZ.1 hFZ.2.1 hCL H Fd hc hχ S (hgood k)) (by positivity) (by positivity) hxa hC₃
    (h4 p hp F m' hm1 S (by linarith)) ?_
    (fun k hk => h3 k F m' hm1 S x hG.o_eq (hxA₃ k hk) h1 h1' hRY hside P hd hS hP) hpt).trans
      (ENNReal.ofReal_le_ofReal ?_)
  · have := hbad _ h1 h1'
    rwa [one_mul, neg_neg] at this
  · rw [add_mul _ (1 + _) (x ^ a), add_mul 1 _ (x ^ a), one_mul]
    linarith

end YMFlow.M2.Proofs.BackstepM
