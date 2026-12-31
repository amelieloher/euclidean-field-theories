module

public import YMFlow.M2.Proofs.LocalExp.BackInt
public import YMFlow.M2.Proofs.LocalExp.StepNum
public import YMFlow.M2.Proofs.LocalExp.Step4

/-!
# p.local, Step 3 (12:345-354): (e.localstep)

`T_i = Σ_{j≤n} s^j E_{m+i}[P_{i,j}(B_{m+i})]`, `n = 2q+3`, `s = β_m^{-1/2}`. For `i < i_*`, with `i_*` of
order `log β_m`: `|T_i - T_{i+1}| ≤ Cβ_m^{-q-7/4}`. The expectations at the level `m + i` are replaced by
those of `𝒮_{m+i}[s',ϱ']P_{i,j}` (`backstep_int`), and the difference with `Σ_J s^J P_{i+1,J}` is a
polynomial of norm `≤ C(1+i)^{q+2}β_m^{-q-2}` (`step_diff`, `gfac_bound`, `diff_bound`), so that its
expectation is bounded by (e.bmoments) (`moment`).
-/

public section

open MeasureTheory Finset
open scoped ENNReal

namespace YMFlow.M2.Proofs.LocalExp

open YMFlow M2 YMFlow.Lib.Poly

variable {N : ℕ} {ε : ℝ}

/-- `E_{m'}[P(B_{m'})]`, `B_{m'}` in the cube of the level `m`. -/
@[expose] noncomputable def EB {K : Construction N ε} (Fl : Flow K) (c₁ : ℝ) (X₀ : Lie N) (m m' : ℕ) (h : Fl.Def m')
    (P : ZPoly N) : ℝ :=
  ∫ U, P.eval (Bfield (Fl.βs m') c₁ X₀ (cubeRadius Fl m) U) ∂(Fl.law m' h)

theorem EB_integrable {K : Construction N ε} (Fl : Flow K) {c₁ : ℝ} (hc₁ : LogRadius N c₁) {X₀ : Lie N}
    (hX₀ : ‖X₀‖ = 1) (m m' : ℕ) (h : Fl.Def m') {P : ZPoly N} {D : ℕ} (hP : Good P D) :
    Integrable (fun U => P.eval (Bfield (Fl.βs m') c₁ X₀ (cubeRadius Fl m) U)) (Fl.law m' h) := by
  haveI := YMFlow.Lib.Misc.isProbabilityMeasure_law Fl m' h
  obtain ⟨hD, hS, ν, hν, hn⟩ := hP
  refine Integrable.of_bound (measurable_zeval hc₁ _ X₀ _ hD hS hν.le hn).aestronglyMeasurable
    ((ZPoly.wnorm ν P).toReal * (1 + 2 * Real.sqrt (Fl.βs m')) ^ D) (Filter.Eventually.of_forall fun U => ?_)
  rw [Real.norm_eq_abs]
  exact abs_zeval_le hD hS hν.le ENNReal.toReal_nonneg (by rw [ENNReal.ofReal_toReal hn])
    (bfield_finite _ c₁ X₀ _ U) (YMFlow.Lib.Haar.norm_Bfield_le hc₁ hX₀ _ U)

theorem EB_lin {K : Construction N ε} (Fl : Flow K) {c₁ : ℝ} (hc₁ : LogRadius N c₁) {X₀ : Lie N}
    (hX₀ : ‖X₀‖ = 1) (m m' : ℕ) (h : Fl.Def m') {ι : Type} (S : Finset ι) (c : ι → ℝ) (f : ι → ZPoly N)
    {D : ℕ} (hf : ∀ i ∈ S, Good (f i) D) :
    EB Fl c₁ X₀ m m' h (∑ i ∈ S, c i • f i) = ∑ i ∈ S, c i * EB Fl c₁ X₀ m m' h (f i) := by
  unfold EB
  simp only [← integral_const_mul]
  rw [← integral_finsetSum S fun i hi => (EB_integrable Fl hc₁ hX₀ m m' h (hf i hi)).const_mul (c i)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun U =>
    eval_lin S c f (fun i hi => (hf i hi).1) (bfield_finite _ c₁ X₀ _ U))

/-- **(e.bmoments)** (12:338-344) for polynomials: `|E_{m'}[R(B_{m'})]| ≤ A C (log β_m)^{9(D+1)}`. -/
theorem EB_moment (K : Construction N ε) {c₁ : ℝ} (hc₁ : LogRadius N c₁) (hTl : Tail.Stmt N ε K)
    (hTG : TreeGauge.Stmt N) (D : ℕ) : ∃ C B₀ : ℝ, 0 ≤ C ∧ Real.exp 2 ≤ B₀ ∧
      ∀ X₀ : Lie N, ‖X₀‖ = 1 → ∀ (Fl : Flow K) (m m' : ℕ) (h : Fl.Def m'), B₀ ≤ Fl.βs m →
      Fl.βs m / 2 ≤ Fl.βs m' → Fl.βs m' ≤ Fl.βs m → ∀ (R : ZPoly N), R.DegLE D → R.IsSymm →
      ∀ ν A : ℝ, 0 ≤ ν → 0 ≤ A → ZPoly.wnorm ν R ≤ ENNReal.ofReal A →
        |EB Fl c₁ X₀ m m' h R| ≤ A * C * Real.log (Fl.βs m) ^ (9 * (D + 1)) := by
  obtain ⟨c, B₀, hc, hB₀, hS⟩ := good_event K hc₁ hTl hTG
  obtain ⟨C, hC, hmom⟩ := moment D hc
  refine ⟨C, B₀, hC, hB₀, ?_⟩
  intro X₀ hX₀ Fl m m' h hβ h1 h2 R hD hSy ν A hν hA hn
  haveI := YMFlow.Lib.Misc.isProbabilityMeasure_law Fl m' h
  obtain ⟨S, hSm, hSb, hSq⟩ := hS X₀ hX₀ Fl m m' h hβ h1 h2
  have hβe : Real.exp 2 ≤ Fl.βs m := hB₀.trans hβ
  have hβ0 : 0 < Fl.βs m := (Real.exp_pos _).trans_le hβe
  have hL : 2 ≤ Real.log (Fl.βs m) := (Real.le_log_iff_exp_le hβ0).2 hβe
  have h3 := Real.add_one_le_exp (2 : ℝ)
  exact hmom (Fl.law m' h) hSm (α := Fl.βs m') (L := Real.log (Fl.βs m)) (by linarith) (by linarith)
    (by rw [Real.exp_log hβ0]; exact h2) hA hSq
    (fun U hU => abs_zeval_le hD hSy hν hA hn (bfield_finite _ c₁ X₀ _ U) (hSb U hU))
    (fun U _ => abs_zeval_le hD hSy hν hA hn (bfield_finite _ c₁ X₀ _ U)
      (YMFlow.Lib.Haar.norm_Bfield_le hc₁ hX₀ _ U))

/-- `T_i = Σ_{j≤n} s^j E_{m+i}[P_{i,j}(B_{m+i})]` (12:346). -/
@[expose] noncomputable def Tsum {K : Construction N ε} (H : HaarChart N) {n : ℕ} (Fd : PertFlow K n)
    (F : Field ℤ (SU N) → ℝ) (Fl : Flow K) (c₁ : ℝ) (X₀ : Lie N) (m i : ℕ) (h : Fl.Def (m + i)) : ℝ :=
  ∑ j ∈ range (n + 1), (Fl.βs m ^ (-(1 / 2 : ℝ))) ^ j *
    EB Fl c₁ X₀ m (m + i) h (Ploc K H n Fd.W Fd.a m F i j)

/-- The conclusion of l.localcoeff (i) used in Step 3. -/
@[expose] def PBound (K : Construction N ε) (H : HaarChart N) {n : ℕ} (Fd : PertFlow K n) (F : Field ℤ (SU N) → ℝ)
    (ν C : ℝ) : Prop := ∀ m i j : ℕ, j ≤ n → (Ploc K H n Fd.W Fd.a m F i j).IsSymm ∧
      (Ploc K H n Fd.W Fd.a m F i j).DegLE j ∧ ZPoly.wnorm ν (Ploc K H n Fd.W Fd.a m F i j) ≤ ENNReal.ofReal C

/-- **The difference polynomial of one step** (12:350-354): its expectation is at most
`C (1+i)^{q+2} β_m^{-q-2} (log β_m)^{9(2n+1)}`. -/
theorem diff_EB (K : Construction N ε) (hBE : BetaExp.Stmt N ε K) (q : ℕ) (Fd : PertFlow K (2 * q + 3))
    (H : HaarChart N) {c₁ : ℝ} (hc₁ : LogRadius N c₁) (hTl : Tail.Stmt N ε K) (hTG : TreeGauge.Stmt N)
    (hT : TPF N) (hB : M2.FormalZ.PartBound K) (hA : M2.FormalZ.PartAlg K) (F : Field ℤ (SU N) → ℝ)
    {ν C₀ : ℝ} (hν : 0 < ν) (hP : PBound K H Fd F ν C₀) : ∃ C B₀ : ℝ, 0 ≤ C ∧ 1 ≤ B₀ ∧
      ∀ X₀ : Lie N, ‖X₀‖ = 1 → ∀ (Fl : Flow K) (m i : ℕ), B₀ * (2 + (i : ℝ)) ^ 2 ≤ Fl.βs m →
      ∀ h : Fl.Def (m + (i + 1)), Fl.βs m / 2 ≤ Fl.βs (m + (i + 1)) → Fl.βs (m + (i + 1)) ≤ Fl.βs m →
      Fl.βs (m + i) ≤ Fl.βs m →
        |EB Fl c₁ X₀ m (m + (i + 1)) h
          ((∑ l ∈ range (2 * q + 3 + 1), (Fl.βs m ^ (-(1 / 2 : ℝ))) ^ l • stepMap K H (2 * q + 3) Fd.W (m + i)
              (Fl.βs (m + i) ^ (-(1 / 2 : ℝ))) (Real.sqrt (Fl.βs (m + i) / Fl.βs (m + (i + 1))))
              (Ploc K H (2 * q + 3) Fd.W Fd.a m F i l)) -
            ∑ J ∈ range (2 * q + 3 + 1), (Fl.βs m ^ (-(1 / 2 : ℝ))) ^ J •
              Ploc K H (2 * q + 3) Fd.W Fd.a m F (i + 1) J)| ≤
          C * ((1 + (i : ℝ)) ^ (q + 2) * Real.log (Fl.βs m) ^ (9 * (2 * (2 * q + 3) + 1))) *
            Fl.βs m ^ (-((q : ℝ) + 2)) := by
  obtain ⟨Cg, Bg, hCg, hBg, hg⟩ := gfac_bound hBE q _ rfl Fd
  obtain ⟨ν', Cv, hν', hCv, hV⟩ := avg_bound K H Fd hT hB (C := C₀) hν
  obtain ⟨Cm, Bm, hCm, hBm, hmo⟩ := EB_moment K hc₁ hTl hTG (2 * (2 * q + 3))
  refine ⟨(((2 * q + 3 : ℕ) : ℝ) + 1) ^ 3 * (Cg * Cv) * Cm, max Bg Bm, by positivity,
    hBg.trans (le_max_left _ _), ?_⟩
  intro X₀ hX₀ Fl m i hβ h h1 h2 h3
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hsq : (1 : ℝ) ≤ (2 + (i : ℝ)) ^ 2 := by nlinarith
  have hβg : Bg * (2 + (i : ℝ)) ^ 2 ≤ Fl.βs m :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans hβ
  have hβm : Bm ≤ Fl.βs m := by
    have : 1 ≤ max Bg Bm := hBg.trans (le_max_left _ _)
    nlinarith [le_max_right Bg Bm]
  have hβ0 : 0 ≤ Fl.βs m := ((Real.exp_pos _).le.trans hBm).trans hβm
  set E := Cg * (1 + (i : ℝ)) ^ (q + 2) * Fl.βs m ^ (-((q : ℝ) + 2)) with hE
  have hE0 : 0 ≤ E := by positivity
  rw [step_diff K H Fd F m i]
  obtain ⟨d1, d2, d3⟩ := diff_bound K H Fd hT hA hE0 hCv (m + i)
    (fun l => Ploc K H (2 * q + 3) Fd.W Fd.a m F i l)
    (gfac Fd.a m (2 * q + 3) i (Fl.βs m ^ (-(1 / 2 : ℝ))) (Fl.βs (m + i) ^ (-(1 / 2 : ℝ)))
      (Real.sqrt (Fl.βs (m + i) / Fl.βs (m + (i + 1))))) hν
    (fun l hl => ⟨(hP m i l hl).2.1, (hP m i l hl).1,
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hP m i l hl).2.2⟩)
    (hg Fl m i hβg h (by linarith))
    (fun l hl k hk j hj => hV k hk j hj (m + i) _
      (fun d hd => (hP m i l hl).2.1 d (by omega)) (hP m i l hl).1 (hP m i l hl).2.2)
  refine (hmo X₀ hX₀ Fl m _ h hβm h1 h2 _ d1 d2 ν' _ hν'.le (by positivity) d3).trans (le_of_eq ?_)
  rw [hE]; ring

theorem EB_sub {K : Construction N ε} (Fl : Flow K) {c₁ : ℝ} (hc₁ : LogRadius N c₁) {X₀ : Lie N}
    (hX₀ : ‖X₀‖ = 1) (m m' : ℕ) (h : Fl.Def m') {P Q : ZPoly N} {D : ℕ} (hP : Good P D) (hQ : Good Q D) :
    EB Fl c₁ X₀ m m' h (P - Q) = EB Fl c₁ X₀ m m' h P - EB Fl c₁ X₀ m m' h Q := by
  unfold EB
  rw [← integral_sub (EB_integrable Fl hc₁ hX₀ m m' h hP) (EB_integrable Fl hc₁ hX₀ m m' h hQ)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  have := eval_add_fin (P - Q) Q (bfield_finite (Fl.βs m') c₁ X₀ (cubeRadius Fl m) U) (hP.sub hQ).1 hQ.1
  rw [sub_add_cancel] at this
  change (P - Q).eval _ = _ - _
  rw [this]; ring

/-- The number of steps is of order `log β`, so that `B₀(2+i)² ≤ β` for `i < i_*` and `β` large. -/
theorem steps_sq (q : ℕ) {c : ℝ} (hc : 0 < c) (B₀ : ℝ) (hB₀ : 0 ≤ B₀) : ∃ B : ℝ, 1 ≤ B ∧ ∀ β : ℝ, B ≤ β →
    ∀ i < ⌈((q : ℝ) + 2) / c * Real.log β⌉₊, B₀ * (2 + (i : ℝ)) ^ 2 ≤ β := by
  obtain ⟨C, hC, h⟩ := log_pow_le 2 (r := 1 / 2) (by norm_num)
  set κ := 2 + ((q : ℝ) + 2) / c with hκ
  have hκ0 : 0 < κ := by positivity
  refine ⟨max 1 ((B₀ * κ ^ 2 * C) ^ 2), le_max_left _ _, fun β hβ i hi => ?_⟩
  have hβ1 : 1 ≤ β := (le_max_left _ _).trans hβ
  have h1 := steps_le q hc hβ1
  have h2 : (2 + (i : ℝ)) ≤ κ * (1 + Real.log β) := by
    have : ((i + 1 : ℕ) : ℝ) ≤ (⌈((q : ℝ) + 2) / c * Real.log β⌉₊ : ℝ) := by exact_mod_cast hi
    push_cast at this; linarith
  have h3 : B₀ * κ ^ 2 * C ≤ β ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le ((le_max_right _ _).trans hβ)
  have h4 := h β hβ1
  calc B₀ * (2 + (i : ℝ)) ^ 2 ≤ B₀ * (κ * (1 + Real.log β)) ^ 2 := by gcongr
    _ = B₀ * κ ^ 2 * (1 + Real.log β) ^ 2 := by ring
    _ ≤ B₀ * κ ^ 2 * (C * β ^ (1 / 2 : ℝ)) := by gcongr
    _ = B₀ * κ ^ 2 * C * β ^ (1 / 2 : ℝ) := by ring
    _ ≤ β ^ (1 / 2 : ℝ) * β ^ (1 / 2 : ℝ) := by gcongr
    _ = β := by rw [← Real.rpow_add (by linarith)]; norm_num

/-- `(1+i)^{q+2} (log β)^k β^{-q-2} ≤ Cβ^{-q-7/4}` for `i < i_*`. -/
theorem steps_log (q k : ℕ) {c : ℝ} (hc : 0 < c) : ∃ C : ℝ, 0 ≤ C ∧ ∀ β : ℝ, 1 ≤ β →
    ∀ i < ⌈((q : ℝ) + 2) / c * Real.log β⌉₊,
      ((1 + (i : ℝ)) ^ (q + 2) * Real.log β ^ k) * β ^ (-((q : ℝ) + 2)) ≤ C * β ^ (-((q : ℝ) + 7 / 4)) := by
  obtain ⟨C, hC, h⟩ := log_pow_le (q + 2 + k) (r := 1 / 4) (by norm_num)
  set κ := 2 + ((q : ℝ) + 2) / c with hκ
  have hκ0 : 0 < κ := by positivity
  refine ⟨κ ^ (q + 2) * C, by positivity, fun β hβ i hi => ?_⟩
  have hβ0 : 0 < β := by linarith
  have hl : 0 ≤ Real.log β := Real.log_nonneg hβ
  have h1 := steps_le q hc hβ
  have h2 : (1 + (i : ℝ)) ≤ κ * (1 + Real.log β) := by
    have : (i : ℝ) ≤ (⌈((q : ℝ) + 2) / c * Real.log β⌉₊ : ℝ) := by exact_mod_cast hi.le
    linarith
  calc _ ≤ ((κ * (1 + Real.log β)) ^ (q + 2) * (1 + Real.log β) ^ k) * β ^ (-((q : ℝ) + 2)) := by
        gcongr; linarith
    _ = κ ^ (q + 2) * (1 + Real.log β) ^ (q + 2 + k) * β ^ (-((q : ℝ) + 2)) := by
        rw [mul_pow, pow_add _ (q + 2) k]; ring
    _ ≤ κ ^ (q + 2) * (C * β ^ (1 / 4 : ℝ)) * β ^ (-((q : ℝ) + 2)) := by gcongr; exact h β hβ
    _ = κ ^ (q + 2) * C * (β ^ (1 / 4 : ℝ) * β ^ (-((q : ℝ) + 2))) := by ring
    _ = _ := by rw [← Real.rpow_add hβ0]; ring_nf

/-- The algebra of `T_i - T_{i+1}`: the errors of l.backstep plus the expectation of the difference
polynomial. -/
theorem Tsum_sub {K : Construction N ε} (H : HaarChart N) {n : ℕ} (Fd : PertFlow K n) (hT : TPF N)
    (hB : M2.FormalZ.PartBound K) (hA : M2.FormalZ.PartAlg K) (F : Field ℤ (SU N) → ℝ) (Fl : Flow K)
    {c₁ : ℝ} (hc₁ : LogRadius N c₁) {X₀ : Lie N} (hX₀ : ‖X₀‖ = 1) (m i : ℕ) (h : Fl.Def (m + i))
    (h' : Fl.Def (m + (i + 1))) (s' ϱ' : ℝ) (hP : ∀ i, ∀ j ≤ n, Good (Ploc K H n Fd.W Fd.a m F i j) n) :
    Tsum H Fd F Fl c₁ X₀ m i h - Tsum H Fd F Fl c₁ X₀ m (i + 1) h' =
      (∑ l ∈ range (n + 1), (Fl.βs m ^ (-(1 / 2 : ℝ))) ^ l *
        (EB Fl c₁ X₀ m (m + i) h (Ploc K H n Fd.W Fd.a m F i l) - EB Fl c₁ X₀ m (m + (i + 1)) h'
          (stepMap K H n Fd.W (m + i) s' ϱ' (Ploc K H n Fd.W Fd.a m F i l)))) +
      EB Fl c₁ X₀ m (m + (i + 1)) h'
        ((∑ l ∈ range (n + 1), (Fl.βs m ^ (-(1 / 2 : ℝ))) ^ l •
            stepMap K H n Fd.W (m + i) s' ϱ' (Ploc K H n Fd.W Fd.a m F i l)) -
          ∑ J ∈ range (n + 1), (Fl.βs m ^ (-(1 / 2 : ℝ))) ^ J • Ploc K H n Fd.W Fd.a m F (i + 1) J) := by
  have g1 : ∀ l ∈ range (n + 1), Good (stepMap K H n Fd.W (m + i) s' ϱ' (Ploc K H n Fd.W Fd.a m F i l))
      (n + n) := fun l hl => stepMap_good K H Fd hT hB hA (hP i l (by simpa [Nat.lt_succ_iff] using hl)) _ _ _
  have g2 : ∀ J ∈ range (n + 1), Good (Ploc K H n Fd.W Fd.a m F (i + 1) J) (n + n) := fun J hJ =>
    (hP (i + 1) J (by simpa [Nat.lt_succ_iff] using hJ)).mono (by omega)
  rw [EB_sub Fl hc₁ hX₀ m _ h' (Good.sum _ fun l hl => (g1 l hl).smul _)
    (Good.sum _ fun J hJ => (g2 J hJ).smul _), EB_lin Fl hc₁ hX₀ m _ h' _ _ _ g1,
    EB_lin Fl hc₁ hX₀ m _ h' _ _ _ g2]
  simp only [Tsum, mul_sub, Finset.sum_sub_distrib]
  ring

/-- **Step 3** (12:345-354): (e.localstep). -/
theorem step3 (K : Construction N ε) (hBM : BackstepM.Stmt N ε K) (hBE : BetaExp.Stmt N ε K) (q : ℕ)
    (Fd : PertFlow K (2 * q + 3)) (H : HaarChart N) {c₁ : ℝ} (hc₁ : LogRadius N c₁)
    (hTl : Tail.Stmt N ε K) (hTG : TreeGauge.Stmt N) (hT : TPF N) (hB : M2.FormalZ.PartBound K)
    (hA : M2.FormalZ.PartAlg K) (hL : M2.FormalZ.PartLin K) (F : Field ℤ (SU N) → ℝ)
    {ν C₀ : ℝ} (hν : 0 < ν) (hP : PBound K H Fd F ν C₀) {c : ℝ} (hc : 0 < c) :
    ∃ A₃ B₀ : ℝ, 0 ≤ A₃ ∧ ∀ X₀ : Lie N, ‖X₀‖ = 1 → ∀ (Fl : Flow K) (m : ℕ), B₀ ≤ Fl.βs m →
      (∀ m' (hm1 : Fl.Def (m' + 1)), (Fl.jointLaw m' hm1).map Prod.fst = Fl.law m' hm1.prev) →
      ∀ i < ⌈((q : ℝ) + 2) / c * Real.log (Fl.βs m)⌉₊, ∀ (h : Fl.Def (m + i)) (h' : Fl.Def (m + (i + 1))),
      Fl.βs (m + i) ≤ Fl.βs m → Fl.βs m / 2 ≤ Fl.βs (m + (i + 1)) → Fl.βs (m + (i + 1)) ≤ Fl.βs m →
        |Tsum H Fd F Fl c₁ X₀ m i h - Tsum H Fd F Fl c₁ X₀ m (i + 1) h'| ≤
          A₃ * Fl.βs m ^ (-((q : ℝ) + 7 / 4)) := by
  obtain ⟨Cb, Bb, hCb, hb⟩ := backstep_int K hBM q Fd H hc₁ hT hB hA hL (C₀ := C₀) hν
  obtain ⟨Cd, Bd, hCd, hBd, hd⟩ := diff_EB K hBE q Fd H hc₁ hTl hTG hT hB hA F hν hP
  obtain ⟨Bs, hBs, hs⟩ := steps_sq q hc Bd (by linarith)
  obtain ⟨Cl, hCl, hl⟩ := steps_log q (9 * (2 * (2 * q + 3) + 1)) hc
  refine ⟨((2 * q + 3 + 1 : ℕ) : ℝ) * Cb + Cd * Cl, max Bb Bs, by positivity, ?_⟩
  intro X₀ hX₀ Fl m hβ hfst i hi h h' h1 h2 h3
  have hβb := (le_max_left _ _).trans hβ
  have hβs := (le_max_right _ _).trans hβ
  have hβ1 : 1 ≤ Fl.βs m := hBs.trans hβs
  have hG : ∀ i, ∀ j ≤ 2 * q + 3, Good (Ploc K H (2 * q + 3) Fd.W Fd.a m F i j) (2 * q + 3) :=
    fun i j hj => ⟨fun d hd => (hP m i j hj).2.1 d (by omega), (hP m i j hj).1, ν, hν,
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hP m i j hj).2.2⟩
  have hX0 : 0 ≤ Fl.βs m ^ (-((q : ℝ) + 7 / 4)) := Real.rpow_nonneg (by linarith) _
  have hsn : 0 ≤ Fl.βs m ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by linarith) _
  have hs1 : Fl.βs m ^ (-(1 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hβ1 (by norm_num)
  rw [Tsum_sub H Fd hT hB hA F Fl hc₁ hX₀ m i h h' (Fl.βs (m + i) ^ (-(1 / 2 : ℝ)))
    (Real.sqrt (Fl.βs (m + i) / Fl.βs (m + (i + 1)))) hG, add_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ l ∈ range (2 * q + 3 + 1), |(Fl.βs m ^ (-(1 / 2 : ℝ))) ^ l *
        (EB Fl c₁ X₀ m (m + i) h (Ploc K H (2 * q + 3) Fd.W Fd.a m F i l) -
          EB Fl c₁ X₀ m (m + (i + 1)) h' (stepMap K H (2 * q + 3) Fd.W (m + i)
            (Fl.βs (m + i) ^ (-(1 / 2 : ℝ))) (Real.sqrt (Fl.βs (m + i) / Fl.βs (m + (i + 1))))
            (Ploc K H (2 * q + 3) Fd.W Fd.a m F i l)))| ≤ Cb * Fl.βs m ^ (-((q : ℝ) + 7 / 4)) := by
      intro l hl
      have hl' : l ≤ 2 * q + 3 := by simpa [Nat.lt_succ_iff] using hl
      rw [abs_mul, abs_of_nonneg (pow_nonneg hsn l)]
      have := hb X₀ hX₀ Fl m (m + i) hβb (by omega) h' h2 (hfst _ h') _ (hG i l hl').1 (hG i l hl').2.1
        (hP m i l hl').2.2
      exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hsn hs1)).trans this
    refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
    rw [Finset.sum_const, card_range, nsmul_eq_mul, mul_assoc]
  · refine (hd X₀ hX₀ Fl m i (hs _ hβs i hi) h' h2 h3 h1).trans ?_
    rw [mul_assoc Cd, mul_assoc Cd]
    exact mul_le_mul_of_nonneg_left (hl _ hβ1 i hi) hCd

end YMFlow.M2.Proofs.LocalExp
