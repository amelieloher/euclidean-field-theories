module

public import YMFlow.M2.Proofs.LocalExp.Step2

/-!
# p.local, Step 4 (12:356-360): the assembly

The inputs of `step4` (the arithmetic): `T_i` from Steps 2 and 3, at `i_* = ⌈(q+2)/c log β_m⌉` the bounds of
l.localcoeff (ii) and (e.bmoments), and the limits `lim_i P_{i,j}(0)`, which vanish for odd `j`.
-/

public section

open MeasureTheory Finset Filter
open scoped ENNReal

namespace YMFlow.M2.Proofs.LocalExp

open YMFlow M2 YMFlow.Lib.Poly

variable {N : ℕ} {ε : ℝ}

/-- `i_* G ≤ β` for `β` large. -/
theorem steps_lin (q : ℕ) {c : ℝ} (hc : 0 < c) (G : ℝ) (hG : 0 ≤ G) : ∃ B : ℝ, 1 ≤ B ∧ ∀ β : ℝ, B ≤ β →
    (⌈((q : ℝ) + 2) / c * Real.log β⌉₊ : ℝ) * G ≤ β := by
  obtain ⟨B, hB, h⟩ := steps_sq q hc G hG
  refine ⟨B, hB, fun β hβ => ?_⟩
  have h1 := h β hβ
  rcases Nat.eq_zero_or_pos ⌈((q : ℝ) + 2) / c * Real.log β⌉₊ with h0 | h0
  · rw [h0]; simp; linarith
  · have h2 := h1 (⌈((q : ℝ) + 2) / c * Real.log β⌉₊ - 1) (by omega)
    rw [Nat.cast_sub h0, Nat.cast_one] at h2
    have hI : (0 : ℝ) ≤ (⌈((q : ℝ) + 2) / c * Real.log β⌉₊ : ℝ) := Nat.cast_nonneg _
    refine le_trans ?_ h2
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by nlinarith) hG

/-- The conclusions (ii) and the parity of l.localcoeff used in Step 4. -/
@[expose] def PDecay (K : Construction N ε) (H : HaarChart N) {n : ℕ} (Fd : PertFlow K n)
    (F : Field ℤ (SU N) → ℝ) (c ν C : ℝ) : Prop := ∀ m i j : ℕ, j ≤ n →
      ZPolyParity (Ploc K H n Fd.W Fd.a m F i j) j ∧
      ZPoly.wnorm ν (nonConst (Ploc K H n Fd.W Fd.a m F i j)) ≤
        ENNReal.ofReal (C * (1 + (i : ℝ)) ^ (2 * j) * Real.exp (-(c * i))) ∧
      |constTerm (Ploc K H n Fd.W Fd.a m F (i + 1) j) - constTerm (Ploc K H n Fd.W Fd.a m F i j)| ≤
        C * (1 + (i : ℝ)) ^ (2 * j) * Real.exp (-(c * i))

/-- `L_{m,j} = lim_i P_{i,j}(0)`. -/
@[expose] noncomputable def Llim (K : Construction N ε) (H : HaarChart N) {n : ℕ} (Fd : PertFlow K n)
    (F : Field ℤ (SU N) → ℝ) (m j : ℕ) : ℝ :=
  limUnder atTop fun i => constTerm (Ploc K H n Fd.W Fd.a m F i j)

theorem Llim_odd (K : Construction N ε) (H : HaarChart N) {n : ℕ} (Fd : PertFlow K n)
    (F : Field ℤ (SU N) → ℝ) {c ν C : ℝ} (hD : PDecay K H Fd F c ν C) (m : ℕ) {j : ℕ} (hj : j ≤ n)
    (ho : Odd j) : Llim K H Fd F m j = 0 := by
  have h0 : (fun i => constTerm (Ploc K H n Fd.W Fd.a m F i j)) = fun _ => 0 := by
    funext i
    unfold constTerm
    rw [(hD m i j hj).1 0 (by simpa using ho)]
    rfl
  unfold Llim
  rw [h0]
  exact tendsto_const_nhds.limUnder_eq

/-- The tails `|P_{i,j}(0) - L_{m,j}| ≤ A (1+i)^{2n} e^{-ci}` and the bound of `L_{m,j}`. -/
theorem Llim_tail (K : Construction N ε) (H : HaarChart N) {n : ℕ} (Fd : PertFlow K n)
    (F : Field ℤ (SU N) → ℝ) {c ν C : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hP : PBound K H Fd F ν C)
    (hD : PDecay K H Fd F c ν C) :
    ∃ A₅ Lb : ℝ, 0 ≤ A₅ ∧ ∀ m j, j ≤ n →
      (∀ i : ℕ, |constTerm (Ploc K H n Fd.W Fd.a m F i j) - Llim K H Fd F m j| ≤
        A₅ * ((1 + (i : ℝ)) ^ (2 * n) * Real.exp (-(c * i)))) ∧ |Llim K H Fd F m j| ≤ Lb := by
  choose Ct hCt ht using fun p : ℕ => tail_le p hc
  set S := ∑ j ∈ range (n + 1), Ct (2 * j) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => hCt _
  have key : ∀ m j, j ≤ n → ∀ i : ℕ, |constTerm (Ploc K H n Fd.W Fd.a m F i j) - Llim K H Fd F m j| ≤
      C * S * ((1 + (i : ℝ)) ^ (2 * n) * Real.exp (-(c * i))) := fun m j hj i => by
    have hd : ∀ i : ℕ, dist (constTerm (Ploc K H n Fd.W Fd.a m F i j))
        (constTerm (Ploc K H n Fd.W Fd.a m F i.succ j)) ≤
          C * (1 + (i : ℝ)) ^ (2 * j) * Real.exp (-(c * i)) := fun i => by
      rw [Real.dist_eq, abs_sub_comm]; exact (hD m i j hj).2.2
    have hs := summable_pow_exp (2 * j) hc C
    have hlim : Tendsto (fun i => constTerm (Ploc K H n Fd.W Fd.a m F i j)) atTop
        (nhds (Llim K H Fd F m j)) :=
      tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (cauchySeq_of_dist_le_of_summable _ hd hs))
    have h1 := dist_le_tsum_of_dist_le_of_tendsto _ hd hs hlim i
    rw [Real.dist_eq] at h1
    refine h1.trans ?_
    have h2 := ht (2 * j) i
    have h3 : Ct (2 * j) ≤ S := Finset.single_le_sum (f := fun j => Ct (2 * j)) (fun j _ => hCt _)
      (mem_range.2 (by omega))
    have h4 : (1 + (i : ℝ)) ^ (2 * j) ≤ (1 + (i : ℝ)) ^ (2 * n) :=
      pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]) (by omega)
    simp only [mul_assoc, tsum_mul_left]
    refine mul_le_mul_of_nonneg_left (h2.trans ?_) hC
    rw [mul_assoc]
    gcongr
  refine ⟨C * S, C + C * S, by positivity, fun m j hj => ⟨key m j hj, ?_⟩⟩
  have h0 := key m j hj 0
  have h1 := abs_const_le hC (hP m 0 j hj).2.2
  simp only [Nat.cast_zero, add_zero, one_pow, mul_zero, neg_zero, Real.exp_zero, mul_one] at h0
  have := abs_sub_abs_le_abs_sub (Llim K H Fd F m j) (constTerm (Ploc K H n Fd.W Fd.a m F 0 j))
  rw [abs_sub_comm] at h0
  linarith

/-- `|E_{m'}[R(B_{m'})] - R(0)|` from the norm of `R - R(0)`. -/
theorem EB_const {K : Construction N ε} (Fl : Flow K) {c₁ : ℝ} (hc₁ : LogRadius N c₁) {X₀ : Lie N}
    (hX₀ : ‖X₀‖ = 1) (m m' : ℕ) (h : Fl.Def m') {R : ZPoly N} {D : ℕ} (hR : Good R D) :
    EB Fl c₁ X₀ m m' h R - constTerm R = EB Fl c₁ X₀ m m' h (nonConst R) := by
  haveI := YMFlow.Lib.Misc.isProbabilityMeasure_law Fl m' h
  have hN : Good (nonConst R) D := by
    obtain ⟨hD, hS, ν, hν, hn⟩ := hR
    exact ⟨nonConst_degLE hD, nonConst_symm hS, ν, hν, ne_top_of_le_ne_top hn (wnorm_nonConst_le ν R)⟩
  have e : EB Fl c₁ X₀ m m' h R = ∫ U, (constTerm R +
      (nonConst R).eval (Bfield (Fl.βs m') c₁ X₀ (cubeRadius Fl m) U)) ∂(Fl.law m' h) :=
    integral_congr_ae (Eventually.of_forall fun U => eval_split hR.1 (bfield_finite _ c₁ X₀ _ U))
  rw [e, integral_add (integrable_const _) (EB_integrable Fl hc₁ hX₀ m m' h hN), integral_const,
    probReal_univ, one_smul]
  unfold EB
  ring

/-- The end of the chain (12:358): `|E[P_{i_*,j}(B)] - P_{i_*,j}(0)|`. -/
theorem end_bound (K : Construction N ε) (H : HaarChart N) {n : ℕ} (Fd : PertFlow K n)
    {c₁ : ℝ} (hc₁ : LogRadius N c₁) (hTl : Tail.Stmt N ε K) (hTG : TreeGauge.Stmt N)
    (F : Field ℤ (SU N) → ℝ) {c ν C : ℝ} (hC : 0 ≤ C) (hν : 0 < ν) (hP : PBound K H Fd F ν C)
    (hD : PDecay K H Fd F c ν C) : ∃ A₄ B₀ : ℝ, 0 ≤ A₄ ∧ 1 ≤ B₀ ∧ ∀ X₀ : Lie N, ‖X₀‖ = 1 →
      ∀ (Fl : Flow K) (m i : ℕ) (h : Fl.Def (m + i)), B₀ ≤ Fl.βs m → Fl.βs m / 2 ≤ Fl.βs (m + i) →
      Fl.βs (m + i) ≤ Fl.βs m → ∀ j ≤ n,
        |EB Fl c₁ X₀ m (m + i) h (Ploc K H n Fd.W Fd.a m F i j) -
          constTerm (Ploc K H n Fd.W Fd.a m F i j)| ≤
          A₄ * ((1 + (i : ℝ)) ^ (2 * n) * Real.exp (-(c * i)) * (1 + Real.log (Fl.βs m)) ^ (9 * (n + 1))) := by
  obtain ⟨Cm, Bm, hCm, hBm, hmo⟩ := EB_moment K hc₁ hTl hTG n
  have hB1 : 1 ≤ Bm := by linarith [Real.add_one_le_exp (2 : ℝ)]
  refine ⟨C * Cm, Bm, by positivity, hB1, ?_⟩
  intro X₀ hX₀ Fl m i h hβ h1 h2 j hj
  have hG : Good (Ploc K H n Fd.W Fd.a m F i j) n := ⟨fun d hd => (hP m i j hj).2.1 d (by omega),
    (hP m i j hj).1, ν, hν, ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hP m i j hj).2.2⟩
  rw [EB_const Fl hc₁ hX₀ m (m + i) h hG]
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hl : 0 ≤ Real.log (Fl.βs m) := Real.log_nonneg (hB1.trans hβ)
  refine (hmo X₀ hX₀ Fl m _ h hβ h1 h2 _ (nonConst_degLE hG.1) (nonConst_symm hG.2.1) ν _ hν.le
    (by positivity) (hD m i j hj).2.1).trans ?_
  have h3 : (1 + (i : ℝ)) ^ (2 * j) ≤ (1 + (i : ℝ)) ^ (2 * n) :=
    pow_le_pow_right₀ (by linarith) (by omega)
  calc _ ≤ C * (1 + (i : ℝ)) ^ (2 * n) * Real.exp (-(c * i)) * Cm *
        (1 + Real.log (Fl.βs m)) ^ (9 * (n + 1)) := by gcongr; linarith
    _ = _ := by ring

/-- The first marginals of the joint laws, for all levels of all flows (M1 `jointLaw_fst`). -/
@[expose] def FstMarginal (K : Construction N ε) : Prop := ∀ (Fl : Flow K) (m' : ℕ) (hm1 : Fl.Def (m' + 1)),
  (Fl.jointLaw m' hm1).map Prod.fst = Fl.law m' hm1.prev

/-- **Steps 1–4** (12:327-360): (e.localexp) at the levels with `β_m ≥ B₀`. -/
theorem large (K : Construction N ε) (hfst : FstMarginal K) (hBM : BackstepM.Stmt N ε K)
    (hBE : BetaExp.Stmt N ε K) (hTl : Tail.Stmt N ε K) (hTG : TreeGauge.Stmt N) (hT : TPF N)
    (hB : M2.FormalZ.PartBound K) (hA : M2.FormalZ.PartAlg K) (hL : M2.FormalZ.PartLin K) {c₁ : ℝ}
    (hc₁ : LogRadius N c₁) {X₀ : Lie N} (hX₀ : ‖X₀‖ = 1) (q : ℕ) (Fd : PertFlow K (2 * q + 3))
    (H : HaarChart N) {F : Field ℤ (SU N) → ℝ} {X : Finset (Link ℤ)}
    (hDep : DependsOn F (X : Set (Link ℤ))) (hCk : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) F X) (hinv : GaugeInv F)
    {c ν C : ℝ} (hc : 0 < c) (hν : 0 < ν) (hC : 0 ≤ C) (hP : PBound K H Fd F ν C)
    (hD : PDecay K H Fd F c ν C) (Cx : ℝ) (hCx : 0 < Cx) :
    ∃ B₀ C' : ℝ, ∀ (Fl : Flow K) (M : ℕ), 0 ≤ Fl.βs M →
      (∀ m' : ℕ, (m' : ℝ) ≤ M + Fl.βs M / Cx → Fl.Def m') → ∀ m ≤ M, ∀ hm : Fl.Def m, B₀ ≤ Fl.βs m →
        |expM Fl m hm F - ∑ j ∈ range (q + 1), Llim K H Fd F m (2 * j) * Fl.βs m ^ (-(j : ℤ))| ≤
          C' * Fl.βs m ^ (-((q : ℤ) + 1)) := by
  obtain ⟨A₂, B₂, hA₂, h₂⟩ := step2 K q _ rfl Fd H hc₁ hTl hTG hDep hCk hinv hν hP
  obtain ⟨A₃, B₃, hA₃, h₃⟩ := step3 K hBM hBE q Fd H hc₁ hTl hTG hT hB hA hL F hν hP hc
  obtain ⟨A₄, B₄, hA₄, hB₄, h₄⟩ := end_bound K H Fd hc₁ hTl hTG F hC hν hP hD
  obtain ⟨A₅, Lb, hA₅, h₅⟩ := Llim_tail K H Fd F hc hC hP hD
  have hκ : 0 ≤ kappa N * Real.log K.b := by
    have hb : (1 : ℝ) ≤ K.b := by exact_mod_cast (show 1 ≤ K.b by have := K.three_le_b; omega)
    have : 0 ≤ kappa N := by unfold kappa; positivity
    exact mul_nonneg this (Real.log_nonneg hb)
  obtain ⟨B₁, hB₁, h₁⟩ := steps_lin q hc (4 * (kappa N * Real.log K.b) + 2 * Cx) (by positivity)
  obtain ⟨C', hC'⟩ := step4 q (2 * (2 * q + 3)) (9 * (2 * q + 3 + 1)) hc A₂ A₃ A₄ A₅ Lb hA₃
  refine ⟨max (max B₁ B₂) (max B₃ B₄), C', ?_⟩
  intro Fl M hβM hdef m hmM hm hβ
  have hβ1 := (le_max_left B₁ B₂).trans ((le_max_left _ _).trans hβ)
  have hβ2 := (le_max_right B₁ B₂).trans ((le_max_left _ _).trans hβ)
  have hβ3 := (le_max_left B₃ B₄).trans ((le_max_right _ _).trans hβ)
  have hβ4 := (le_max_right B₃ B₄).trans ((le_max_right _ _).trans hβ)
  have hone : 1 ≤ Fl.βs m := hB₁.trans hβ1
  set I := ⌈((q : ℝ) + 2) / c * Real.log (Fl.βs m)⌉₊ with hI
  have hI0 : (0 : ℝ) ≤ I := Nat.cast_nonneg I
  have hIl := h₁ _ hβ1
  rw [← hI] at hIl
  have hIκ : 0 ≤ (I : ℝ) * (kappa N * Real.log K.b) := mul_nonneg hI0 hκ
  have hIx : 0 ≤ (I : ℝ) * Cx := mul_nonneg hI0 hCx.le
  obtain ⟨hDI, hlev⟩ := step1 Fl hκ M Cx hCx hβM hdef m hmM I (by nlinarith)
    (by rw [le_div_iff₀ (by positivity)]; nlinarith)
  have hDi : ∀ i ≤ I, Fl.Def (m + i) := fun i hi => def_mono Fl hDI (by omega)
  classical
  let T : ℕ → ℝ := fun i => if h : Fl.Def (m + i) then Tsum H Fd F Fl c₁ X₀ m i h else 0
  have hTi : ∀ i (h : Fl.Def (m + i)), T i = Tsum H Fd F Fl c₁ X₀ m i h := fun i h => dif_pos h
  have hlog : 1 ≤ (1 + Real.log (Fl.βs m)) ^ (9 * (2 * q + 3 + 1)) :=
    one_le_pow₀ (by linarith [Real.log_nonneg hone])
  refine hC' (Fl.βs m) hone (expM Fl m hm F) T
    (fun j => EB Fl c₁ X₀ m (m + I) hDI (Ploc K H (2 * q + 3) Fd.W Fd.a m F I j))
    (fun j => constTerm (Ploc K H (2 * q + 3) Fd.W Fd.a m F I j)) (Llim K H Fd F m)
    (fun j => Llim K H Fd F m (2 * j)) ?_ ?_ ?_ ?_ ?_ ?_ (fun _ _ => rfl) (h₅ m _ (by omega)).2
  · rw [hTi 0 hm]
    exact h₂ X₀ hX₀ Fl m hm hβ2
  · intro i hi
    rw [← hI] at hi
    rw [hTi i (hDi i hi.le), hTi (i + 1) (hDi (i + 1) hi)]
    exact h₃ X₀ hX₀ Fl m hβ3 (hfst Fl) i hi _ _ (hlev i hi.le).2 (hlev (i + 1) hi).1 (hlev (i + 1) hi).2
  · rw [← hI, hTi I hDI]
    rfl
  · intro j hj
    exact h₄ X₀ hX₀ Fl m I hDI hβ4 (hlev I le_rfl).1 (hlev I le_rfl).2 j (by omega)
  · intro j hj
    refine ((h₅ m j (by omega)).1 I).trans (mul_le_mul_of_nonneg_left ?_ hA₅)
    exact le_mul_of_one_le_right (by positivity) hlog
  · exact fun j hj ho => Llim_odd K H Fd F hD m (by omega) ho

end YMFlow.M2.Proofs.LocalExp
