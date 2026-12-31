module

public import YMFlow.M2.Proofs.OnEvent.LocalPol
public import YMFlow.Lib.Misc.Misc09
public import YMFlow.Lib.Misc.Misc20
public import YMFlow.Lib.Graphs.Graphs05

/-!
# OnEvent: the derivatives of `H_{m+1}` on the event (09:325-343)

The exact formula at the coordinates `B(V)` of `V ∈ 𝒰`: the moments are averages, under the conditional law of `V`,
of functions of `g(V)Q`. They are compared with the averages `⟨f⟩` of the local polynomials: on `χ ≠ 0` the Taylor
expansion is used, on the rest the crude bound `Cβ³`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.OnEvent

open MeasureTheory Finset YMFlow YMFlow.Lib.Poly YMFlow.Lib.Taylor YMFlow.Lib.Graphs

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-! ## A crude bound -/

/-- The `ρ`-term of one link, in the coordinate `X`. -/
def ell1 (x : Lie N × (Fin N → Fin N → ℂ)) : ℝ := rhoE (ent1 (expSU x.1), x.2)

theorem cInf_ell1 : CInf (ell1 (N := N)) := by
  have h0 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun X : Lie N => ent1 (expSU X) := YMFlow.Lib.Taylor.contDiff_expEntries
  have h := h0.comp (contDiff_fst (𝕜 := ℝ) (E := Lie N) (F := Fin N → Fin N → ℂ))
  exact contDiff_rhoE.comp (h.prodMk contDiff_snd)

theorem bound_ell1 (N : ℕ) : ∃ M : ℝ, 1 ≤ M ∧ ∀ αs : List (LieIdx N), αs.length ≤ 3 → ∀ X : Lie N, ‖X‖ ≤ 1 →
    ∀ q : SU N, |pdL ell1 (fun α => lieBasis N α) αs (X, ent1 q)| ≤ M := by
  have hK : IsCompact (Metric.closedBall (0 : Lie N) 1 ×ˢ Set.range (ent1 (N := N))) :=
    (isCompact_closedBall _ _).prod (isCompact_range continuous_ent1)
  have h1 : ∀ αs : List (LieIdx N), ∃ C : ℝ, ∀ z ∈ Metric.closedBall (0 : Lie N) 1 ×ˢ Set.range (ent1 (N := N)),
      ‖pdL ell1 (fun α => lieBasis N α) αs z‖ ≤ C := fun αs =>
    hK.exists_bound_of_continuousOn (cInf_pdL cInf_ell1 _ αs).continuous.continuousOn
  choose C hC using h1
  obtain ⟨M, hM⟩ := ((List.finite_length_le (LieIdx N) 3).image C).bddAbove
  exact ⟨max 1 M, le_max_left _ _, fun αs hα X hX q => (hC αs (X, ent1 q) ⟨by simpa using hX, q, rfl⟩).trans
    ((hM ⟨αs, hα, rfl⟩).trans (le_max_right _ _))⟩

variable {Lc : ℕ+}

/-- The derivatives of `ℒ` at any `Q`. -/
theorem abs_pdL_ellB_le {M : ℝ} (hM1 : 1 ≤ M) (hM : ∀ αs : List (LieIdx N), αs.length ≤ 3 → ∀ X : Lie N, ‖X‖ ≤ 1 →
    ∀ q : SU N, |pdL ell1 (fun α => lieBasis N α) αs (X, ent1 q)| ≤ M) (Y : Link (Torus Lc) → Prop) {s β : ℝ}
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hβ : 0 ≤ β) (V₀ Q : Field (Torus Lc) (SU N)) (B : Field (Torus Lc) (Lie N))
    (hB : ∀ f, ‖s • B f‖ ≤ 1) (L : List (Cs Lc N)) (hL : L ≠ []) (hL3 : L.length ≤ 3) (hY : ∀ b ∈ L, Y b.1) :
    |pdL (ellB Y s β V₀) vC L (B, jmS Q)| ≤ β * M := by
  have hcl : ∀ (f : Link (Torus Lc)) (n : ℕ), ContDiff ℝ (n : WithTop ℕ∞)
      (fun B : Field (Torus Lc) (Lie N) => rhoE (ent1 (wB Y s V₀ B f), jmS Q f)) := fun f n => by
    have := (contDiff_ent1_wB (n := (n : ℕ∞)) Y s V₀ f).prodMk
      (contDiff_const (c := jmS Q f) (𝕜 := ℝ) (E := Field (Torus Lc) (Lie N)) (n := ((n : ℕ∞) : WithTop ℕ∞)))
    exact contDiff_rhoE.comp this
  rw [pdL_eq (cInf_ellB Y s β V₀)]
  simp only [ellB]
  rw [itD_const_mul β L (ContDiff.sum fun f _ => hcl f _).contDiffAt, itD_sum _ L fun f _ => (hcl f _).contDiffAt]
  obtain ⟨b, L', rfl⟩ := List.exists_cons_of_ne_nil hL
  set L := b :: L'
  -- the term of `f` is a function of `B_f`
  have hpr : ∀ (f : Link (Torus Lc)) (ψ : Lie N → ℝ), ContDiff ℝ L.length ψ →
      itD vC (fun B : Field (Torus Lc) (Lie N) => ψ (B f)) L B = itD (fun i : Cs Lc N => vC i f) ψ L (B f) := by
    intro f ψ hψ
    have e := itD_comp_affine (v := vC (N := N)) (ContinuousLinearMap.proj f : Field (Torus Lc) (Lie N) →L[ℝ] Lie N) 0
      (h := ψ) (x := B) L hψ.contDiffAt
    simpa using e
  have hfac : ∀ f, (fun B : Field (Torus Lc) (Lie N) => rhoE (ent1 (wB Y s V₀ B f), jmS Q f)) =
      fun B => (fun X : Lie N => rhoE (ent1 (wB Y s V₀ (fun _ => X) f), jmS Q f)) (B f) := fun f => by
    funext B; simp [wB]
  have hψ : ∀ f, ContDiff ℝ L.length (fun X : Lie N => rhoE (ent1 (wB Y s V₀ (fun _ => X) f), jmS Q f)) := fun f =>
    (hcl f _).comp (contDiff_pi.2 fun _ => contDiff_id)
  rw [Finset.sum_eq_single b.1 (fun f _ hf => by
    rw [hfac f, hpr f _ (hψ f), itD_eq_zero ⟨b, List.mem_cons_self, by rw [vC, atLink, Pi.single_eq_of_ne hf]⟩])
    (by simp), abs_mul, abs_of_nonneg hβ]
  refine mul_le_mul_of_nonneg_left ?_ hβ
  rw [hfac b.1, hpr b.1 _ (hψ b.1)]
  by_cases hall : ∀ a ∈ L, a.1 = b.1
  · have e1 : (fun X : Lie N => rhoE (ent1 (wB Y s V₀ (fun _ => X) b.1), jmS Q b.1)) =
        fun X => (fun X' => ell1 (X', ent1 (Q b.1))) (s • X) := by
      funext X; simp only [wB, if_pos (hY b List.mem_cons_self), ell1, jmS]
    have hc : ContDiff ℝ L.length (fun X' : Lie N => ell1 (X', ent1 (Q b.1))) :=
      (cInf_ell1.of_le (by exact_mod_cast le_top)).comp (contDiff_id.prodMk contDiff_const)
    rw [e1, itD_scale s L hc.contDiffAt, itD_congr_dir (v' := fun i : Cs Lc N => lieBasis N i.2) _ fun a ha => by
      rw [vC, atLink, hall a ha, Pi.single_eq_same],
      ← itD_map (v := fun α => lieBasis N α) Prod.snd, ← pdL_eq cInf_ell1, abs_mul, abs_of_nonneg (pow_nonneg hs _)]
    have h1 := hM (L.map Prod.snd) (by simpa using hL3) (s • B b.1) (hB _) (Q b.1)
    exact (mul_le_mul (pow_le_one₀ hs hs1) h1 (abs_nonneg _) zero_le_one).trans (one_mul M).le
  · push Not at hall
    obtain ⟨a, ha, hab⟩ := hall
    rw [itD_eq_zero ⟨a, ha, by rw [vC, atLink, Pi.single_eq_of_ne (Ne.symm hab)]⟩, abs_zero]
    exact zero_le_one.trans hM1

theorem abs_dop_le {ι : Type} {P : ℝ} (hP : 1 ≤ P) (ℓ : List ι → ℝ) (L : List ι)
    (h : ∀ L', L' ≠ [] → L'.length ≤ 3 → (∀ b ∈ L', b ∈ L) → |ℓ L'| ≤ P) : |dop ℓ L| ≤ 5 * P ^ 3 := by
  have hP0 : 0 ≤ P := zero_le_one.trans hP
  have p2 : P ^ 2 ≤ P ^ 3 := pow_le_pow_right₀ hP (by norm_num)
  have p1 : P ≤ P ^ 2 := by nlinarith
  have hm : ∀ {x y a b : ℝ}, |x| ≤ a → |y| ≤ b → |x * y| ≤ a * b := fun hx hy => by
    rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  rcases L with _ | ⟨c, _ | ⟨b, _ | ⟨a, _ | ⟨_, L⟩⟩⟩⟩
  · simp only [dop, abs_one]; nlinarith
  · simp only [dop, abs_neg]
    exact (h [c] (by simp) (by simp) (by simp)).trans (by nlinarith)
  · simp only [dop]
    have h1 := h [c, b] (by simp) (by simp) (by simp)
    have h2 := hm (h [b] (by simp) (by simp) (by simp)) (h [c] (by simp) (by simp) (by simp))
    rw [abs_le] at h1 h2 ⊢
    constructor <;> nlinarith
  · simp only [dop]
    have hA := h [a] (by simp) (by simp) (by simp)
    have hB := h [b] (by simp) (by simp) (by simp)
    have hC := h [c] (by simp) (by simp) (by simp)
    have h1 := h [c, b, a] (by simp) (by simp) (by simp)
    have h2 := hm (h [c, a] (by simp) (by simp) (by simp)) hB
    have h3 := hm hA (h [c, b] (by simp) (by simp) (by simp))
    have h4 := hm (h [b, a] (by simp) (by simp) (by simp)) hC
    have h5 := hm (hm hA hB) hC
    rw [abs_le] at h1 h2 h3 h4 h5 ⊢
    constructor <;> nlinarith
  · simp only [dop, abs_zero]; positivity

/-- **The crude bound**: the operators are at most `Cβ³`. -/
theorem abs_DLx_le (N : ℕ) : ∃ M : ℝ, 1 ≤ M ∧ ∀ (Lc : ℕ+) (Y : Link (Torus Lc) → Prop) (s β : ℝ), 0 ≤ s → s ≤ 1 →
    1 ≤ β → ∀ (V₀ Q : Field (Torus Lc) (SU N)) (B : Field (Torus Lc) (Lie N)), (∀ f, ‖s • B f‖ ≤ 1) →
    ∀ L : List (Cs Lc N), L.length ≤ 3 → (∀ b ∈ L, Y b.1) →
    |DLx (ellB Y s β V₀) vC L (B, jmS Q)| ≤ M * β ^ 3 := by
  obtain ⟨M, hM1, hM⟩ := bound_ell1 N
  refine ⟨5 * M ^ 3, by have : (1 : ℝ) ≤ M ^ 3 := one_le_pow₀ hM1; linarith,
    fun Lc Y s β hs hs1 hβ V₀ Q B hB L hL3 hY => ?_⟩
  rw [DLx_eq_dop (cInf_ellB Y s β V₀) vC _ L hL3]
  refine (abs_dop_le (one_le_mul_of_one_le_of_one_le hβ hM1) _ L fun L' h1 h2 h3 =>
    abs_pdL_ellB_le hM1 hM Y hs hs1 (zero_le_one.trans hβ) V₀ Q B hB L' h1 h2 fun b hb => hY b (h3 b hb)).trans
    (le_of_eq (by ring))

/-! ## The event setting -/

variable {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ} {χ₀ : ℝ → ℝ} {D : ℝ}

theorem s_le_one (S : EventSetting F m hm1 c₁ χ₀ D) : S.s ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by linarith [YMFlow.Lib.Misc.three_le_beta hm1.prev]) (by norm_num)

/-- The coordinates `B(V)` represent `g(V)V`. -/
theorem wB_Bfld (hc : LogRadius N c₁) (S : EventSetting F m hm1 c₁ χ₀ D) (Y : Link (Torus (F.side (m + 1))) → Prop)
    (hY : ∀ f, Y f → LinkOfCubeT S.o S.RY f) {V : F.Coarse m} (hV : V ∈ S.𝒰) :
    wB Y S.s (gaugeAct (S.g V) V) (S.Bfld V) = gaugeAct (S.g V) V := by
  funext f
  unfold wB
  split_ifs with h
  · rw [EventSetting.Bfld, if_pos ⟨hV, hY f h⟩, smul_smul, mul_inv_cancel₀ (s_pos S).ne', one_smul]
    exact (hc.2.2.1 _ (S.event V hV f (hY f h)).1).2.1
  · rfl

/-- **The derivatives of `H_{m+1}` at `B(V)`**, as averages of functions of `g(V)Q`. -/
theorem itD_energy_S (hA : CondLaw.PartA N ε K) (hC : CondLaw.PartC N ε K) (hN : N ≠ 0) (hc : LogRadius N c₁)
    (S : EventSetting F m hm1 c₁ χ₀ D) (Y : Link (Torus (F.side (m + 1))) → Prop)
    (hY : ∀ f, Y f → LinkOfCubeT S.o S.RY f) {V : F.Coarse m} (hV : V ∈ S.𝒰) (L : List (Cs (F.side (m + 1)) N))
    (hL : L ≠ []) (hL3 : L.length ≤ 3) :
    itD vC (fun B => F.energyAt (m + 1) hm1 (wB Y S.s (gaugeAct (S.g V) V) B)) L (S.Bfld V) = kapL L fun L' =>
      ∫ p, DLx (ellB Y S.s (F.βs m) (gaugeAct (S.g V) V)) vC L'
        (S.Bfld V, jmS (gaugeAct (S.g V) (Qp F m hm1 p))) ∂(F.condLaw m hm1 V) := by
  rw [itD_energy hA hN Y S.s _ L hL hL3, wB_Bfld hc S Y hY hV]
  refine congrArg (kapL L) (funext fun L' => ?_)
  have hcont : Continuous fun q : F.Coarse m =>
      DLx (ellB Y S.s (F.βs m) (gaugeAct (S.g V) V)) vC L' (S.Bfld V, jmS q) :=
    ((cInf_ellB Y S.s _ _).DLx vC L').continuous.comp (continuous_const.prodMk continuous_jmS)
  obtain ⟨C, hCb⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
  exact hC F m hm1 V (S.g V) _ hcont.measurable ⟨C, fun v => hCb v trivial⟩

/-- A polynomial in `s` with polynomial coefficients. -/
def gsum {Lf : ℕ+} {b : ℕ} (s : ℝ) (n : ℕ) (G : PowerSeries (MvPolynomial (LocalVar b Lc Lf N) ℝ)) :
    MvPolynomial (LocalVar b Lc Lf N) ℝ := ∑ k ∈ range (n + 1), s ^ k • PowerSeries.coeff k G

theorem localEval_gsum {Lf : ℕ+} {b : ℕ} (s : ℝ) (n : ℕ) (G : PowerSeries (MvPolynomial (LocalVar b Lc Lf N) ℝ))
    (A : Field (Torus Lf) (Lie N)) (B : Field (Torus Lc) (Lie N)) :
    localEval (gsum s n G) A B = ∑ k ∈ range (n + 1), s ^ k * localEval (PowerSeries.coeff k G) A B := by
  simp only [localEval, gsum, map_sum, MvPolynomial.smul_eval]

/-- **The moments against the averages of the local polynomials.** -/
theorem abs_moment_sub_le (hχ : CutoffSpec χ₀) (S : EventSetting F m hm1 c₁ χ₀ D)
    (Y : Link (Torus (F.side (m + 1))) → Prop) (V : F.Coarse m) (L : List (Cs (F.side (m + 1)) N))
    (f : MvPolynomial (LocalVar K.b (F.side (m + 1)) (F.side m) N) ℝ) {E M : ℝ} (hE : 0 ≤ E)
    (hM : ∀ q : F.Coarse m, |DLx (ellB Y S.s (F.βs m) (gaugeAct (S.g V) V)) vC L (S.Bfld V, jmS q)| ≤ M)
    (hae : ∀ᵐ p ∂(F.condLaw m hm1 V), S.chi p.1 V ≠ 0 →
      |DLx (ellB Y S.s (F.βs m) (gaugeAct (S.g V) V)) vC L (S.Bfld V, jmS (gaugeAct (S.g V) (Qp F m hm1 p))) -
        localEval f (S.Afld p.1 V) (S.Bfld V)| ≤ E)
    (hf : M2.AvgIntegrable S (localEval f) V) (h1 : M2.AvgIntegrable S (fun _ _ => (1 : ℝ)) V) :
    |∫ p, DLx (ellB Y S.s (F.βs m) (gaugeAct (S.g V) V)) vC L
        (S.Bfld V, jmS (gaugeAct (S.g V) (Qp F m hm1 p))) ∂(F.condLaw m hm1 V) - S.avg (localEval f) V| ≤
      E + M * (1 - S.avg (fun _ _ => (1 : ℝ)) V) := by
  haveI := YMFlow.Lib.Misc.isProbabilityMeasure_condLaw F m hm1 V
  have hcont : Continuous fun q : F.Coarse m =>
      DLx (ellB Y S.s (F.βs m) (gaugeAct (S.g V) V)) vC L (S.Bfld V, jmS (gaugeAct (S.g V) q)) :=
    ((cInf_ellB Y S.s _ _).DLx vC L).continuous.comp
      (continuous_const.prodMk (continuous_jmS.comp (YMFlow.Lib.Misc.continuous_gaugeAct _)))
  have hi : Integrable (fun p => DLx (ellB Y S.s (F.βs m) (gaugeAct (S.g V) V)) vC L
      (S.Bfld V, jmS (gaugeAct (S.g V) (Qp F m hm1 p)))) (F.condLaw m hm1 V) :=
    Integrable.of_bound (hcont.measurable.comp (measurable_Qp F m hm1)).aestronglyMeasurable M
      (.of_forall fun p => hM _)
  have hχi : Integrable (fun p => S.chi p.1 V) (F.condLaw m hm1 V) := by
    have := h1; simp only [M2.AvgIntegrable, smul_eq_mul, mul_one] at this; exact this
  have e1 : S.avg (fun _ _ => (1 : ℝ)) V = ∫ p, S.chi p.1 V ∂(F.condLaw m hm1 V) := by
    simp only [EventSetting.avg, smul_eq_mul, mul_one]
  have hb : Integrable (fun p => M * (1 - S.chi p.1 V)) (F.condLaw m hm1 V) :=
    ((integrable_const (1 : ℝ)).sub hχi).const_mul M
  have h2 : ∫ p, (E + M * (1 - S.chi p.1 V)) ∂(F.condLaw m hm1 V) = E + M * (1 - S.avg (fun _ _ => (1 : ℝ)) V) := by
    rw [integral_add (integrable_const _) hb, integral_const_mul,
      integral_sub (integrable_const _) hχi, e1]
    simp
  rw [EventSetting.avg, ← integral_sub hi hf, ← h2, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((integrable_const _).add hb) ?_
  filter_upwards [hae] with p hp
  have c0 : 0 ≤ S.chi p.1 V := YMFlow.Lib.OneStep.chi_nonneg S hχ _ _
  have c1 : S.chi p.1 V ≤ 1 := YMFlow.Lib.OneStep.chi_le_one S hχ _ _
  set x := DLx (ellB Y S.s (F.βs m) (gaugeAct (S.g V) V)) vC L (S.Bfld V, jmS (gaugeAct (S.g V) (Qp F m hm1 p)))
  set y := localEval f (S.Afld p.1 V) (S.Bfld V)
  have hx : |x| ≤ M := hM _
  rw [Real.norm_eq_abs, smul_eq_mul, show x - S.chi p.1 V * y = S.chi p.1 V * (x - y) + (1 - S.chi p.1 V) * x by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg c0]
    by_cases h0 : S.chi p.1 V = 0
    · rw [h0, zero_mul]; exact hE
    · exact (mul_le_mul c1 (hp h0) (abs_nonneg _) zero_le_one).trans (one_mul E).le
  · rw [abs_mul, abs_of_nonneg (by linarith), mul_comm]
    exact mul_le_mul_of_nonneg_right hx (by linarith)

end YMFlow.M2.Proofs.OnEvent
