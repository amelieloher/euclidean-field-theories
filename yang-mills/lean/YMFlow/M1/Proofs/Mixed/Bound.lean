module

public import YMFlow.M1.Proofs.Mixed.Chain
import YMFlow.Lib.Misc.Misc04
import YMFlow.Lib.Misc.Misc19
import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.Lib.SUChart.SUChart03
import YMFlow.Lib.SUChart.SUChart06
import YMFlow.Lib.SUChart.SUChart07
import YMFlow.Lib.Taylor.Taylor02

@[expose] public section

open scoped Matrix.Norms.Frobenius

namespace YMFlow.M1.Mixed

variable {N : ℕ} {R : Type} [CommRing R] [DecidableEq R]

/-- The extension by zero from the links of `X'` to the links of `X`, as a linear map. -/
noncomputable def extL (N : ℕ) (X' X : Finset (Link R)) : (X' → Lie N) →L[ℝ] (X → Lie N) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a e => extendZero X' a e.1
      map_add' := fun a b => by
        funext e
        by_cases h : (e : Link R) ∈ X' <;> simp [extendZero, h]
      map_smul' := fun r a => by
        funext e
        by_cases h : (e : Link R) ∈ X' <;> simp [extendZero, h] }

omit [CommRing R] in
theorem extL_apply (X' X : Finset (Link R)) (a : X' → Lie N) (e : X) :
    extL N X' X a e = extendZero X' a e.1 := rfl

omit [CommRing R] in
theorem norm_extL_apply_le (X' X : Finset (Link R)) (a : X' → Lie N) (e : X) :
    ‖extL N X' X a e‖ ≤ ‖a‖ := by
  rw [extL_apply]
  by_cases h : (e : Link R) ∈ X'
  · simp only [extendZero, h, dif_pos]
    exact norm_le_pi_norm a _
  · simp [extendZero, h]

omit [CommRing R] in
theorem extL_apply_eq_zero {X' X : Finset (Link R)} (a : X' → Lie N) {e : X}
    (h : (e : Link R) ∉ X') : extL N X' X a e = 0 := by
  simp [extL_apply, extendZero, h]

omit [CommRing R] in
/-- The `i`-th derivative of the chart composed with the extension is bounded by `M`. -/
theorem norm_iteratedFDeriv_chart_ext_le {X X' : Finset (Link R)} {j : ℕ}
    (G : Field R (SU N) → ℝ) (U : Field R (SU N)) (es : Fin j → Link R)
    (hX' : ∀ e : Link R, e ∈ X' → e ∈ Set.range es)
    (hCk : ContDiffAt ℝ (j : WithTop ℕ∞) (chart G X U) 0) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ i : ℕ, 1 ≤ i → i ≤ j → ∀ At : Fin i → X → Lie N, (∀ l e, ‖At l e‖ ≤ 1) →
      (∀ l (e : X), (e : Link R) ∉ Set.range es → At l e = 0) →
        |derivX G X U i At| ≤ M)
    {i : ℕ} (hi1 : 1 ≤ i) (hij : i ≤ j) :
    ‖iteratedFDeriv ℝ i (fun a : X' → Lie N => chart G X U (extL N X' X a)) 0‖ ≤ M := by
  rw [show (fun a : X' → Lie N => chart G X U (extL N X' X a)) =
    chart G X U ∘ extL N X' X from rfl]
  have hcd : ContDiffAt ℝ (j : ℕ) (chart G X U) (extL N X' X 0) := by
    rw [map_zero]; exact hCk
  rw [Lib.Taylor.iteratedFDeriv_comp_clm_at (extL N X' X) hcd hij]
  refine Lib.Misc.norm_multilinear_le_of_unit _ hM0 fun m hm => ?_
  have := hM i hi1 hij (fun l => extL N X' X (m l)) (fun l e =>
      (norm_extL_apply_le X' X (m l) e).trans (hm l)) (fun l e he =>
      extL_apply_eq_zero _ (fun h => he (hX' _ h)))
  simpa [derivX, map_zero] using this

theorem eventually_absSU_Psu_lt {c₁ : ℝ} (hc : absSU (1 : SU N) < c₁) {k : ℕ} (Y : Fin k → Lie N) :
    ∀ᶠ s in nhds (0 : Fin k → ℝ), absSU (Lib.SUChart.Psu Y s) < c₁ := by
  have hcont : Continuous fun s : Fin k → ℝ => Lib.Misc.absMat (Lib.SUChart.PM Y s) :=
    Lib.Misc.continuous_absMat.comp
      ((Lib.SUChart.contDiff_PM (n := 0)).continuous.comp (continuous_const.prodMk continuous_id))
  have h0 : Lib.Misc.absMat (Lib.SUChart.PM Y 0) < c₁ := by
    rw [Lib.SUChart.PM_zero]
    have : absSU (1 : SU N) = Lib.Misc.absMat (1 : Lib.SUChart.Mat N) := Lib.Misc.absSU_eq 1
    rw [← this]; exact hc
  filter_upwards [hcont.continuousAt.eventually_lt continuousAt_const h0] with s hs
  rwa [absSU_Psu]

/-- The components of `Φ(s)` at the links of `X'`. -/
noncomputable def Psi' {j : ℕ} (X' : Finset (Link R)) (As : Fin j → Field R (Lie N))
    (s : Fin j → ℝ) : X' → Lie N :=
  fun e => _root_.YMFlow.Mixed.logProd (fun i => As i e.1) s

theorem logProd_zero_fields {k : ℕ} (Y : Fin k → Lie N) (s : Fin k → ℝ) (h : ∀ i, Y i = 0) :
    _root_.YMFlow.Mixed.logProd Y s = 0 := by
  rw [logProd_eq, Psu_zero_fields Y s h, Lib.SUChart.logSU_one]

omit [CommRing R] in
/-- Near `s = 0`, `G(exp(s_jA_j)⋯exp(s_1A_1)U) = chart G X U (Φ(s))`. -/
theorem eventually_eq_chart {X X' : Finset (Link R)} {j : ℕ} {c₁ : ℝ}
    (hc : absSU (1 : SU N) < c₁) (hexp : ∀ V : SU N, absSU V < c₁ → expSU (logSU V) = V)
    (G : Field R (SU N) → ℝ) (hdep : DependsOn G (X : Set (Link R)))
    (es : Fin j → Link R) (As : Fin j → Field R (Lie N)) (hAs : ∀ i, IsUnitFieldAt (es i) (As i))
    (U : Field R (SU N)) (hX' : ∀ e ∈ X, e ∉ X' → e ∉ Set.range es) :
    ∀ᶠ s in nhds (0 : Fin j → ℝ),
      G (expSeq As s U) = chart G X U (extL N X' X (Psi' X' As s)) := by
  have hev : ∀ e : Link R, ∀ᶠ s in nhds (0 : Fin j → ℝ), absSU (Lib.SUChart.Psu (fun i => As i e) s) < c₁ :=
    fun e => eventually_absSU_Psu_lt hc _
  have hall : ∀ᶠ s in nhds (0 : Fin j → ℝ), ∀ e : X, absSU (Lib.SUChart.Psu (fun i => As i e.1) s) < c₁ :=
    Filter.eventually_all.2 fun e => hev e.1
  filter_upwards [hall] with s hs
  apply hdep
  intro e he
  have he' : e ∈ X := he
  rw [Lib.SUChart.expSeq_apply]
  show _ = (expMul (extendZero X (extL N X' X (Psi' X' As s))) U) e
  simp only [expMul]
  congr 1
  have hext : extendZero X (extL N X' X (Psi' X' As s)) e =
      _root_.YMFlow.Mixed.logProd (fun i => As i e) s := by
    simp only [extendZero, dif_pos he', extL_apply]
    by_cases h' : e ∈ X'
    · simp only [h', dif_pos, Psi']
    · have h0 : ∀ i, As i e = 0 := fun i =>
        (hAs i).1 e (fun h => hX' e he' h' ⟨i, h.symm⟩)
      simp only [h', dif_neg, not_false_eq_true]
      exact (logProd_zero_fields _ _ h0).symm
  rw [hext, logProd_eq, hexp _ (hs ⟨e, he'⟩)]

omit [CommRing R] in
theorem unit_norm_le {j : ℕ} {es : Fin j → Link R} {As : Fin j → Field R (Lie N)}
    (hAs : ∀ i, IsUnitFieldAt (es i) (As i)) (i : Fin j) (e : Link R) : ‖As i e‖ ≤ 1 := by
  by_cases h : e = es i
  · rw [h]; exact (hAs i).2
  · rw [(hAs i).1 e h, norm_zero]; exact zero_le_one

omit [CommRing R] in
/-- The bound of the first claim, with the constant `j! D^j`, `D = max C₀ 1`. -/
theorem bound_aux {j : ℕ} (hj : 1 ≤ j) {C₀ : ℝ} (hlp : _root_.YMFlow.Mixed.LogProd N j C₀)
    {c₁ : ℝ} (hc : absSU (1 : SU N) < c₁)
    (hexp : ∀ V : SU N, absSU V < c₁ → expSU (logSU V) = V)
    (X : Finset (Link R)) (G : Field R (SU N) → ℝ) (hdep : DependsOn G (X : Set (Link R)))
    (hCk : IsCk (j : WithTop ℕ∞) G X) (es : Fin j → Link R) (As : Fin j → Field R (Lie N))
    (hAs : ∀ i, IsUnitFieldAt (es i) (As i)) (U : Field R (SU N)) (M : ℝ)
    (hM : ∀ i : ℕ, 1 ≤ i → i ≤ j → ∀ At : Fin i → X → Lie N, (∀ l e, ‖At l e‖ ≤ 1) →
      (∀ l (e : X), (e : Link R) ∉ Set.range es → At l e = 0) → |derivX G X U i At| ≤ M) :
    |mixedDeriv G As U| ≤ ((j.factorial : ℝ) * (max C₀ 1) ^ j) * M := by
  classical
  set X' : Finset (Link R) := X.filter (fun e => e ∈ Set.range es) with hX'def
  have hX'1 : ∀ e : Link R, e ∈ X' → e ∈ Set.range es := fun e h => (Finset.mem_filter.1 h).2
  have hX'2 : ∀ e ∈ X, e ∉ X' → e ∉ Set.range es := fun e he h h' =>
    h (Finset.mem_filter.2 ⟨he, h'⟩)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans
    (hM 1 le_rfl hj (fun _ _ => 0) (by simp) (by simp))
  set D : ℝ := max C₀ 1 with hD
  have hD1 : 1 ≤ D := le_max_right _ _
  set g' : (X' → Lie N) → ℝ := fun a => chart G X U (extL N X' X a) with hg'
  set g₀ : (X' → Lie N) → ℝ := fun a => g' a - g' 0 with hg₀
  set Ψ : (Fin j → ℝ) → (X' → Lie N) := Psi' X' As with hΨdef
  have hcd : ContDiffAt ℝ (j : ℕ) (chart G X U) (extL N X' X 0) := by
    rw [map_zero]; exact hCk U
  have hg'cd : ContDiffAt ℝ (j : ℕ) g' 0 := hcd.comp 0 (extL N X' X).contDiff.contDiffAt
  have hg₀cd : ContDiffAt ℝ (j : ℕ) g₀ 0 := hg'cd.sub contDiffAt_const
  have hlpe : ∀ e : X', ContDiffAt ℝ (j : ℕ) (fun s => Ψ s e) 0 := fun e =>
    ((hlp j hj le_rfl (fun i => As i e.1) (fun i => unit_norm_le hAs i e.1)).1).of_le
      (by exact_mod_cast le_top)
  have hΨcd : ContDiffAt ℝ (j : ℕ) Ψ 0 := contDiffAt_pi.2 hlpe
  have hΨ0 : Ψ 0 = 0 := by
    funext e; exact logProd_zero _
  have hD1' : ∀ i : ℕ, 1 ≤ i → i ≤ j → ‖iteratedFDeriv ℝ i Ψ 0‖ ≤ D ^ i := by
    intro i hi1 hij
    have hDi : D ≤ D ^ i := by simpa using pow_le_pow_right₀ hD1 hi1
    refine Lib.Taylor.norm_iteratedFDeriv_pi_le_Mixed (n := (j : WithTop ℕ∞)) (by exact_mod_cast hij) hlpe
      (by positivity) fun e => ?_
    exact ((hlp j hj le_rfl (fun i => As i e.1) (fun i => unit_norm_le hAs i e.1)).2.2 i hij).trans
      ((le_max_left _ _).trans hDi)
  have hC : ∀ i, i ≤ j → ‖iteratedFDeriv ℝ i g₀ (Ψ 0)‖ ≤ M := by
    intro i hij
    rw [hΨ0]
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp [hg₀, hM0]
    · have e1 : iteratedFDeriv ℝ i g₀ 0 = iteratedFDeriv ℝ i g' 0 := by
        have := Lib.Taylor.iteratedFDeriv_add_const_at (f := g') (x := 0) hi.ne' (hg'cd.of_le (by exact_mod_cast hij))
          (-g' 0)
        simpa [hg₀, sub_eq_add_neg] using this
      rw [e1]
      exact norm_iteratedFDeriv_chart_ext_le G U es hX'1 (hCk U) hM0 hM hi hij
  have hg₀cd' : ContDiffAt ℝ (j : ℕ) g₀ (Ψ 0) := by rw [hΨ0]; exact hg₀cd
  have hfaa := Lib.Taylor.norm_iteratedFDeriv_comp_le_at_Mixed hg₀cd' hΨcd (C := M) (D := D) hC hD1'
  have hev := eventually_eq_chart hc hexp G hdep es As hAs U hX'2
  have hev2 : (fun s => G (expSeq As s U)) =ᶠ[nhds (0 : Fin j → ℝ)]
      (fun s => (g₀ ∘ Ψ) s + g' 0) := by
    filter_upwards [hev] with s hs
    rw [hs]
    simp [hg₀, hΨdef, hg']
  have e2 : iteratedFDeriv ℝ j (fun s => G (expSeq As s U)) 0 = iteratedFDeriv ℝ j (g₀ ∘ Ψ) 0 := by
    rw [(hev2.iteratedFDeriv ℝ j).eq_of_nhds]
    exact Lib.Taylor.iteratedFDeriv_add_const_at (f := g₀ ∘ Ψ) (x := 0) (by omega) (hg₀cd'.comp 0 hΨcd) _
  have e3 : mixedDeriv G As U =
      iteratedFDeriv ℝ j (fun s => G (expSeq As s U)) 0 (fun i => Pi.single i 1) := rfl
  rw [e3, e2]
  have hp : ∏ i : Fin j, ‖(Pi.single i (1 : ℝ) : Fin j → ℝ)‖ ≤ 1 :=
    Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun i _ => by
      refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => ?_
      by_cases h : k = i <;> simp [h])
  calc |iteratedFDeriv ℝ j (g₀ ∘ Ψ) 0 (fun i => Pi.single i 1)|
      = ‖iteratedFDeriv ℝ j (g₀ ∘ Ψ) 0 (fun i => Pi.single i 1)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖iteratedFDeriv ℝ j (g₀ ∘ Ψ) 0‖ * ∏ i : Fin j, ‖(Pi.single i (1 : ℝ) : Fin j → ℝ)‖ :=
        ContinuousMultilinearMap.le_opNorm _ _
    _ ≤ ‖iteratedFDeriv ℝ j (g₀ ∘ Ψ) 0‖ * 1 :=
        mul_le_mul_of_nonneg_left hp (norm_nonneg _)
    _ ≤ (j.factorial : ℝ) * M * D ^ j := by rw [mul_one]; exact hfaa
    _ = ((j.factorial : ℝ) * D ^ j) * M := by ring

/-- The linear map `s ↦ Σ_i s_i A_i` restricted to the links of `X`. -/
noncomputable def linL (X : Finset (Link R)) {j : ℕ} (As : Fin j → Field R (Lie N)) :
    (Fin j → ℝ) →L[ℝ] (X → Lie N) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun s e => ∑ i, s i • As i e.1
      map_add' := fun a b => by
        funext e; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r a => by
        funext e; simp [Finset.smul_sum, smul_smul] }

omit [CommRing R] [DecidableEq R] in
theorem linL_apply (X : Finset (Link R)) {j : ℕ} (As : Fin j → Field R (Lie N))
    (s : Fin j → ℝ) (e : X) : linL X As s e = ∑ i, s i • As i e.1 := rfl

omit [CommRing R] in
theorem distinct_aux {j : ℕ}
    (X : Finset (Link R)) (G : Field R (SU N) → ℝ) (hdep : DependsOn G (X : Set (Link R)))
    (hCk : IsCk (j : WithTop ℕ∞) G X) (es : Fin j → Link R) (As : Fin j → Field R (Lie N))
    (hAs : ∀ i, IsUnitFieldAt (es i) (As i)) (hinj : Function.Injective es)
    (U : Field R (SU N)) :
    mixedDeriv G As U = derivX G X U j fun i (e : X) => As i e := by
  have hF : (fun s : Fin j → ℝ => G (expSeq As s U)) = chart G X U ∘ linL X As := by
    funext s
    apply hdep
    intro e he
    have he' : e ∈ X := he
    rw [Lib.SUChart.expSeq_apply]
    show _ = (expMul (extendZero X (linL X As s)) U) e
    simp only [expMul, extendZero, dif_pos he']
    congr 1
    rw [linL_apply]
    by_cases h : ∃ i0, es i0 = e
    · obtain ⟨i0, rfl⟩ := h
      have h0 : ∀ i, i ≠ i0 → As i (es i0) = 0 := fun i hi =>
        (hAs i).1 _ (fun h => hi (hinj h).symm)
      rw [Psu_single (fun i => As i (es i0)) s i0 h0, Finset.sum_eq_single i0]
      · intro i _ hi; simp [h0 i hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    · push Not at h
      have h0 : ∀ i, As i e = 0 := fun i => (hAs i).1 e (fun h' => h i h'.symm)
      rw [Psu_zero_fields _ _ h0]
      simp [h0, Lib.SUChart.expSU_zero']
  have hcd : ContDiffAt ℝ (j : ℕ) (chart G X U) (linL X As 0) := by
    rw [map_zero]; exact hCk U
  show iteratedFDeriv ℝ j (fun s : Fin j → ℝ => G (expSeq As s U)) 0 (fun i => Pi.single i 1) = _
  rw [hF, Lib.Taylor.iteratedFDeriv_comp_clm_at (linL X As) hcd le_rfl]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero, derivX]
  congr 1
  funext i e
  rw [linL_apply]
  simp [Pi.single_apply]

end YMFlow.M1.Mixed
