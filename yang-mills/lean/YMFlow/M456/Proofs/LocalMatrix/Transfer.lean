module

public import YMFlow.Lib.SUChart.SUChart08
public import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.Lib.SUChart.SUChart07
public import YMFlow.Lib.Torus.Torus06
public import YMFlow.Lib.Taylor.Taylor03
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# l.localmatrix: the Hessian of a local function at `exp(A)` and at the flat field

For a function `h` of the field of `ℤ⁴` which depends on the finite set `T` of links and is smooth in the
exponential chart, and a field `V` equal to `exp(A)` on `T` with `‖A_l‖ ≤ r`:
`|D²h(V)[b,b'] - D²h(1)[b,b']| ≤ C_N ‖h‖_{C³} r` for `‖b‖, ‖b'‖ ≤ 1` (`transfer`).

The derivative of `s ↦ D²h(exp(sα)W)[b,b]` at `s = 0` is a third derivative of `(a, s) ↦ h(exp(Γ(a, sα))W)`,
`Γ(a, a') = log(e^a e^{a'})` linkwise (`Lib.SUChart.Gam`), bounded by Faà di Bruno; the mean value theorem
along `s ↦ exp(sα)` gives the bound.
-/

public section

noncomputable section

namespace YMFlow.M456.Proofs.LocalMatrix

open YMFlow Filter Topology Set

variable {N : ℕ}

/-! ## The map `(a, s) ↦ log(e^{a_l} e^{s α_l})` -/

/-- `(a, s) ↦ (a_l, s α_l)`. -/
private def pL (T : Finset (Link ℤ)) (α : T → Lie N) (l : T) : (T → Lie N) × ℝ →L[ℝ] Lie N × Lie N :=
  ((ContinuousLinearMap.proj l).comp (ContinuousLinearMap.fst ℝ (T → Lie N) ℝ)).prod
    ((ContinuousLinearMap.snd ℝ (T → Lie N) ℝ).smulRight (α l))

private theorem pL_apply (T : Finset (Link ℤ)) (α : T → Lie N) (l : T) (p : (T → Lie N) × ℝ) :
    pL T α l p = (p.1 l, p.2 • α l) := rfl

private theorem norm_pL_le (T : Finset (Link ℤ)) {α : T → Lie N} (hα : ∀ l, ‖α l‖ ≤ 1) (l : T) :
    ‖pL T α l‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => ?_
  rw [pL_apply, one_mul, Prod.norm_def, Prod.norm_def]
  refine max_le ((norm_le_pi_norm p.1 l).trans (le_max_left _ _)) ?_
  rw [norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (hα l)).trans (le_max_right _ _)

/-- `Γ_T(a, s)_l = log(e^{a_l} e^{s α_l})`. -/
def gamT (T : Finset (Link ℤ)) (α : T → Lie N) (p : (T → Lie N) × ℝ) : T → Lie N :=
  fun l => YMFlow.Lib.SUChart.Gam (pL T α l p)

theorem gamT_zero (T : Finset (Link ℤ)) (α : T → Lie N) : gamT T α 0 = 0 := by
  funext l
  simp only [gamT, map_zero]
  exact YMFlow.Lib.SUChart.Gam_zero

private theorem contDiffAt_gam_l (T : Finset (Link ℤ)) (α : T → Lie N) (l : T) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p => YMFlow.Lib.SUChart.Gam (pL T α l p)) 0 := by
  have h : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (YMFlow.Lib.SUChart.Gam (N := N)) (pL T α l 0) := by
    rw [map_zero]; exact YMFlow.Lib.SUChart.contDiffAt_Gam
  exact h.comp 0 (pL T α l).contDiff.contDiffAt

theorem contDiffAt_gamT (T : Finset (Link ℤ)) (α : T → Lie N) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (gamT T α) 0 :=
  contDiffAt_pi.2 fun l => contDiffAt_gam_l T α l

/-- The constant of the derivatives of `Γ` at `0` up to the order three. -/
def gD (N : ℕ) : ℝ :=
  max 1 (max ‖iteratedFDeriv ℝ 1 (YMFlow.Lib.SUChart.Gam (N := N)) 0‖
    (max ‖iteratedFDeriv ℝ 2 (YMFlow.Lib.SUChart.Gam (N := N)) 0‖
      ‖iteratedFDeriv ℝ 3 (YMFlow.Lib.SUChart.Gam (N := N)) 0‖))

theorem one_le_gD (N : ℕ) : 1 ≤ gD N := le_max_left _ _

private theorem norm_iter_Gam_le {i : ℕ} (h1 : 1 ≤ i) (h3 : i ≤ 3) :
    ‖iteratedFDeriv ℝ i (YMFlow.Lib.SUChart.Gam (N := N)) 0‖ ≤ gD N ^ i := by
  have hle : ‖iteratedFDeriv ℝ i (YMFlow.Lib.SUChart.Gam (N := N)) 0‖ ≤ gD N := by
    unfold gD
    interval_cases i
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    · exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  exact hle.trans (le_self_pow₀ (one_le_gD N) (by omega))

theorem norm_iter_gamT_le (T : Finset (Link ℤ)) {α : T → Lie N} (hα : ∀ l, ‖α l‖ ≤ 1) {i : ℕ}
    (h1 : 1 ≤ i) (h3 : i ≤ 3) : ‖iteratedFDeriv ℝ i (gamT T α) 0‖ ≤ gD N ^ i := by
  have hg : 0 ≤ gD N := zero_le_one.trans (one_le_gD N)
  refine ContinuousMultilinearMap.opNorm_le_bound (pow_nonneg hg _) fun m => ?_
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (pow_nonneg hg _)
    (Finset.prod_nonneg fun _ _ => norm_nonneg _))).2 fun l => ?_
  have hc : ContDiffAt ℝ i (gamT T α) 0 := (contDiffAt_gamT T α).of_le (by exact_mod_cast le_top)
  have e1 := (ContinuousLinearMap.proj (R := ℝ) (ι := T) (φ := fun _ : T => Lie N) l).iteratedFDeriv_comp_left
    hc (i := i) le_rfl
  have e2 : iteratedFDeriv ℝ i (gamT T α) 0 m l =
      iteratedFDeriv ℝ i ((ContinuousLinearMap.proj (R := ℝ) (ι := T) (φ := fun _ : T => Lie N) l) ∘ gamT T α) 0 m := by
    rw [e1]; rfl
  rw [e2]
  have e3 : ((ContinuousLinearMap.proj (R := ℝ) (ι := T) (φ := fun _ : T => Lie N) l) ∘ gamT T α) =
      YMFlow.Lib.SUChart.Gam ∘ pL T α l := rfl
  have hG : ContDiffAt ℝ i (YMFlow.Lib.SUChart.Gam (N := N)) (pL T α l 0) := by
    rw [map_zero]; exact YMFlow.Lib.SUChart.contDiffAt_Gam.of_le (by exact_mod_cast le_top)
  rw [e3, YMFlow.Lib.Taylor.iteratedFDeriv_comp_clm_at_Taylor (pL T α l) hG, map_zero,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  refine ((iteratedFDeriv ℝ i (YMFlow.Lib.SUChart.Gam (N := N)) 0).le_opNorm _).trans ?_
  refine mul_le_mul (norm_iter_Gam_le h1 h3) ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    (pow_nonneg hg _)
  refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j _ => ?_
  exact ((pL T α l).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (norm_pL_le T hα l))

/-! ## The chart at `exp(sα)W` read in the chart at `W` -/

variable {h : Field ℤ (SU N) → ℝ} {T : Finset (Link ℤ)}

/-- `exp(sα)W`, the field `W` moved by `exp(sα)` on the links of `T`. -/
def shiftF (T : Finset (Link ℤ)) (α : T → Lie N) (s : ℝ) (W : Field ℤ (SU N)) : Field ℤ (SU N) :=
  expMul (extendZero T (s • α)) W

/-- `Ψ(a, s) = h(exp(Γ_T(a, s)) W)`. -/
def psiT (h : Field ℤ (SU N) → ℝ) (T : Finset (Link ℤ)) (α : T → Lie N) (W : Field ℤ (SU N)) :
    (T → Lie N) × ℝ → ℝ :=
  fun p => chart h T W (gamT T α p)

theorem chart_shiftF (hdep : DependsOn h (T : Set (Link ℤ))) (α : T → Lie N) (W : Field ℤ (SU N)) :
    ∀ᶠ p in 𝓝 (0 : (T → Lie N) × ℝ), chart h T (shiftF T α p.2 W) p.1 = psiT h T α W p := by
  have hl : ∀ l : T, ∀ᶠ p in 𝓝 (0 : (T → Lie N) × ℝ),
      expSU (YMFlow.Lib.SUChart.Gam (pL T α l p)) = expSU (pL T α l p).1 * expSU (pL T α l p).2 := by
    intro l
    have ht : Tendsto (pL T α l) (𝓝 0) (𝓝 0) := by
      simpa using (pL T α l).continuous.tendsto 0
    exact ht.eventually YMFlow.Lib.SUChart.expSU_Gam
  filter_upwards [Filter.eventually_all.2 hl] with p hp
  unfold psiT chart shiftF
  refine hdep _ _ fun e he => ?_
  have he' : e ∈ T := he
  have h1 := hp ⟨e, he'⟩
  simp only [expMul, extendZero, he', dite_true, Pi.smul_apply, gamT, pL_apply] at h1 ⊢
  rw [h1, mul_assoc]

theorem contDiffAt_psiT (hsm : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) h T) (α : T → Lie N) (W : Field ℤ (SU N)) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (psiT h T α W) 0 := by
  have h1 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (chart h T W) (gamT T α 0) := by
    rw [gamT_zero]; exact hsm W
  exact h1.comp 0 (contDiffAt_gamT T α)

private theorem iter_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ψ : E × ℝ → ℝ} {s : ℝ}
    {n : ℕ} (hψ : ContDiffAt ℝ n ψ (0, s)) (m : Fin n → E) :
    iteratedFDeriv ℝ n (fun a => ψ (a, s)) 0 m = iteratedFDeriv ℝ n ψ (0, s) (fun i => (m i, 0)) := by
  have e0 : (ContinuousLinearMap.inl ℝ E ℝ) 0 + ((0 : E), s) = ((0 : E), s) := by simp
  have hf : ContDiffAt ℝ n (fun q => ψ (q + ((0 : E), s))) ((ContinuousLinearMap.inl ℝ E ℝ) 0) := by
    have h2 : ContDiffAt ℝ n ψ ((ContinuousLinearMap.inl ℝ E ℝ) 0 + ((0 : E), s)) := by rw [e0]; exact hψ
    exact h2.comp (f := fun q => q + ((0 : E), s)) _ (contDiffAt_id.add contDiffAt_const)
  have e1 : (fun a => ψ (a, s)) = (fun q => ψ (q + ((0 : E), s))) ∘ (ContinuousLinearMap.inl ℝ E ℝ) := by
    funext a; simp
  rw [e1, YMFlow.Lib.Taylor.iteratedFDeriv_comp_clm_at_Taylor _ hf, iteratedFDeriv_comp_add_right, e0]
  rfl

theorem phi_eventually (hdep : DependsOn h (T : Set (Link ℤ))) (hsm : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) h T)
    (α : T → Lie N) (W : Field ℤ (SU N)) (b : T → Lie N) :
    ∀ᶠ s in 𝓝 (0 : ℝ), derivX h T (shiftF T α s W) 2 ![b, b] =
      iteratedFDeriv ℝ 2 (psiT h T α W) (0, s) ![(b, 0), (b, 0)] := by
  have hS := chart_shiftF hdep α W
  have hC : ∀ᶠ p in 𝓝 (0 : (T → Lie N) × ℝ), ContDiffAt ℝ 2 (psiT h T α W) p :=
    ((contDiffAt_psiT hsm α W).of_le (YMFlow.Lib.Taylor.le_smooth 2)).eventually (by simp)
  have hSC := hS.and hC
  rw [← Prod.mk_zero_zero, nhds_prod_eq] at hSC
  obtain ⟨u1, hu1, u2, hu2, hsub⟩ := Filter.mem_prod_iff.1 hSC
  filter_upwards [hu2] with s hs
  have hev : chart h T (shiftF T α s W) =ᶠ[𝓝 0] fun a => psiT h T α W (a, s) := by
    filter_upwards [hu1] with a ha
    exact (hsub (show (a, s) ∈ u1 ×ˢ u2 from ⟨ha, hs⟩)).1
  have hCs : ContDiffAt ℝ 2 (psiT h T α W) (0, s) :=
    (hsub (show ((0 : T → Lie N), s) ∈ u1 ×ˢ u2 from ⟨mem_of_mem_nhds hu1, hs⟩)).2
  unfold derivX
  rw [(hev.iteratedFDeriv ℝ 2).eq_of_nhds, iter_slice hCs]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem hasDerivAt_phi0 (hdep : DependsOn h (T : Set (Link ℤ))) (hsm : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) h T)
    (α : T → Lie N) (W : Field ℤ (SU N)) (b : T → Lie N) :
    HasDerivAt (fun s => derivX h T (shiftF T α s W) 2 ![b, b])
      (iteratedFDeriv ℝ 3 (psiT h T α W) 0 ![((0 : T → Lie N), (1 : ℝ)), (b, 0), (b, 0)]) 0 := by
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ 2 (psiT h T α W)) ((0 : T → Lie N), (0 : ℝ)) :=
    (((contDiffAt_psiT hsm α W).of_le (YMFlow.Lib.Taylor.le_smooth 3) :
      ContDiffAt ℝ 3 (psiT h T α W) 0)).differentiableAt_iteratedFDeriv (by norm_num)
  have hi : HasDerivAt (fun s : ℝ => ((0 : T → Lie N), s)) ((0 : T → Lie N), (1 : ℝ)) 0 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
  have hg := hd.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hi
  have hap := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => (T → Lie N) × ℝ) ℝ
    ![(b, 0), (b, 0)]).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hg
  refine hap.congr_of_eventuallyEq ?_
  filter_upwards [phi_eventually hdep hsm α W b] with s hs
  rw [hs]
  rfl

theorem norm_iter3_psiT_le (hsm : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) h T) {α : T → Lie N}
    (hα : ∀ l, ‖α l‖ ≤ 1) (W : Field ℤ (SU N)) (hne : cNorm h T 3 ≠ ⊤) :
    ‖iteratedFDeriv ℝ 3 (psiT h T α W) 0‖ ≤ (Nat.factorial 3) * (cNorm h T 3).toReal * gD N ^ 3 := by
  obtain ⟨u, hu, hcu⟩ := ((hsm W).of_le (YMFlow.Lib.Taylor.le_smooth 3) :
    ContDiffAt ℝ 3 (chart h T W) 0).contDiffOn le_rfl (by simp)
  obtain ⟨v, hv, hcv⟩ := ((contDiffAt_gamT T α).of_le (YMFlow.Lib.Taylor.le_smooth 3) :
    ContDiffAt ℝ 3 (gamT T α) 0).contDiffOn le_rfl (by simp)
  have ht : IsOpen (interior u) := isOpen_interior
  have h0t : (0 : T → Lie N) ∈ interior u := mem_interior_iff_mem_nhds.2 hu
  have hs : IsOpen (interior v ∩ gamT T α ⁻¹' interior u) :=
    (hcv.continuousOn.mono interior_subset).isOpen_inter_preimage isOpen_interior ht
  have h0s : (0 : (T → Lie N) × ℝ) ∈ interior v ∩ gamT T α ⁻¹' interior u :=
    ⟨mem_interior_iff_mem_nhds.2 hv, by simp only [mem_preimage, gamT_zero]; exact h0t⟩
  have key := norm_iteratedFDerivWithin_comp_le (n := 3) (hcu.mono interior_subset)
    (hcv.mono (inter_subset_left.trans interior_subset)) le_rfl ht.uniqueDiffOn hs.uniqueDiffOn
    (fun p hp => hp.2) h0s (C := (cNorm h T 3).toReal) (D := gD N) (fun i hi => by
      rw [gamT_zero, iteratedFDerivWithin_of_isOpen i ht h0t]
      exact YMFlow.Lib.SUChart.norm_derivX_le_toReal h T W hi hne)
    (fun i h1 h3 => by
      rw [iteratedFDerivWithin_of_isOpen i hs h0s]
      exact norm_iter_gamT_le T hα h1 h3)
  rw [iteratedFDerivWithin_of_isOpen 3 hs h0s] at key
  exact key

theorem abs_deriv_phi_le (hsm : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) h T) {α : T → Lie N}
    (hα : ∀ l, ‖α l‖ ≤ 1) (W : Field ℤ (SU N)) (hne : cNorm h T 3 ≠ ⊤) (b : T → Lie N) :
    ‖iteratedFDeriv ℝ 3 (psiT h T α W) 0 ![((0 : T → Lie N), (1 : ℝ)), (b, 0), (b, 0)]‖ ≤
      6 * (cNorm h T 3).toReal * gD N ^ 3 * ‖b‖ ^ 2 := by
  refine ((iteratedFDeriv ℝ 3 (psiT h T α W) 0).le_opNorm _).trans ?_
  have hp : ∏ i, ‖(![((0 : T → Lie N), (1 : ℝ)), (b, 0), (b, 0)] : Fin 3 → (T → Lie N) × ℝ) i‖ =
      ‖b‖ ^ 2 := by
    simp [Fin.prod_univ_three, Prod.norm_def, sq]
  rw [hp]
  have h6 := norm_iter3_psiT_le hsm hα W hne
  have h6' : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [h6'] at h6
  exact mul_le_mul_of_nonneg_right h6 (by positivity)

theorem shiftF_add (α : T → Lie N) (W : Field ℤ (SU N)) (s₀ s : ℝ) :
    shiftF T α (s₀ + s) W = shiftF T α s (shiftF T α s₀ W) := by
  funext e
  unfold shiftF expMul extendZero
  split_ifs with he
  · simp only [Pi.smul_apply]
    rw [YMFlow.Lib.Torus.expSU_add_smul, mul_assoc]
  · rw [YMFlow.Lib.SUChart.expSU_zero', one_mul, one_mul]

theorem hasDerivAt_phi (hdep : DependsOn h (T : Set (Link ℤ))) (hsm : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) h T)
    (α : T → Lie N) (W : Field ℤ (SU N)) (b : T → Lie N) (s₀ : ℝ) :
    HasDerivAt (fun s => derivX h T (shiftF T α s W) 2 ![b, b])
      (iteratedFDeriv ℝ 3 (psiT h T α (shiftF T α s₀ W)) 0 ![((0 : T → Lie N), (1 : ℝ)), (b, 0), (b, 0)]) s₀ := by
  have h0 := hasDerivAt_phi0 hdep hsm α (shiftF T α s₀ W) b
  have h1 := HasDerivAt.comp_sub_const s₀ s₀ (by rw [sub_self]; exact h0)
  refine h1.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  simp only
  rw [← shiftF_add, add_sub_cancel]

/-! ## The comparison -/

theorem transfer_diag (hdep : DependsOn h (T : Set (Link ℤ))) (hsm : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) h T)
    (hne : cNorm h T 3 ≠ ⊤) {V : Field ℤ (SU N)} {A : Field ℤ (Lie N)} {r : ℝ} (hr : 0 ≤ r)
    (hV : ∀ l ∈ T, V l = expSU (A l)) (hA : ∀ l ∈ T, ‖A l‖ ≤ r) (b : T → Lie N) :
    |derivX h T V 2 ![b, b] - derivX h T 1 2 ![b, b]| ≤
      6 * (cNorm h T 3).toReal * gD N ^ 3 * ‖b‖ ^ 2 * r := by
  have chart_congr : ∀ {U U' : Field ℤ (SU N)}, (∀ l ∈ T, U l = U' l) → chart h T U = chart h T U' :=
    fun hU => funext fun a => hdep _ _ fun e he => by simp only [expMul, hU e he]
  rcases hr.eq_or_lt with h0 | hpos
  · subst h0
    have hV1 : ∀ l ∈ T, V l = (1 : Field ℤ (SU N)) l := fun l hl => by
      rw [hV l hl, norm_le_zero_iff.1 (hA l hl), YMFlow.Lib.SUChart.expSU_zero']; rfl
    rw [derivX, derivX, chart_congr hV1, sub_self, abs_zero, mul_zero]
  set α : T → Lie N := fun l => r⁻¹ • A l
  have hα : ∀ l, ‖α l‖ ≤ 1 := fun l => by
    simp only [α, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hpos]
    rw [inv_mul_le_iff₀ hpos, mul_one]; exact hA l l.2
  have hr1 : ∀ l ∈ T, shiftF T α r 1 l = V l := fun l hl => by
    simp only [shiftF, expMul, extendZero, hl, dite_true, Pi.smul_apply, α, smul_smul,
      mul_inv_cancel₀ hpos.ne', one_smul, Pi.one_apply, mul_one, hV l hl]
  have hr0 : ∀ l ∈ T, shiftF T α 0 1 l = (1 : Field ℤ (SU N)) l := fun l hl => by
    simp only [shiftF, expMul, extendZero, hl, dite_true, zero_smul, Pi.zero_apply,
      YMFlow.Lib.SUChart.expSU_zero', one_mul]
  have key := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun s => derivX h T (shiftF T α s 1) 2 ![b, b])
    (fun s _ => (hasDerivAt_phi hdep hsm α 1 b s).hasDerivWithinAt)
    (fun s _ => abs_deriv_phi_le hsm hα (shiftF T α s 1) hne b) r (right_mem_Icc.2 hpos.le)
  simp only [sub_zero] at key
  rw [derivX, derivX, chart_congr hr1, chart_congr hr0] at key
  exact key

/-- `|D²h(V)[b,b'] - D²h(1)[b,b']| ≤ 12 gD³ ‖h‖_{C³} r` for `‖b‖, ‖b'‖ ≤ 1`, `V = exp(A)` on `T`,
`‖A_l‖ ≤ r`. -/
theorem transfer (hdep : DependsOn h (T : Set (Link ℤ))) (hsm : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) h T)
    (hne : cNorm h T 3 ≠ ⊤) {V : Field ℤ (SU N)} {A : Field ℤ (Lie N)} {r : ℝ} (hr : 0 ≤ r)
    (hV : ∀ l ∈ T, V l = expSU (A l)) (hA : ∀ l ∈ T, ‖A l‖ ≤ r) (b b' : T → Lie N) (hb : ‖b‖ ≤ 1)
    (hb' : ‖b'‖ ≤ 1) :
    |fderiv ℝ (fderiv ℝ (chart h T V)) 0 b b' - fderiv ℝ (fderiv ℝ (chart h T 1)) 0 b b'| ≤
      12 * (cNorm h T 3).toReal * gD N ^ 3 * r := by
  set K := 6 * (cNorm h T 3).toReal * gD N ^ 3
  have hK : 0 ≤ K := by
    have := zero_le_one.trans (one_le_gD N)
    positivity
  have hd : ∀ c : T → Lie N, |fderiv ℝ (fderiv ℝ (chart h T V)) 0 c c -
      fderiv ℝ (fderiv ℝ (chart h T 1)) 0 c c| ≤ K * ‖c‖ ^ 2 * r := fun c => by
    have := transfer_diag hdep hsm hne hr hV hA c
    simp only [derivX, iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at this
    exact this
  have hpol : ∀ U : Field ℤ (SU N), 4 * fderiv ℝ (fderiv ℝ (chart h T U)) 0 b b' =
      fderiv ℝ (fderiv ℝ (chart h T U)) 0 (b + b') (b + b') -
        fderiv ℝ (fderiv ℝ (chart h T U)) 0 (b - b') (b - b') := fun U => by
    have hs : IsSymmSndFDerivAt ℝ (chart h T U) 0 :=
      (hsm U).isSymmSndFDerivAt (by simpa using YMFlow.Lib.Taylor.le_smooth 2)
    have h2 := hs b' b
    simp only [map_add, map_sub, _root_.add_apply, _root_.sub_apply]
    rw [h2]; ring
  have e4 : 4 * (fderiv ℝ (fderiv ℝ (chart h T V)) 0 b b' - fderiv ℝ (fderiv ℝ (chart h T 1)) 0 b b') =
      (fderiv ℝ (fderiv ℝ (chart h T V)) 0 (b + b') (b + b') -
        fderiv ℝ (fderiv ℝ (chart h T 1)) 0 (b + b') (b + b')) -
      (fderiv ℝ (fderiv ℝ (chart h T V)) 0 (b - b') (b - b') -
        fderiv ℝ (fderiv ℝ (chart h T 1)) 0 (b - b') (b - b')) := by
    rw [mul_sub, hpol, hpol]; ring
  have n1 : ‖b + b'‖ ^ 2 ≤ 4 := by
    have := norm_add_le b b'
    nlinarith [norm_nonneg (b + b')]
  have n2 : ‖b - b'‖ ^ 2 ≤ 4 := by
    have := norm_sub_le b b'
    nlinarith [norm_nonneg (b - b')]
  have h4 : |4 * (fderiv ℝ (fderiv ℝ (chart h T V)) 0 b b' - fderiv ℝ (fderiv ℝ (chart h T 1)) 0 b b')| ≤
      8 * K * r := by
    rw [e4]
    refine (abs_sub _ _).trans ?_
    have a1 := hd (b + b')
    have a2 := hd (b - b')
    have m1 : K * ‖b + b'‖ ^ 2 * r ≤ K * 4 * r := by gcongr
    have m2 : K * ‖b - b'‖ ^ 2 * r ≤ K * 4 * r := by gcongr
    linarith
  have : 12 * (cNorm h T 3).toReal * gD N ^ 3 * r = 2 * K * r := by simp only [K]; ring
  rw [this]
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h4
  linarith

end YMFlow.M456.Proofs.LocalMatrix
