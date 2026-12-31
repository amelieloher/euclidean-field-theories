module

public import YMFlow.M2.Proofs.FieldDensity.Psi
public import YMFlow.M1.Defs.Derivs
import YMFlow.Lib.Taylor.Taylor01

/-!
# Slices of one term near the flat field (x.fielddensity, helper)

For `f` a function of the links of `Y`, the slice `t ↦ f(exp(A + Σ_i t_i (X_i at e_i)))` is near `0` the
composite `chart f Y (exp A) ∘ h` with `h t = (ψ(A_y, (Σ_i t_i X_i at e_i)_y))_{y ∈ Y}` (`slice_eq`), for `A`
small on `Y`. With the bounds of `ψ` (`Psi.lean`) Faà di Bruno gives the smoothness of the slice and the bound
`‖D^m slice(0)‖ ≤ m! Σ_{1 ≤ i ≤ m} ‖D^i f(exp A)‖ (C ρ)^m` (`slice_bound`). Adapted from M1 `Data/Core.lean` and
`Data/Slice.lean` (`hmap`, `core`, `ellMap`, `slice_dep`), with `ψ` in place of M1's `logExp`.
-/

public section

open Filter Topology

namespace YMFlow.M2.Proofs.FieldDensity

variable {N : ℕ}

/-- The slice `t ↦ f(exp(A + Σ_i t_i (X_i at e_i)))`. -/
@[expose] noncomputable def sliceFn (f : Field ℤ (SU N) → ℝ) (A : Field ℤ (Lie N)) {k : ℕ}
    (es : Fin k → Link ℤ) (Xs : Fin k → Lie N) (t : Fin k → ℝ) : ℝ :=
  f (expField (A + ∑ i, t i • atLink (es i) (Xs i)))

theorem sliceFn_shift (f : Field ℤ (SU N) → ℝ) (A : Field ℤ (Lie N)) {k : ℕ} (es : Fin k → Link ℤ)
    (Xs : Fin k → Lie N) (t0 t : Fin k → ℝ) :
    sliceFn f A es Xs (t0 + t) = sliceFn f (A + ∑ i, t0 i • atLink (es i) (Xs i)) es Xs t := by
  have h : A + ∑ i, (t0 + t) i • atLink (es i) (Xs i) =
      (A + ∑ i, t0 i • atLink (es i) (Xs i)) + ∑ i, t i • atLink (es i) (Xs i) := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    abel
  unfold sliceFn
  rw [h]

/-- The linear map `t ↦ (Σ_i t_i X_i at e_i)_y`. -/
@[expose] noncomputable def ellMap {k : ℕ} (es : Fin k → Link ℤ) (Xs : Fin k → Lie N) (y : Link ℤ) :
    (Fin k → ℝ) →L[ℝ] Lie N :=
  ∑ i, if es i = y then (ContinuousLinearMap.proj i : (Fin k → ℝ) →L[ℝ] ℝ).smulRight (Xs i) else 0

theorem ellMap_apply {k : ℕ} (es : Fin k → Link ℤ) (Xs : Fin k → Lie N) (y : Link ℤ) (t : Fin k → ℝ) :
    ellMap es Xs y t = (∑ i, t i • atLink (es i) (Xs i)) y := by
  simp only [ellMap, sum_apply, Finset.sum_apply, Pi.smul_apply, atLink,
    Pi.single_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : es i = y
  · simp [h]
  · simp [h, Ne.symm h]

theorem norm_ellMap_le {k : ℕ} (es : Fin k → Link ℤ) (Xs : Fin k → Lie N) (y : Link ℤ) :
    ‖ellMap es Xs y‖ ≤ ∑ i, ‖Xs i‖ := by
  let u : Fin k → ((Fin k → ℝ) →L[ℝ] Lie N) := fun i =>
    if es i = y then (ContinuousLinearMap.proj i : (Fin k → ℝ) →L[ℝ] ℝ).smulRight (Xs i) else 0
  have hu : ∀ i, ‖u i‖ ≤ ‖Xs i‖ := by
    intro i
    by_cases h : es i = y
    · simp only [u, if_pos h]
      rw [ContinuousLinearMap.norm_smulRight_apply]
      have h1 : ‖(ContinuousLinearMap.proj i : (Fin k → ℝ) →L[ℝ] ℝ)‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t => by
          simpa using norm_le_pi_norm t i
      calc _ ≤ 1 * ‖Xs i‖ := by gcongr
        _ = ‖Xs i‖ := one_mul _
    · have h0 : u i = 0 := by simp [u, h]
      rw [h0]
      exact ContinuousLinearMap.opNorm_zero.le.trans (norm_nonneg _)
  have e : ellMap es Xs y = ∑ i, u i := rfl
  rw [e]
  exact (norm_sum_le Finset.univ u).trans (Finset.sum_le_sum fun i _ => hu i)

/-- The coordinates `h t = (ψ(A y, ℓ_y t))_y`. -/
@[expose] noncomputable def hmap {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (A : ι → Lie N)
    (ℓ : ι → E →L[ℝ] Lie N) (t : E) : ι → Lie N := fun y => psiL N (A y, ℓ y t)

theorem hmap_zero {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (A : ι → Lie N)
    (ℓ : ι → E →L[ℝ] Lie N) : hmap A ℓ 0 = 0 := by
  funext y
  simp [hmap, psiL_zero_right]

/-- The hypothesis on `ψ` at the order `m`, for `|b| < δ`. -/
@[expose] def PsiBound (N : ℕ) (m : ℕ) (δ C : ℝ) : Prop :=
  ∀ b : Lie N, ‖b‖ < δ → ContDiffAt ℝ m (fun x => psiL N (b, x)) 0 ∧
    ∀ i ≤ m, ‖iteratedFDeriv ℝ i (fun x => psiL N (b, x)) 0‖ ≤ C

theorem PsiBound.mono {m m' : ℕ} {δ C : ℝ} (h : PsiBound N m δ C) (hm : m' ≤ m) : PsiBound N m' δ C :=
  fun b hb => ⟨(h b hb).1.of_le (by exact_mod_cast hm), fun i hi => (h b hb).2 i (hi.trans hm)⟩

/-- Faà di Bruno through `hmap` (M1 `Data/Core.core`, with the local bounds of `ψ`). -/
theorem core {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ} (hm1 : 1 ≤ m)
    {δ C : ℝ} (hC1 : 1 ≤ C) (hψ : PsiBound N m δ C) (g : (ι → Lie N) → ℝ) (hg : ContDiffAt ℝ m g 0)
    (A : ι → Lie N) (hA : ∀ y, ‖A y‖ < δ) (ℓ : ι → E →L[ℝ] Lie N) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ : ∀ y, ‖ℓ y‖ ≤ ρ) :
    ContDiffAt ℝ m (g ∘ hmap A ℓ) 0 ∧
    ‖iteratedFDeriv ℝ m (g ∘ hmap A ℓ) 0‖ ≤
      m.factorial * (∑ i ∈ Finset.Icc 1 m, ‖iteratedFDeriv ℝ i g 0‖) * (C * ρ) ^ m := by
  have hcy : ∀ y, ContDiffAt ℝ m (fun x => psiL N (A y, x)) (ℓ y 0) := by
    intro y
    rw [map_zero]
    exact (hψ (A y) (hA y)).1
  have hh : ContDiffAt ℝ m (hmap A ℓ) 0 :=
    contDiffAt_pi.2 fun y => ContDiffAt.comp (g := fun x => psiL N (A y, x)) (f := ℓ y) 0 (hcy y)
      ((ℓ y).contDiff.contDiffAt)
  have h0 : hmap A ℓ 0 = 0 := hmap_zero A ℓ
  have hg' : ContDiffAt ℝ m g (hmap A ℓ 0) := by rwa [h0]
  refine ⟨ContDiffAt.comp (g := g) (f := hmap A ℓ) 0 hg' hh, ?_⟩
  refine Lib.Taylor.norm_iteratedFDeriv_comp_le_of_contDiffAt hm1 hg' hh
    (C := ∑ i ∈ Finset.Icc 1 m, ‖iteratedFDeriv ℝ i g 0‖) (D := C * ρ) (fun i hi1 him => ?_)
    (fun i hi1 him => ?_)
  · rw [h0]
    exact Finset.single_le_sum (f := fun i => ‖iteratedFDeriv ℝ i g 0‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_Icc.mpr ⟨hi1, him⟩)
  · have key : ∀ y, ‖iteratedFDeriv ℝ i (fun t => psiL N (A y, ℓ y t)) 0‖ ≤ (C * ρ) ^ i := by
      intro y
      have c1' : ContDiffAt ℝ m (fun x => psiL N (A y, x)) (ℓ y 0) := hcy y
      have e1 : iteratedFDeriv ℝ i ((fun x => psiL N (A y, x)) ∘ ℓ y) 0 =
          (iteratedFDeriv ℝ i (fun x => psiL N (A y, x)) (ℓ y 0)).compContinuousLinearMap
            fun _ => ℓ y :=
        Lib.Taylor.iteratedFDeriv_comp_clm_right_of_contDiffAt (ℓ y) c1' him
      have e2 := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
        (iteratedFDeriv ℝ i (fun x => psiL N (A y, x)) (ℓ y 0)) fun _ => ℓ y
      show ‖iteratedFDeriv ℝ i ((fun x => psiL N (A y, x)) ∘ ℓ y) 0‖ ≤ _
      rw [e1]
      refine e2.trans ?_
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have h3 : ‖iteratedFDeriv ℝ i (fun x => psiL N (A y, x)) (ℓ y 0)‖ ≤ C := by
        rw [map_zero]
        exact (hψ (A y) (hA y)).2 i him
      have h4 : ‖ℓ y‖ ^ i ≤ ρ ^ i := pow_le_pow_left₀ (norm_nonneg (ℓ y)) (hρ y) i
      calc ‖iteratedFDeriv ℝ i (fun x => psiL N (A y, x)) (ℓ y 0)‖ * ‖ℓ y‖ ^ i ≤ C * ρ ^ i := by
            gcongr
        _ ≤ (C * ρ) ^ i := by
            have : C ≤ C ^ i := by
              calc C = C ^ 1 := (pow_one _).symm
                _ ≤ C ^ i := pow_le_pow_right₀ hC1 hi1
            rw [mul_pow]
            have h5 : 0 ≤ ρ ^ i := by positivity
            nlinarith
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun y => ?_
    have e3 := ContinuousLinearMap.iteratedFDeriv_comp_left (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : ι => Lie N) y) hh (x := 0) (i := i) (by exact_mod_cast him)
    have e4 : (iteratedFDeriv ℝ i (hmap A ℓ) 0 v) y =
        iteratedFDeriv ℝ i (fun t => psiL N (A y, ℓ y t)) 0 v := by
      exact (congrArg (fun F => F v) e3).symm
    rw [e4]
    exact (ContinuousMultilinearMap.le_opNorm _ v).trans (by gcongr; exact key y)

/-- `exp(ψ(b, x)) exp(b) = exp(b + x)` for `|b|, |x| < δ`. -/
@[expose] def PsiExp (N : ℕ) (δ : ℝ) : Prop :=
  ∀ b x : Lie N, ‖b‖ < δ → ‖x‖ < δ → expSU (psiL N (b, x)) * expSU b = expSU (b + x)

/-- The slice is near `0` the composite `chart f Y (exp A) ∘ hmap`. -/
theorem slice_eq {f : Field ℤ (SU N) → ℝ} {Y : Finset (Link ℤ)} (hY : DependsOn f (Y : Set (Link ℤ)))
    {δ : ℝ} (hδ : PsiExp N δ) {A : Field ℤ (Lie N)} (hA : ∀ y ∈ Y, ‖A y‖ < δ) {k : ℕ}
    (es : Fin k → Link ℤ) (Xs : Fin k → Lie N) :
    sliceFn f A es Xs =ᶠ[𝓝 0]
      chart f Y (expField A) ∘ hmap (fun y : Y => A y) (fun y : Y => ellMap es Xs y) := by
  classical
  have hall : ∀ᶠ t in 𝓝 (0 : Fin k → ℝ), ∀ y : Y, ‖ellMap es Xs y t‖ < δ := by
    refine Filter.eventually_all.2 fun y => ?_
    have hc : ContinuousAt (fun t => ‖ellMap es Xs y t‖) 0 :=
      continuous_norm.continuousAt.comp (ellMap es Xs y).continuous.continuousAt
    have h0 : ‖ellMap es Xs y 0‖ < δ := by
      rw [map_zero, norm_zero]
      exact (norm_nonneg _).trans_lt (hA y y.2)
    exact hc.eventually_lt continuousAt_const h0
  filter_upwards [hall] with t ht
  show f _ = f _
  apply hY
  intro y hy
  have hy' : y ∈ Y := hy
  have h1 := hδ (A y) (ellMap es Xs y t) (hA y hy') (ht ⟨y, hy'⟩)
  have h2 : ellMap es Xs y t = (∑ i, t i • atLink (es i) (Xs i)) y := ellMap_apply es Xs y t
  simp only [expMul, extendZero, dif_pos hy', hmap, expField, Pi.add_apply]
  rw [h1, h2]

/-- Smoothness and the bound of the slice at `0`, for `A` small on `Y`. -/
theorem slice_bound {f : Field ℤ (SU N) → ℝ} {Y : Finset (Link ℤ)} (hY : DependsOn f (Y : Set (Link ℤ)))
    (hf : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) f Y) {m : ℕ} (hm1 : 1 ≤ m) {δ C : ℝ} (hC1 : 1 ≤ C)
    (hψ : PsiBound N m δ C) (hδ : PsiExp N δ) {A : Field ℤ (Lie N)} (hA : ∀ y ∈ Y, ‖A y‖ < δ) {k : ℕ}
    (es : Fin k → Link ℤ) (Xs : Fin k → Lie N) :
    ContDiffAt ℝ m (sliceFn f A es Xs) 0 ∧
    ‖iteratedFDeriv ℝ m (sliceFn f A es Xs) 0‖ ≤
      m.factorial * (∑ i ∈ Finset.Icc 1 m, ‖derivX f Y (expField A) i‖) *
        (C * ∑ i, ‖Xs i‖) ^ m := by
  have hev := slice_eq hY hδ hA es Xs
  have hg : ContDiffAt ℝ m (chart f Y (expField A)) 0 :=
    (hf (expField A)).of_le (by exact_mod_cast le_top)
  obtain ⟨h1, h2⟩ := core hm1 hC1 hψ (chart f Y (expField A)) hg (fun y : Y => A y)
    (fun y => hA y y.2) (fun y : Y => ellMap es Xs y) (Finset.sum_nonneg fun i _ => norm_nonneg _)
    (fun y => norm_ellMap_le es Xs y)
  refine ⟨h1.congr_of_eventuallyEq hev, ?_⟩
  rw [(hev.iteratedFDeriv ℝ m).eq_of_nhds]
  exact h2

end YMFlow.M2.Proofs.FieldDensity
