module

public import YMFlow.M2.Proofs.FieldDensity.Terms
public import YMFlow.M2.Statements.OneLoop
import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Misc.Misc12
import YMFlow.Lib.SUChart.SUChart03
import YMFlow.Lib.SUChart.SUChart04
import YMFlow.Lib.SUChart.SUChart06
import YMFlow.Lib.SUChart.SUChart07
import YMFlow.Lib.Taylor.Taylor01
import YMFlow.Lib.Taylor.Taylor18

/-!
# Gauge invariance kills `𝔣_2(∇φ, A)` (x.fielddensity, part G, helper)

Let `T = supp ∇φ ∪ supp A` and `G = chart F T 1`, `G(b) = F(exp(b on T))`. With a basis of `su(N)`, `G` is a
finite slice of `A ↦ F(exp A)` composed with a linear map, so it is `C^j` at `0` for every `j`, and
`𝔣_l(e)(X) = D^lG(0)[X_i at e_i]` when every `e_i ∈ T`. So `DG(0) = 0` (from `𝔣_1 = 0`) and
`𝔣_2(∇φ, A) = D²G(0)[∇φ, A]` (multilinearity). The gauge transform of `exp(τA)` by `exp(sφ)` is
`exp(Ψ(τ, s) on T)` with `Ψ_y(τ, s) = log(exp(sφ(y)) exp(τA_y) exp(sφ(y + e))⁻¹)`; the invariance gives
`G(Ψ(τ, s)) = F(exp(τA))` near `0`, and differentiating in `τ` and `s` (`second_identity`, copied from M2
`Orbit/Calc`) gives `D²G(0)[∂_τΨ, ∂_sΨ] + DG(0)[∂_τ∂_sΨ] = 0` with `∂_τΨ(0) = A`, `∂_sΨ(0) = -∇φ`.
-/

public section

open Filter Topology
open scoped Matrix.Norms.Frobenius

namespace YMFlow.M2.Proofs.FieldDensity

section Calc

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

end Calc

variable {N : ℕ}

/-! ### The chart on `T` -/

theorem rT_atLink (T : Finset (Link ℤ)) {e : Link ℤ} (h : e ∈ T) (X : Lie N) :
    Lib.Misc.rT T (atLink e X) = Pi.single ⟨e, h⟩ X := by
  funext y
  simp only [Lib.Misc.rT, atLink, Pi.single_apply, Subtype.ext_iff]

theorem sum_rT_atLink (T : Finset (Link ℤ)) (v : Link ℤ →₀ Lie N) :
    ∑ e ∈ v.support, Lib.Misc.rT T (atLink e (v e)) = Lib.Misc.rT T v := by
  classical
  funext y
  rw [Finset.sum_apply]
  simp only [Lib.Misc.rT, atLink, Pi.single_apply]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · exact (Finsupp.notMem_support_iff.1 h).symm

/-- On `T`, the slice of `F ∘ exp` along links of `T` is the chart on `T` composed with `lamS`. -/
theorem sliceFn_eq_chart (F : Field ℤ (SU N) → ℝ) (T : Finset (Link ℤ)) {k : ℕ} (es : Fin k → Link ℤ)
    (Xs : Fin k → Lie N) (h : ∀ i, es i ∈ T) :
    sliceFn F 0 es Xs = chart F T 1 ∘ lamS T es Xs := by
  funext t
  show F _ = F _
  congr 1
  funext y
  by_cases hy : y ∈ T
  · simp only [expMul, extendZero, dif_pos hy, expField, lamS, ContinuousLinearMap.pi_apply,
      ellMap_apply, zero_add, Pi.one_apply, mul_one]
  · have h0 : (∑ i, t i • atLink (es i) (Xs i)) y = 0 := by
      rw [Finset.sum_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hne : y ≠ es i := fun h' => hy (h' ▸ h i)
      simp [atLink, hne]
    simp only [expMul, extendZero, dif_neg hy, expField, zero_add, Pi.one_apply, mul_one, h0]

/-- The forms are the derivatives of the chart on `T` in the directions `X_i` at `e_i ∈ T`. -/
theorem form_eq_iter (F : Field ℤ (SU N) → ℝ) (f : (l : ℕ) → Form N l) (T : Finset (Link ℤ))
    (hf : ∀ l : ℕ, 1 ≤ l → ∀ (es : Fin l → Link ℤ) (Xs : Fin l → Lie N),
      f l es Xs = dirDeriv (fun A => F (expField A)) 0 es Xs)
    (hG : ∀ j : ℕ, ContDiffAt ℝ j (chart F T 1) 0) {l : ℕ} (hl : 1 ≤ l) (es : Fin l → Link ℤ)
    (h : ∀ i, es i ∈ T) (Xs : Fin l → Lie N) :
    f l es Xs = iteratedFDeriv ℝ l (chart F T 1) 0 (fun i => Lib.Misc.rT T (atLink (es i) (Xs i))) := by
  rw [hf l hl]
  show iteratedFDeriv ℝ l (sliceFn F 0 es Xs) 0 (fun i => Pi.single i 1) = _
  have hc : ContDiffAt ℝ l (chart F T 1) (lamS T es Xs 0) := by
    rw [map_zero]
    exact hG l
  rw [sliceFn_eq_chart F T es Xs h, Lib.Taylor.iteratedFDeriv_comp_clm_right_of_contDiffAt _ hc le_rfl, map_zero]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, lamS_single]
  rfl

/-- The chart on `T` is `C^j` at `0`: a slice along a basis of `su(N)` at every link of `T`. -/
theorem chart_contDiffAt (F : Field ℤ (SU N) → ℝ) (T : Finset (Link ℤ))
    (hF : ∀ j : ℕ, SmoothSlicesAt j (fun A => F (expField A)) 0) (j : ℕ) :
    ContDiffAt ℝ j (chart F T 1) 0 := by
  classical
  let B := Module.finBasis ℝ (Lie N)
  let ι := Fin (Module.finrank ℝ (Lie N))
  let eqv := Fintype.equivFin (T × ι)
  let k := Fintype.card (T × ι)
  let es : Fin k → Link ℤ := fun i => ((eqv.symm i).1 : Link ℤ)
  let Xs : Fin k → Lie N := fun i => B (eqv.symm i).2
  let Ml : (T → Lie N) →ₗ[ℝ] (Fin k → ℝ) :=
    LinearMap.pi fun i => (B.coord (eqv.symm i).2).comp (LinearMap.proj (eqv.symm i).1)
  let M : (T → Lie N) →L[ℝ] (Fin k → ℝ) := LinearMap.toContinuousLinearMap Ml
  have hes : ∀ i, es i ∈ T := fun i => (eqv.symm i).1.2
  have hM : ∀ b, lamS T es Xs (M b) = b := by
    intro b
    funext y
    simp only [lamS, ContinuousLinearMap.pi_apply, ellMap_apply]
    rw [Finset.sum_apply]
    have hterm : ∀ i, (M b i • atLink (es i) (Xs i)) (y : Link ℤ) =
        (fun p : T × ι => B.coord p.2 (b p.1) • atLink (p.1 : Link ℤ) (B p.2) (y : Link ℤ))
          (eqv.symm i) := fun i => rfl
    simp only [hterm]
    rw [Equiv.sum_comp eqv.symm (fun p : T × ι =>
      B.coord p.2 (b p.1) • atLink (p.1 : Link ℤ) (B p.2) (y : Link ℤ)), Fintype.sum_prod_type,
      Finset.sum_eq_single y]
    · simp only [atLink, Pi.single_eq_same, Module.Basis.coord_apply]
      exact B.sum_repr (b y)
    · intro z _ hz
      have hne : (y : Link ℤ) ≠ z := fun h => hz (Subtype.ext h).symm
      simp [atLink, hne]
    · simp
  have hcomp : chart F T 1 = sliceFn F 0 es Xs ∘ M := by
    rw [sliceFn_eq_chart F T es Xs hes]
    funext b
    simp only [Function.comp_apply, hM]
  have hs : ContDiffAt ℝ j (sliceFn F 0 es Xs) (M 0) := by
    rw [map_zero]
    exact hF j k es Xs
  rw [hcomp]
  exact hs.comp 0 M.contDiff.contDiffAt

/-- `DG(0) = 0` when `𝔣_1 = 0`. -/
theorem fderiv_chart_eq_zero (F : Field ℤ (SU N) → ℝ) (f : (l : ℕ) → Form N l) (T : Finset (Link ℤ))
    (hf : ∀ l : ℕ, 1 ≤ l → ∀ (es : Fin l → Link ℤ) (Xs : Fin l → Lie N),
      f l es Xs = dirDeriv (fun A => F (expField A)) 0 es Xs)
    (hG : ∀ j : ℕ, ContDiffAt ℝ j (chart F T 1) 0) (hf1 : f 1 = 0) :
    fderiv ℝ (chart F T 1) 0 = 0 := by
  classical
  ext1 b
  rw [← Finset.univ_sum_single b, map_sum]
  refine Finset.sum_eq_zero fun y _ => ?_
  have h := form_eq_iter F f T hf hG le_rfl ![(y : Link ℤ)]
    (by intro i; fin_cases i; exact y.2) ![b y]
  have h0 : f 1 ![(y : Link ℤ)] ![b y] = 0 := by rw [hf1]; rfl
  rw [h0, iteratedFDeriv_one_apply] at h
  simp only [Matrix.cons_val_zero, rT_atLink T y.2] at h
  exact h.symm

/-! ### The gauge orbit -/

/-- `Q_y(τ, s) = exp(sφ(y)) exp(τA_y) exp(sφ(y + e))⁻¹`. -/
@[expose] noncomputable def Qg (φ : Pt ℤ → Lie N) (A : Field ℤ (Lie N)) (y : Link ℤ) (p : ℝ × ℝ) : SU N :=
  expSU (p.2 • φ y.1) * expSU (p.1 • A y) * (expSU (p.2 • φ y.tgt))⁻¹

/-- `Ψ_y = log Q_y`. -/
@[expose] noncomputable def Psg (φ : Pt ℤ → Lie N) (A : Field ℤ (Lie N)) (y : Link ℤ) (p : ℝ × ℝ) :
    Lie N :=
  logL N (Qg φ A y p : Matrix (Fin N) (Fin N) ℂ)

theorem Qg_zero (φ : Pt ℤ → Lie N) (A : Field ℤ (Lie N)) (y : Link ℤ) : Qg φ A y 0 = 1 := by
  simp [Qg, Lib.SUChart.expSU_zero']

set_option backward.isDefEq.respectTransparency false in
theorem Qg_contDiff (φ : Pt ℤ → Lie N) (A : Field ℤ (Lie N)) (y : Link ℤ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p => ((Qg φ A y p : SU N) : Matrix (Fin N) (Fin N) ℂ)) := by
  have h : ∀ Y : Lie N, ∀ g : ℝ × ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g →
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun p => ((expSU (g p • Y) : SU N) : Matrix (Fin N) (Fin N) ℂ)) :=
    fun Y g hg => Lib.SUChart.contDiff_expSU_mat (hg.smul contDiff_const)
  have h3 : (fun p : ℝ × ℝ => ((expSU (p.2 • φ y.tgt))⁻¹ : SU N)) =
      fun p => expSU (p.2 • -φ y.tgt) := by
    funext p
    rw [smul_neg, Lib.SUChart.expSU_neg]
  unfold Qg
  rw [show (fun p : ℝ × ℝ => ((expSU (p.2 • φ y.1) * expSU (p.1 • A y) *
      (expSU (p.2 • φ y.tgt))⁻¹ : SU N) : Matrix (Fin N) (Fin N) ℂ)) =
      fun p => ((expSU (p.2 • φ y.1) : SU N) : Matrix (Fin N) (Fin N) ℂ) *
        ((expSU (p.1 • A y) : SU N) : Matrix (Fin N) (Fin N) ℂ) *
        ((expSU (p.2 • -φ y.tgt) : SU N) : Matrix (Fin N) (Fin N) ℂ) by
    funext p
    rw [← congrFun h3 p]
    rfl]
  exact ((h _ _ contDiff_snd).mul (h _ _ contDiff_fst)).mul (h _ _ contDiff_snd)

theorem Psg_smooth (φ : Pt ℤ → Lie N) (A : Field ℤ (Lie N)) (y : Link ℤ) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Psg φ A y) 0 := by
  have h1 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (logL N)
      ((Qg φ A y 0 : SU N) : Matrix (Fin N) (Fin N) ℂ) := by
    rw [Qg_zero]
    exact logL_smooth
  exact h1.comp (f := fun p => ((Qg φ A y p : SU N) : Matrix (Fin N) (Fin N) ℂ)) 0
    (Qg_contDiff φ A y).contDiffAt

theorem Psg_zero (φ : Pt ℤ → Lie N) (A : Field ℤ (Lie N)) (y : Link ℤ) : Psg φ A y 0 = 0 := by
  simp only [Psg, Qg_zero]
  exact logL_one

theorem Psg_exp (φ : Pt ℤ → Lie N) (A : Field ℤ (Lie N)) (y : Link ℤ) :
    ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), expSU (Psg φ A y p) = Qg φ A y p :=
  expSU_logL (Qg_contDiff φ A y).continuous.continuousAt (Qg_zero φ A y)

theorem Psg_dtau (φ : Pt ℤ → Lie N) (A : Field ℤ (Lie N)) (y : Link ℤ) :
    HasDerivAt (fun τ : ℝ => Psg φ A y (τ, 0)) (A y) 0 := by
  have ht : Tendsto (fun τ : ℝ => τ • A y) (𝓝 0) (𝓝 0) := by
    have hc : Continuous fun τ : ℝ => τ • A y := continuous_id.smul continuous_const
    simpa using hc.tendsto 0
  have hev := ht.eventually (logL_expSU (N := N))
  have h1 : HasDerivAt (fun τ : ℝ => τ • A y) (A y) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (A y)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [hev] with τ hτ
  simp only [Psg, Qg, zero_smul, Lib.SUChart.expSU_zero', inv_one, one_mul, mul_one]
  exact hτ

set_option backward.isDefEq.respectTransparency false in
theorem Psg_ds (φ : Pt ℤ → Lie N) (A : Field ℤ (Lie N)) (y : Link ℤ) :
    HasDerivAt (fun s : ℝ => Psg φ A y (0, s)) (-grad φ y) 0 := by
  set u : Lie N := φ y.1
  set w : Lie N := -φ y.tgt
  have hP : ∀ s : ℝ, ((Qg φ A y (0, s) : SU N) : Matrix (Fin N) (Fin N) ℂ) =
      ((expSU (s • u) : SU N) : Matrix (Fin N) (Fin N) ℂ) *
        ((expSU (s • w) : SU N) : Matrix (Fin N) (Fin N) ℂ) := by
    intro s
    have : Qg φ A y (0, s) = expSU (s • u) * expSU (s • w) := by
      show expSU (s • u) * expSU ((0 : ℝ) • A y) * (expSU (s • φ y.tgt))⁻¹ = _
      rw [zero_smul, Lib.SUChart.expSU_zero', mul_one, ← Lib.SUChart.expSU_neg, ← smul_neg]
    rw [this]
    rfl
  have e1 : ∀ Y : Lie N, ((expSU ((0 : ℝ) • Y) : SU N) : Matrix (Fin N) (Fin N) ℂ) = 1 := by
    intro Y
    rw [zero_smul, Lib.SUChart.expSU_zero']
    rfl
  have hd : HasDerivAt (fun s : ℝ => ((expSU (s • u) : SU N) : Matrix (Fin N) (Fin N) ℂ) *
      ((expSU (s • w) : SU N) : Matrix (Fin N) (Fin N) ℂ)) (u + w).mat 0 := by
    have h := (Lib.SUChart.hasDerivAt_expSU_smul u).mul (Lib.SUChart.hasDerivAt_expSU_smul w)
    rw [e1, e1, mul_one, one_mul] at h
    exact h
  have hL : HasFDerivAt (logL N) (fderiv ℝ (logL N) 1)
      (((expSU ((0 : ℝ) • u) : SU N) : Matrix (Fin N) (Fin N) ℂ) *
        ((expSU ((0 : ℝ) • w) : SU N) : Matrix (Fin N) (Fin N) ℂ)) := by
    rw [e1, e1, mul_one]
    exact (logL_smooth.differentiableAt (by simp)).hasFDerivAt
  have h := hL.comp_hasDerivAt (0 : ℝ) hd
  rw [fderiv_logL_one] at h
  have hg : u + w = -grad φ y := by
    simp only [u, w, grad]
    abel
  rw [hg] at h
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  show logL N _ = logL N _
  rw [hP s]

/-- Off the supports, `Q_y = 1`. -/
theorem Qg_off (φ : Pt ℤ → Lie N) (A : Field ℤ (Lie N)) {y : Link ℤ} (hA : A y = 0)
    (hφ : grad φ y = 0) (p : ℝ × ℝ) : Qg φ A y p = 1 := by
  have h : φ y.tgt = φ y.1 := sub_eq_zero.1 hφ
  simp only [Qg, hA, smul_zero, Lib.SUChart.expSU_zero', mul_one, h, mul_inv_cancel]

/-! ### Part G -/

theorem partG : _root_.YMFlow.M2.FieldDensity.PartG N := by
  intro F f hF hf hinv hf1 φ A
  classical
  set T : Finset (Link ℤ) := (gradFin φ).support ∪ A.support with hTdef
  set G := chart F T 1 with hGdef
  have hG : ∀ j : ℕ, ContDiffAt ℝ j G 0 := chart_contDiffAt F T hF
  have hD1 : fderiv ℝ G 0 = 0 := fderiv_chart_eq_zero F f T hf hG hf1
  set Ψ : ℝ × ℝ → (T → Lie N) := fun p y => Psg (⇑φ) (⇑A) y p with hΨdef
  have hΨ : ContDiffAt ℝ 2 Ψ 0 :=
    contDiffAt_pi.2 fun y => (Psg_smooth _ _ _).of_le (WithTop.coe_le_coe.2 le_top)
  have hΨ0 : Ψ 0 = 0 := funext fun y => Psg_zero _ _ _
  -- the invariance, with the field parameter first
  have hsw : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ),
      F (gaugeAct (fun x => expSU (p.2 • φ x)) (expField (p.1 • ⇑A))) = F (expField (p.1 • ⇑A)) := by
    have ht : Tendsto Prod.swap (𝓝 (0 : ℝ × ℝ)) (𝓝 (0 : ℝ × ℝ)) := by
      simpa using (continuous_swap.tendsto (0 : ℝ × ℝ))
    exact ht.eventually (hinv φ A)
  have hK : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), G (Ψ p) = (fun τ : ℝ => F (expField (τ • ⇑A))) p.1 := by
    have hall : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), ∀ y : T, expSU (Psg (⇑φ) (⇑A) y p) = Qg (⇑φ) (⇑A) y p :=
      Filter.eventually_all.2 fun y => Psg_exp _ _ _
    filter_upwards [hall, hsw] with p hp hq
    rw [← hq]
    show F _ = F _
    congr 1
    funext y
    by_cases hy : y ∈ T
    · simp only [expMul, extendZero, dif_pos hy, Pi.one_apply, mul_one, hΨdef]
      rw [hp ⟨y, hy⟩]
      rfl
    · simp only [expMul, extendZero, dif_neg hy, Pi.one_apply, mul_one, Lib.SUChart.expSU_zero']
      have hA : A y = 0 := by
        by_contra h
        exact hy (Finset.mem_union_right _ (Finsupp.mem_support_iff.2 h))
      have hφ : grad (⇑φ) y = 0 := by
        by_contra h
        exact hy (Finset.mem_union_left _ (Finsupp.mem_support_iff.2 (by rwa [gradFin_apply])))
      exact (Qg_off (⇑φ) (⇑A) hA hφ p).symm
  have h10 : fderiv ℝ Ψ 0 (1, 0) = Lib.Misc.rT T A := by
    have h1 : HasDerivAt (fun τ : ℝ => Ψ (τ, 0)) (fderiv ℝ Ψ 0 (1, 0)) 0 :=
      (hΨ.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0
        (Lib.Taylor.hasDerivAt_line_fst 0 0) rfl
    exact h1.unique (hasDerivAt_pi.2 fun y => Psg_dtau _ _ _)
  have h01 : fderiv ℝ Ψ 0 (0, 1) = -Lib.Misc.rT T (gradFin φ) := by
    have h1 : HasDerivAt (fun s : ℝ => Ψ (0, s)) (fderiv ℝ Ψ 0 (0, 1)) 0 :=
      (hΨ.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0
        (Lib.Taylor.hasDerivAt_line_snd 0 0) rfl
    refine h1.unique (hasDerivAt_pi.2 fun y => ?_)
    have := Psg_ds (⇑φ) (⇑A) y
    simpa [Lib.Misc.rT, gradFin_apply] using this
  have hid := Lib.Taylor.second_identity (K := fun τ : ℝ => F (expField (τ • ⇑A))) (hG 2) hΨ hΨ0 hK
  rw [h10, h01, hD1, map_neg, zero_apply, add_zero, neg_eq_zero] at hid
  -- `evalFin` is the second derivative of the chart
  set D := iteratedFDeriv ℝ 2 G 0 with hDdef
  let v : Fin 2 → (Link ℤ →₀ Lie N) := ![gradFin φ, A]
  have hv : ∀ i, (v i).support ⊆ T := by
    intro i
    fin_cases i
    · exact Finset.subset_union_left
    · exact Finset.subset_union_right
  have heval : (f 2).evalFin v = D (fun i => Lib.Misc.rT T (v i)) := by
    unfold Form.evalFin
    have hterm : ∀ es ∈ Fintype.piFinset (fun i => (v i).support),
        f 2 es (fun i => v i (es i)) = D (fun i => Lib.Misc.rT T (atLink (es i) (v i (es i)))) := by
      intro es hes
      have hmem : ∀ i, es i ∈ T := fun i => hv i (Fintype.mem_piFinset.1 hes i)
      exact form_eq_iter F f T hf hG (by norm_num) es hmem _
    rw [Finset.sum_congr rfl hterm]
    have hms := D.map_sum_finset (fun i e => Lib.Misc.rT T (atLink e (v i e))) (fun i => (v i).support)
    refine hms.symm.trans ?_
    congr 1
    funext i
    exact sum_rT_atLink T (v i)
  have hswap : D (fun i => Lib.Misc.rT T (v i)) = D ![Lib.Misc.rT T A, Lib.Misc.rT T (gradFin φ)] := by
    rw [← Lib.LatticeSym.iteratedFDeriv_comp_perm 2 G 0 (hG 2) (Equiv.swap 0 1) ![Lib.Misc.rT T A, Lib.Misc.rT T (gradFin φ)]]
    congr 1
    funext i
    fin_cases i <;> rfl
  rw [heval, hswap, hDdef, iteratedFDeriv_two_apply]
  exact hid

end YMFlow.M2.Proofs.FieldDensity
