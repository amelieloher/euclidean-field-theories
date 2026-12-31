module

public import YMFlow.Lib.Taylor.Taylor30

/-!
# l.fixedfield, helper: the mixed second derivatives `Φ_Ba`, `Φ_BB` of the coarse terms

`Φ_Ba(f,u;e,Y)(U,V) = ∂_s∂_τ ρ(e^{su}V_f Q_f(exp(τ(Y at e))U)⁻¹)` and `Φ_BB(f,u,u')(U,V) = ∂_s∂_{s'} ρ(e^{su+s'u'}V_f Q_f(U)⁻¹)`
(nested derivatives at `0`). They read `U` on the box of `f` and `V` at `f` (`ΦBa_local`, `ΦBB_local`); in the logarithmic
coordinates of `U` and `V` they are `C^∞` near the flat field (`contDiffAt_ΦBa`, `contDiffAt_ΦBB`): near `0` the function is
`rhoM(e^{su}e^{w}, chartSU q (μ_L(τβ, a)))`, a `C^∞` function, and nested derivatives of `C^∞` functions are `C^∞` in the
parameters (`nest2`).
-/

@[expose] public section

noncomputable section

open scoped Topology Matrix.Norms.Frobenius
open Filter Set

open YMFlow.Lib.SUChart (Mat contDiff_exp_mat iota lg mat_zero)
open YMFlow.Lib.Taylor (Gq XB contDiffAt_qchart contDiff_muL contDiff_rhoM dep_q gc_eq_near muL muL_zero q_translate
  rB rhoM rho_eq_rhoF)

namespace YMFlow.M2.Proofs.FixedField.S3

open YMFlow

variable {N : ℕ} {ε : ℝ}

/-! ## Nested derivatives -/

section Nested

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The nested second derivative `∂_s∂_τ H(s,τ,p)` at `s = τ = 0`, through `fderiv`. -/
def nest2 (H : ℝ × ℝ × E → ℝ) (p : E) : ℝ :=
  fderiv ℝ (fun x => fderiv ℝ H x ((0 : ℝ), (1 : ℝ), (0 : E))) ((0 : ℝ), (0 : ℝ), p) ((1 : ℝ), (0 : ℝ), (0 : E))

theorem nested_eq {H : ℝ × ℝ × E → ℝ} {p : E}
    (hH : ∀ᶠ x in 𝓝 ((0 : ℝ), (0 : ℝ), p), ContDiffAt ℝ 2 H x) :
    deriv (fun s => deriv (fun τ => H (s, τ, p)) 0) 0 = nest2 H p := by
  have hs : ∀ᶠ s in 𝓝 (0 : ℝ), deriv (fun τ => H (s, τ, p)) 0 = fderiv ℝ H (s, 0, p) ((0 : ℝ), (1 : ℝ), (0 : E)) := by
    have hc : Tendsto (fun s : ℝ => ((s, (0 : ℝ), p) : ℝ × ℝ × E)) (𝓝 0) (𝓝 ((0 : ℝ), (0 : ℝ), p)) := by
      have : Continuous (fun s : ℝ => ((s, (0 : ℝ), p) : ℝ × ℝ × E)) := by fun_prop
      simpa using this.tendsto 0
    filter_upwards [hc.eventually hH] with s hs
    have hd : HasFDerivAt H (fderiv ℝ H (s, 0, p)) (s, (0 : ℝ), p) :=
      (hs.differentiableAt (by norm_num)).hasFDerivAt
    have hl : HasDerivAt (fun τ : ℝ => ((s, τ, p) : ℝ × ℝ × E)) ((0 : ℝ), (1 : ℝ), (0 : E)) 0 :=
      (hasDerivAt_const _ _).prodMk ((hasDerivAt_id' 0).prodMk (hasDerivAt_const _ _))
    exact (hd.comp_hasDerivAt (0 : ℝ) hl).deriv
  rw [Filter.EventuallyEq.deriv_eq (show (fun s => deriv (fun τ => H (s, τ, p)) 0) =ᶠ[𝓝 0]
    fun s => fderiv ℝ H (s, 0, p) ((0 : ℝ), (1 : ℝ), (0 : E)) from hs)]
  have h0 := hH.self_of_nhds
  have hF : DifferentiableAt ℝ (fun x => fderiv ℝ H x ((0 : ℝ), (1 : ℝ), (0 : E))) ((0 : ℝ), (0 : ℝ), p) := by
    have := (h0.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    exact this.clm_apply (differentiableAt_const _)
  have hl : HasDerivAt (fun s : ℝ => ((s, (0 : ℝ), p) : ℝ × ℝ × E)) ((1 : ℝ), (0 : ℝ), (0 : E)) 0 :=
    (hasDerivAt_id' 0).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_const _ _))
  exact (hF.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl).deriv

theorem contDiffAt_nest2 {H : ℝ × ℝ × E → ℝ} {p₀ : E} {k : ℕ}
    (hH : ContDiffAt ℝ (k + 2) H ((0 : ℝ), (0 : ℝ), p₀)) : ContDiffAt ℝ k (nest2 H) p₀ := by
  have h1 : ContDiffAt ℝ (k + 1) (fun x => fderiv ℝ H x ((0 : ℝ), (1 : ℝ), (0 : E))) ((0 : ℝ), (0 : ℝ), p₀) :=
    (hH.fderiv_right (m := k + 1) (le_refl _)).clm_apply contDiffAt_const
  have h2 : ContDiffAt ℝ k (fderiv ℝ (fun x => fderiv ℝ H x ((0 : ℝ), (1 : ℝ), (0 : E)))) ((0 : ℝ), (0 : ℝ), p₀) :=
    h1.fderiv_right (m := k) (le_refl _)
  have h3 : ContDiffAt ℝ k (fun p : E => ((0 : ℝ), (0 : ℝ), p)) p₀ := by fun_prop
  exact (h2.comp p₀ h3).clm_apply contDiffAt_const

theorem eventually_nest {H : ℝ × ℝ × E → ℝ} {p₀ : E} (hH : ContDiffAt ℝ 2 H ((0 : ℝ), (0 : ℝ), p₀)) :
    ∀ᶠ p in 𝓝 p₀, ∀ᶠ x in 𝓝 ((0 : ℝ), (0 : ℝ), p), ContDiffAt ℝ 2 H x := by
  have h := (hH.eventually (by simp)).eventually_nhds
  have hc : Tendsto (fun p : E => ((0 : ℝ), (0 : ℝ), p)) (𝓝 p₀) (𝓝 ((0 : ℝ), (0 : ℝ), p₀)) := by
    have : Continuous (fun p : E => ((0 : ℝ), (0 : ℝ), p)) := by fun_prop
    simpa using this.tendsto p₀
  exact hc.eventually h

end Nested

/-! ## The mixed derivatives -/

/-- `ρ(e^{su} V_f Q_f(exp(τ(Y at e))U)⁻¹)`. -/
def hBa (K : Construction N ε) (f : Link ℤ) (u : Lie N) (e : Link ℤ) (Y : Lie N) (U V : Field ℤ (SU N))
    (s τ : ℝ) : ℝ :=
  rho (expSU (s • u) * V f * (K.q f.2 (translate (coarseZ K.b f.1) (expMul (τ • atLink e Y) U)))⁻¹)

/-- **`Φ_Ba`**: the mixed second derivative in the coarse coordinate `u` at `f` and the fine one `Y` at `e`. -/
def ΦBa (K : Construction N ε) (f : Link ℤ) (u : Lie N) (e : Link ℤ) (Y : Lie N) (U V : Field ℤ (SU N)) : ℝ :=
  deriv (fun s => deriv (fun τ => hBa K f u e Y U V s τ) 0) 0

/-- `ρ(e^{su+s'u'} V_f Q_f(U)⁻¹)`. -/
def hBB (K : Construction N ε) (f : Link ℤ) (u u' : Lie N) (U V : Field ℤ (SU N)) (s s' : ℝ) : ℝ :=
  rho (expSU (s • u + s' • u') * V f * (K.q f.2 (translate (coarseZ K.b f.1) U))⁻¹)

/-- **`Φ_BB`**: the second derivative in the coarse coordinates `u`, `u'` at `f`. -/
def ΦBB (K : Construction N ε) (f : Link ℤ) (u u' : Lie N) (U V : Field ℤ (SU N)) : ℝ :=
  deriv (fun s => deriv (fun s' => hBB K f u u' U V s s') 0) 0

/-- The fine links read by `Q_f`. -/
def boxF (K : Construction N ε) (f : Link ℤ) : Finset (Link ℤ) :=
  (XB K).image fun l => ((l.1 + coarseZ K.b f.1, l.2) : Link ℤ)

theorem q_box (K : Construction N ε) (f : Link ℤ) (U U' : Field ℤ (SU N)) (h : ∀ e ∈ boxF K f, U e = U' e) :
    K.q f.2 (translate (coarseZ K.b f.1) U) = K.q f.2 (translate (coarseZ K.b f.1) U') := by
  apply dep_q K f.2
  intro l hl
  have hl' : l ∈ XB K := hl
  exact h _ (Finset.mem_image.2 ⟨l, hl', rfl⟩)

theorem ΦBa_local (K : Construction N ε) (f : Link ℤ) (u : Lie N) (e : Link ℤ) (Y : Lie N)
    (U U' V V' : Field ℤ (SU N)) (hU : ∀ l ∈ boxF K f, U l = U' l) (hV : V f = V' f) :
    ΦBa K f u e Y U V = ΦBa K f u e Y U' V' := by
  have h : ∀ s τ, hBa K f u e Y U V s τ = hBa K f u e Y U' V' s τ := fun s τ => by
    unfold hBa
    rw [hV, q_box K f _ (expMul (τ • atLink e Y) U') fun l hl => by simp only [expMul, hU l hl]]
  unfold ΦBa
  simp only [h]

theorem ΦBB_local (K : Construction N ε) (f : Link ℤ) (u u' : Lie N)
    (U U' V V' : Field ℤ (SU N)) (hU : ∀ l ∈ boxF K f, U l = U' l) (hV : V f = V' f) :
    ΦBB K f u u' U V = ΦBB K f u u' U' V' := by
  have h : ∀ s s', hBB K f u u' U V s s' = hBB K f u u' U' V' s s' := fun s s' => by
    unfold hBB
    rw [hV, q_box K f U U' hU]
  unfold ΦBB
  simp only [h]

/-- `Φ_Ba` vanishes when `e` is not read by `Q_f`. -/
theorem ΦBa_eq_zero (K : Construction N ε) (f : Link ℤ) (u : Lie N) (e : Link ℤ) (Y : Lie N)
    (U V : Field ℤ (SU N)) (he : e ∉ boxF K f) : ΦBa K f u e Y U V = 0 := by
  have h : ∀ s τ, hBa K f u e Y U V s τ = hBa K f u e Y U V s 0 := fun s τ => by
    unfold hBa
    rw [q_box K f (expMul (τ • atLink e Y) U) (expMul ((0 : ℝ) • atLink e Y) U) fun l hl => by
      have hne : l ≠ e := fun h => he (h ▸ hl)
      simp only [expMul, Pi.smul_apply, atLink, Pi.single_eq_of_ne hne, smul_zero]]
  unfold ΦBa
  simp only [h, deriv_const]

/-! ## The smooth chart -/

/-- `rhoM(M, chartSU q (μ_L(b, a)))`. -/
def Hch (K : Construction N ε) (i : Dir) (L : Mat N → Lie N) (y : Mat N × ((XB K → Lie N) × (XB K → Lie N))) : ℝ :=
  rhoM y.1 (chartSU (K.q i) (XB K) 1 (muL L (XB K) y.2))

theorem contDiffAt_Hch (K : Construction N ε) (i : Dir) {L : Mat N → Lie N} {k : ℕ}
    (hL : ∀ᶠ M in 𝓝 (1 : Mat N), L M = lg N M) (hLc : ContDiff ℝ k L) (M : Mat N) :
    ContDiffAt ℝ k (Hch K i L) (M, 0) := by
  have hq : ContDiffAt ℝ k (chartSU (K.q i) (XB K) 1) (muL L (XB K) 0) := by
    rw [muL_zero hL]
    exact (contDiffAt_qchart K i).of_le (by exact_mod_cast le_top)
  have h2 : ContDiffAt ℝ k (fun y : Mat N × ((XB K → Lie N) × (XB K → Lie N)) =>
      chartSU (K.q i) (XB K) 1 (muL L (XB K) y.2)) (M, 0) :=
    ContDiffAt.comp (f := fun y : Mat N × ((XB K → Lie N) × (XB K → Lie N)) => muL L (XB K) y.2) (M, 0) hq
      ((contDiff_muL hLc (XB K)).comp contDiff_snd).contDiffAt
  have h4 : ContDiffAt ℝ k (fun y : Mat N × ((XB K → Lie N) × (XB K → Lie N)) =>
      ((y.1, chartSU (K.q i) (XB K) 1 (muL L (XB K) y.2)) : Mat N × (Fin N → Fin N → ℂ))) (M, 0) :=
    contDiffAt_fst.prodMk h2
  have h5 : ContDiffAt ℝ k (fun x : Mat N × (Fin N → Fin N → ℂ) => rhoM x.1 x.2)
      ((M, chartSU (K.q i) (XB K) 1 (muL L (XB K) 0)) : Mat N × (Fin N → Fin N → ℂ)) :=
    contDiff_rhoM.contDiffAt
  have h6 := ContDiffAt.comp (g := fun x : Mat N × (Fin N → Fin N → ℂ) => rhoM x.1 x.2)
    (f := fun y : Mat N × ((XB K → Lie N) × (XB K → Lie N)) =>
      ((y.1, chartSU (K.q i) (XB K) 1 (muL L (XB K) y.2)) : Mat N × (Fin N → Fin N → ℂ))) (M, 0) h5 h4
  exact h6

theorem rho_mul_inv_rhoM (V W : SU N) : rho (V * W⁻¹) = rhoM (V : Mat N) fun a k => (W : Mat N) a k :=
  rho_eq_rhoF V W

/-- The chart change of `Q_f` near `0`. -/
theorem q_chart (K : Construction N ε) {L : Mat N → Lie N} (hL : ∀ᶠ M in 𝓝 (1 : Mat N), L M = lg N M) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (i : Dir) (z : Pt ℤ) (b a : Field ℤ (Lie N)),
      ‖rB (XB K) z b‖ < δ → ‖rB (XB K) z a‖ < δ →
      (fun s t => ((K.q i (translate z (expMul b (expMul a 1))) : SU N) : Mat N) s t) =
        chartSU (K.q i) (XB K) 1 (muL L (XB K) (rB (XB K) z b, rB (XB K) z a)) := by
  obtain ⟨δ, hδ, hnear⟩ := gc_eq_near hL
  refine ⟨δ, hδ, fun i z b a hb ha => ?_⟩
  have hx : ‖((rB (XB K) z b, rB (XB K) z a) : (XB K → Lie N) × (XB K → Lie N))‖ < δ := by
    rw [Prod.norm_def]; exact max_lt hb ha
  rw [q_translate]
  have h1 := hnear (XB K) (K.q i) (dep_q K i) 1 _ hx
  unfold Gq
  rw [h1]
  rfl

/-- The chart of `hBa`: `x = (s, τ, w, a)` ↦ `rhoM(e^{su}e^{w}, chartSU q (μ_L(τβ, a)))`. -/
def HBa (K : Construction N ε) (i : Dir) (u : Lie N) (L : Mat N → Lie N) (β : XB K → Lie N)
    (x : ℝ × ℝ × (Lie N × (XB K → Lie N))) : ℝ :=
  Hch K i L (NormedSpace.exp (x.1 • u.mat) * NormedSpace.exp x.2.2.1.mat, (x.2.1 • β, x.2.2.2))

/-- The chart of `hBB`: `x = (s, s', w, a)` ↦ `rhoM(e^{su+s'u'}e^{w}, chartSU q (μ_L(0, a)))`. -/
def HBB (K : Construction N ε) (i : Dir) (u u' : Lie N) (L : Mat N → Lie N)
    (x : ℝ × ℝ × (Lie N × (XB K → Lie N))) : ℝ :=
  Hch K i L (NormedSpace.exp (x.1 • u.mat + x.2.1 • u'.mat) * NormedSpace.exp x.2.2.1.mat, (0, x.2.2.2))

theorem contDiffAt_HBa (K : Construction N ε) (i : Dir) (u : Lie N) {L : Mat N → Lie N} {k : ℕ}
    (hL : ∀ᶠ M in 𝓝 (1 : Mat N), L M = lg N M) (hLc : ContDiff ℝ k L) (β : XB K → Lie N) :
    ContDiffAt ℝ k (HBa K i u L β) 0 := by
  set m : ℝ × ℝ × (Lie N × (XB K → Lie N)) → Mat N × ((XB K → Lie N) × (XB K → Lie N)) := fun x =>
    (NormedSpace.exp (x.1 • u.mat) * NormedSpace.exp x.2.2.1.mat, (x.2.1 • β, x.2.2.2)) with hm
  have hm0 : m 0 = (1, 0) := by
    simp only [hm, Prod.fst_zero, Prod.snd_zero, zero_smul, NormedSpace.exp_zero, mat_zero, mul_one]
    rfl
  have hmc : ContDiff ℝ k m := by
    refine ContDiff.prodMk ?_ ?_
    · exact (contDiff_exp_mat.comp (contDiff_fst.smul contDiff_const)).mul
        (contDiff_exp_mat.comp ((iota N).contDiff.comp (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))))
    · exact (contDiff_fst.comp contDiff_snd).smul contDiff_const |>.prodMk (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
  have h1 : ContDiffAt ℝ k (Hch K i L) (m 0) := by rw [hm0]; exact contDiffAt_Hch K i hL hLc 1
  exact h1.comp 0 hmc.contDiffAt

theorem contDiffAt_HBB (K : Construction N ε) (i : Dir) (u u' : Lie N) {L : Mat N → Lie N} {k : ℕ}
    (hL : ∀ᶠ M in 𝓝 (1 : Mat N), L M = lg N M) (hLc : ContDiff ℝ k L) :
    ContDiffAt ℝ k (HBB K i u u' L) 0 := by
  set m : ℝ × ℝ × (Lie N × (XB K → Lie N)) → Mat N × ((XB K → Lie N) × (XB K → Lie N)) := fun x =>
    (NormedSpace.exp (x.1 • u.mat + x.2.1 • u'.mat) * NormedSpace.exp x.2.2.1.mat, (0, x.2.2.2)) with hm
  have hm0 : m 0 = (1, 0) := by
    simp only [hm, Prod.fst_zero, Prod.snd_zero, zero_smul, add_zero, NormedSpace.exp_zero, mat_zero, mul_one]
    rfl
  have hmc : ContDiff ℝ k m := by
    refine ContDiff.prodMk ?_ ?_
    · exact (contDiff_exp_mat.comp ((contDiff_fst.smul contDiff_const).add
        ((contDiff_fst.comp contDiff_snd).smul contDiff_const))).mul
        (contDiff_exp_mat.comp ((iota N).contDiff.comp (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))))
    · exact contDiff_const.prodMk (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
  have h1 : ContDiffAt ℝ k (Hch K i L) (m 0) := by rw [hm0]; exact contDiffAt_Hch K i hL hLc 1
  exact h1.comp 0 hmc.contDiffAt

end YMFlow.M2.Proofs.FixedField.S3
