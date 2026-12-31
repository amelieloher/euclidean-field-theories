module

public import YMFlow.M2.Proofs.FixedField.P2.ZGauge
public import YMFlow.M2.Proofs.FixedField.P2.Jac
public import YMFlow.M2.Proofs.FixedField.P2.LogCurve
public import YMFlow.M2.Proofs.FixedField.P1.TWard2
public import YMFlow.Lib.Taylor.Taylor13
public import YMFlow.Lib.SUChart.SUChart07
public import Mathlib.Analysis.InnerProductSpace.Dual
public import YMFlow.Lib.Critical.XM3
public import YMFlow.Lib.Taylor.Taylor24

/-!
# l.fixedfield (i), helper: the Ward identity of `J` on `ℤ⁴`

`Σ_e J(g,e)(∇φ)_e = (∇φ̄)_g`, `φ̄ = φ ∘ ⌊·/b⌋`, for a finitely supported coarse `φ` (`J_grad`): along the curve
`B(s) = log(e^{-sφ(x)} e^{sφ(x+e_i)})` of coarse fields, `exp B(s) = γ_s 1` with `γ_s = e^{-sφ}`, so
`U_*(exp B(s)) = γ̄_s U_*(1) = γ̄_s` (`ustarZ_gauge`, `ustarZ_one`); differentiate at `s = 0` (the chain rule
along a finite slice, `hasDerivAt_slice`).
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter

namespace YMFlow.M2.Proofs.FixedField.P2

open YMFlow YMFlow.M2 YMFlow.M2.Proofs.FixedField.P1

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-- **The chain rule along a finite slice.** -/
theorem hasDerivAt_slice {F : Field ℤ (Lie N) → ℝ} (h : SmoothSlicesAt 1 F 0) (S : Finset (Link ℤ))
    {B : ℝ → Field ℤ (Lie N)} (hS : ∀ s, ∀ e ∉ S, B s e = 0) (h0 : B 0 = 0) {B' : Field ℤ (Lie N)}
    (hD : ∀ e ∈ S, HasDerivAt (fun s => B s e) (B' e) 0) :
    HasDerivAt (fun s => F (B s)) (∑ e ∈ S, dirDeriv F 0 ![e] ![B' e]) 0 := by
  classical
  set w : ℝ → (S → Lie N) := fun s e => B s e.1
  have hBw : ∀ s, B s = extendZero S (w s) := fun s => by
    funext e
    by_cases he : e ∈ S
    · simp [extendZero, he, w]
    · simp [extendZero, he, hS s e he]
  have hw : HasDerivAt w (fun e => B' e.1) 0 := hasDerivAt_pi.2 fun e => hD e.1 e.2
  have hw0 : w 0 = 0 := by funext e; simp [w, h0]
  have hc := contDiffAt_chartF h S
  have hd : HasFDerivAt (chartF F S) (fderiv ℝ (chartF F S) 0) 0 :=
    (hc.differentiableAt (by norm_num)).hasFDerivAt
  have hcomp := hd.comp_hasDerivAt_of_eq (0 : ℝ) hw hw0.symm
  have e1 : (fun s => F (B s)) = chartF F S ∘ w := by
    funext s; simp only [Function.comp, chartF, ← hBw]
  rw [e1]
  refine hcomp.congr_deriv ?_
  have e2 : (fun e : S => B' e.1) = ∑ e : S, Pi.single e (B' e.1) := (Finset.univ_sum_single _).symm
  rw [e2, map_sum, ← Finset.sum_coe_sort S]
  refine Finset.sum_congr rfl fun e _ => ?_
  have h1 := dirDeriv_eq_chartF hc (fun _ : Fin 1 => e) ![B' e.1]
  rw [iteratedFDeriv_one_apply] at h1
  have e3 : (fun _ : Fin 1 => (e : Link ℤ)) = ![e.1] := by funext i; fin_cases i; rfl
  rw [e3] at h1
  rw [h1]
  rfl

/-- The links at which `∇φ` can be nonzero. -/
def linksG (φ : Pt ℤ →₀ Lie N) : Finset (Link ℤ) :=
  (φ.support ×ˢ (Finset.univ : Finset Dir)) ∪
    ((φ.support ×ˢ (Finset.univ : Finset Dir)).image fun e => (e.1 - unit e.2, e.2))

theorem zero_of_not_mem_linksG (φ : Pt ℤ →₀ Lie N) {e : Link ℤ} (he : e ∉ linksG φ) :
    φ e.1 = 0 ∧ φ e.tgt = 0 := by
  classical
  obtain ⟨x, i⟩ := e
  constructor
  · by_contra h
    exact he (Finset.mem_union_left _ (Finset.mem_product.2 ⟨Finsupp.mem_support_iff.2 h, Finset.mem_univ _⟩))
  · by_contra h
    refine he (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(x + unit i, i), Finset.mem_product.2
      ⟨Finsupp.mem_support_iff.2 h, Finset.mem_univ _⟩, ?_⟩))
    simp

/-- The gauge `γ_s = e^{-sφ}`. -/
def gs {R : Type} (φ : Pt R → Lie N) (s : ℝ) : Gauge R N := fun x => expSU ((-s) • φ x)

theorem gaugeAct_gs_one {R : Type} [CommRing R] (φ : Pt R → Lie N) (s : ℝ) (e : Link R) :
    gaugeAct (gs φ s) 1 e = expSU ((-s) • φ e.1) * expSU (s • φ e.tgt) := by
  simp only [gaugeAct, gs, Pi.one_apply, mul_one, YMFlow.Lib.SUChart.expSU_inv, neg_neg]

theorem gcurve_out (φ : Pt ℤ →₀ Lie N) (s : ℝ) {e : Link ℤ} (he : e ∉ linksG φ) : gcurve (⇑φ) s e = 0 := by
  obtain ⟨h1, h2⟩ := zero_of_not_mem_linksG φ he
  simp only [gcurve, h1, h2, smul_zero, YMFlow.Lib.SUChart.expSU_zero', mul_one,
    YMFlow.Lib.SUChart.logSU_one]

theorem gcurve_zero {R : Type} [CommRing R] (φ : Pt R → Lie N) : gcurve φ 0 = 0 := by
  funext e
  simp only [gcurve, neg_zero, zero_smul, YMFlow.Lib.SUChart.expSU_zero', mul_one,
    YMFlow.Lib.SUChart.logSU_one, Pi.zero_apply]

/-- A bound for the values of a finitely supported field. -/
theorem norm_le_supp (φ : Pt ℤ →₀ Lie N) (x : Pt ℤ) : ‖φ x‖ ≤ ∑ y ∈ φ.support, ‖φ y‖ := by
  classical
  by_cases hx : x ∈ φ.support
  · exact Finset.single_le_sum (f := fun y => ‖φ y‖) (fun _ _ => norm_nonneg _) hx
  · rw [Finsupp.notMem_support_iff.1 hx, norm_zero]
    exact Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem absSU_gs_le (hN : 0 < N) (φ : Pt ℤ →₀ Lie N) (s : ℝ) (x : Pt ℤ) :
    absSU (gs (⇑φ) s x) ≤ |s| * ∑ y ∈ φ.support, ‖φ y‖ := by
  refine (YMFlow.Lib.SUChart.absSU_expSU_le hN _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_neg]
  exact mul_le_mul_of_nonneg_left (norm_le_supp φ x) (abs_nonneg _)

theorem absSU_pair_le (hN : 0 < N) (φ : Pt ℤ →₀ Lie N) (s : ℝ) (e : Link ℤ) :
    absSU (expSU ((-s) • φ e.1) * expSU (s • φ e.tgt)) ≤ |s| * (2 * ∑ y ∈ φ.support, ‖φ y‖) := by
  have h1 := YMFlow.Lib.Resolvent.absSU_mul hN (expSU ((-s) • φ e.1)) (expSU (s • φ e.tgt))
  have h2 := absSU_gs_le hN φ s e.1
  have h3 : absSU (expSU (s • φ e.tgt)) ≤ |s| * ∑ y ∈ φ.support, ‖φ y‖ := by
    refine (YMFlow.Lib.SUChart.absSU_expSU_le hN _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_le_supp φ _) (abs_nonneg _)
  simp only [gs] at h2
  linarith

theorem eventually_abs_mul_le {m : ℝ} (hm : 0 < m) (C : ℝ) : ∀ᶠ s : ℝ in 𝓝 0, |s| * C ≤ m := by
  have hct : Continuous fun s : ℝ => |s| * C := continuous_abs.mul continuous_const
  exact (hct.tendsto 0).eventually (ge_mem_nhds (by simpa using hm))

/-- **`Σ_e J(g,e)(∇φ)_e = (∇φ̄)_g`**, `φ̄ = φ ∘ ⌊·/b⌋`. -/
theorem J_grad (hN : 0 < N) {K : Construction N ε} {W0 : LocalAction N c Cj} {r r' : ℝ}
    (hB : CritField.Body K W0 r r') (hIII : CriticalField.PartIII K W0 r r') (hr : 0 < r)
    (hr8 : 8 * r ≤ K.δ₀) (hr' : 0 < r') {Ustar : Field ℤ (SU N) → Field ℤ (SU N)}
    {Cst Lst : Field ℤ (SU N) → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ}
    (hfam : IsCritFamZ K W0 r r' Ustar Cst Lst) (X : Lie N) (hX : ‖X‖ = 1)
    (hsm : ∀ g α, SmoothSlicesAt 1 (Lib.Taylor.Gα Ustar g α) 0) (φ : Pt ℤ →₀ Lie N) (g : Link ℤ) :
    ∑ e ∈ linksG φ, Jm Ustar g e (grad (⇑φ) e) = grad (fun x => φ (cellZ K.b x)) g := by
  obtain ⟨η, hη, hexp⟩ := YMFlow.Lib.Taylor.expSU_logSU_of_absSU (N := N) hN
  set M := ∑ y ∈ φ.support, ‖φ y‖ with hMdef
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => norm_nonneg _
  set m := min η (min r' (r / 4))
  have hm : 0 < m := lt_min hη (lt_min hr' (by linarith))
  have hU1 := ustarZ_one hB hIII hN hr hr' hfam X hX
  have hV : ∀ f, absSU ((1 : Field ℤ (SU N)) f) ≤ r' := fun f => by
    show absSU (1 : SU N) ≤ r'
    rw [YMFlow.Lib.SUChart.absSU_one' hN]; exact hr'.le
  have key : ∀ α, ∑ e ∈ linksG φ, dirDeriv (Lib.Taylor.Gα Ustar g α) 0 ![e] ![grad (⇑φ) e] =
      inner ℝ (lieBasis N α) (grad (fun x => φ (cellZ K.b x)) g) := fun α => by
    have hL := hasDerivAt_slice (hsm g α) (linksG φ) (B := gcurve (⇑φ)) (fun s e he => gcurve_out φ s he)
      (gcurve_zero _) (B' := grad (⇑φ)) (fun e _ => hasDerivAt_gcurve _ e)
    have hR : HasDerivAt (fun s => inner ℝ (lieBasis N α) (gcurve (fun x => φ (cellZ K.b x)) s g))
        (inner ℝ (lieBasis N α) (grad (fun x => φ (cellZ K.b x)) g)) 0 :=
      (innerSL ℝ (lieBasis N α)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_gcurve _ g)
    have hev : (fun s => Lib.Taylor.Gα Ustar g α (gcurve (⇑φ) s)) =ᶠ[𝓝 0]
        fun s => inner ℝ (lieBasis N α) (gcurve (fun x => φ (cellZ K.b x)) s g) := by
      filter_upwards [eventually_abs_mul_le hm (2 * M)] with s hs
      have hs1 : |s| * M ≤ m := by
        have : |s| * M ≤ |s| * (2 * M) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        linarith
      have hmη : m ≤ η := min_le_left _ _
      have hmr' : m ≤ r' := (min_le_right _ _).trans (min_le_left _ _)
      have hmr : m ≤ r / 4 := (min_le_right _ _).trans (min_le_right _ _)
      have hE : expField (gcurve (⇑φ) s) = gaugeAct (gs (⇑φ) s) 1 := by
        funext e
        show expSU (logSU _) = _
        rw [hexp _ ((absSU_pair_le hN φ s e).trans (hs.trans hmη)), gaugeAct_gs_one]
      have hγV : ∀ f, absSU (gaugeAct (gs (⇑φ) s) 1 f) ≤ r' := fun f => by
        rw [gaugeAct_gs_one]; exact (absSU_pair_le hN φ s f).trans (hs.trans hmr')
      have hγ : ∀ x, absSU (gs (⇑φ) s x) ≤ r / 4 := fun x => (absSU_gs_le hN φ s x).trans (hs1.trans hmr)
      have hU := ustarZ_gauge hB hN hr hr8 hfam hV (gs (⇑φ) s) hγV hγ
      unfold Lib.Taylor.Gα
      rw [YMFlow.Lib.Critical.coarseChart_one]
      simp only
      rw [hE, hU, hU1, show gbarZ K.b (gs (⇑φ) s) = gs (fun x => φ (cellZ K.b x)) s from rfl,
        gaugeAct_gs_one]
      rfl
    exact hL.unique (hR.congr_of_eventuallyEq hev)
  refine InnerProductSpace.ext_inner_left_basis (lieBasis N).toBasis fun α => ?_
  rw [OrthonormalBasis.coe_toBasis, inner_sum, ← key α]
  exact Finset.sum_congr rfl fun e _ => inner_Jm (hsm g) e _ α

end YMFlow.M2.Proofs.FixedField.P2
