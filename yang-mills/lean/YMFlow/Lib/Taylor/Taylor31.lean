module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.SmoothSeries
public import YMFlow.M2.Statements.OneLoop
public import YMFlow.M3.Statements.Common
public import YMFlow.Lib.Graphs.Graphs01
public import YMFlow.Lib.Graphs.Graphs03
public import YMFlow.Lib.Laplace.Laplace06
public import YMFlow.Lib.Misc.Misc04
public import YMFlow.Lib.Misc.Misc05
public import YMFlow.Lib.Misc.Misc06
public import YMFlow.Lib.Misc.Misc09
public import YMFlow.Lib.Misc.Misc14
public import YMFlow.Lib.OneStep.OneStep01
public import YMFlow.Lib.OneStep.OneStep03
public import YMFlow.Lib.SUChart.SUChart04
public import YMFlow.Lib.SUChart.SUChart05
public import YMFlow.Lib.Series.Series02
public import YMFlow.Lib.Series.Series06
public import YMFlow.Lib.Taylor.Taylor03
public import YMFlow.Lib.Taylor.Taylor07
public import YMFlow.Lib.Taylor.Taylor08
public import YMFlow.Lib.Taylor.Taylor12
public import YMFlow.Lib.Taylor.Taylor14
public import YMFlow.Lib.Taylor.Taylor17
public import YMFlow.Lib.Taylor.Taylor22
public import YMFlow.Lib.Taylor.Taylor25
public import YMFlow.Lib.Torus.Torus02
public import YMFlow.Lib.Torus.Torus06

/-!
# YMFlow.Lib.Taylor.Taylor31

Library subject `Taylor`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M3.Proofs.Spin.Cov`
- `YMFlow.M3.Proofs.Ward.Term`
- `YMFlow.M3.Proofs.Ward.Stat`
- `YMFlow.M3.Proofs.Ward.OneP`
- `YMFlow.M3.Proofs.Ward.TS1`
- `YMFlow.M3.Proofs.Ward.Pol3`
- `YMFlow.M3.Proofs.Ward.TS2`
- `YMFlow.M3.Proofs.Ward.Inv3`
- `YMFlow.M3.Proofs.Ward.TS3`
- `YMFlow.M3.Proofs.Ward.PhiT`
- `YMFlow.M3.Proofs.PolyGen.Kc`
- `YMFlow.M3.Proofs.Spin.Local`
- `YMFlow.M3.Proofs.Spin.Hess`
- `YMFlow.M3.Proofs.Spin.KD`
- `YMFlow.M3.Proofs.Spin.Inv`
- `YMFlow.M3.Proofs.Spin.Bnd`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Taylor

open Filter Topology
open YMFlow YMFlow.LocalTerms
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- **Translation covariance of the terms.** -/
theorem Hp_shift (W : LocalTerms N c Cj) (X : Lie N) (e e' : Link ℤ) (p : Pt ℤ × Finset (Link ℤ))
    (t : ℝ) (u : Pt ℤ) :
    Hp W X (YMFlow.Lib.Misc.tl u e) (YMFlow.Lib.Misc.tl u e') (p.1 + u, p.2) t =
      (YMFlow.Lib.SUChart.Ex X (t * (u 0 : ℝ) * (e.1 1 : ℝ))).transpose * Hp W X e e' p t *
        YMFlow.Lib.SUChart.Ex X (t * (u 0 : ℝ) * (e'.1 1 : ℝ)) := by
  ext γ δ
  simp only [Hp_eq_hmat, hmat]
  rw [hT_shift, hess2_translate, translate_magField, hess2_gauge (hT_gauge W p), adSU_atLink,
    adSU_atLink, gmag_inv, gmag_inv, YMFlow.Lib.SUChart.adSU_expSU_eq, YMFlow.Lib.SUChart.adSU_expSU_eq,
    hess2_mat (hT_dep W p) (hT_smooth W p)]

theorem Hp_const (W : LocalTerms N c Cj) (X : Lie N) (e e' : Link ℤ) (p : Pt ℤ × Finset (Link ℤ))
    (t r : ℝ) : Hp W X e e' p t = (YMFlow.Lib.SUChart.Ex X (-r)).transpose * Hp W X e e' p t * YMFlow.Lib.SUChart.Ex X (-r) := by
  ext γ δ
  simp only [Hp_eq_hmat]
  conv_lhs => rw [hmat, ← gauge_const_magField X t r, hess2_gauge (hT_gauge W p), adSU_atLink_const,
    adSU_atLink_const, YMFlow.Lib.SUChart.expSU_inv, YMFlow.Lib.SUChart.adSU_expSU_eq, YMFlow.Lib.SUChart.adSU_expSU_eq,
    hess2_mat (hT_dep W p) (hT_smooth W p)]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Topology
open Filter
open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- The set of fields at which the chart of the term is smooth: a slice neighbourhood of `0`. -/
theorem term_smooth_nhd (W : LocalTerms N c Cj) (X : Lie N) (t : ℝ) (p : Pt ℤ × Finset (Link ℤ)) :
    SliceNhd {A : Field ℤ (Lie N) | ContDiffAt ℝ 1
      (chart (fun V => W.a p.2 (translate p.1 V)) (shiftLinks p.1 p.2) (magField X t))
      (restr X t (shiftLinks p.1 p.2) A)} 0 := by
  intro k F
  have h0 := YMFlow.Lib.Torus.isCk_shift (W.smooth p.2) p.1 (magField X t)
  have h1 : ContDiffAt ℝ 1 (chart (fun V => W.a p.2 (translate p.1 V)) (shiftLinks p.1 p.2) (magField X t)) 0 :=
    h0.of_le (by exact_mod_cast le_top)
  have hev := h1.eventually (by simp)
  have hc : Continuous fun y : Fin k → ℝ => restr X t (shiftLinks p.1 p.2) (0 + ∑ i, y i • F i) := by
    have : (fun y : Fin k → ℝ => restr X t (shiftLinks p.1 p.2) (0 + ∑ i, y i • F i)) =
        fun y => ∑ i, y i • restr X t (shiftLinks p.1 p.2) (F i) := by
      funext y; rw [zero_add, restr_sum]
    rw [this]
    fun_prop
  have hz : restr X t (shiftLinks p.1 p.2) (0 + ∑ i, (0 : Fin k → ℝ) i • F i) = 0 := by
    simp [restr_zero]
  exact hc.continuousAt.preimage_mem_nhds (by rw [hz]; exact hev)

theorem term_SmL (W : LocalTerms N c Cj) (X : Lie N) (t : ℝ) (p : Pt ℤ × Finset (Link ℤ)) (n : ℕ)
    (l : List (Link ℤ × Lie N)) : SmL n (tTerm W X t p) 0 l := by
  unfold SmL
  have h0 := YMFlow.Lib.Torus.isCk_shift (W.smooth p.2) p.1 (magField X t)
  have : sliceX (tTerm W X t p) 0 (fieldsL l) =
      chart (fun V => W.a p.2 (translate p.1 V)) (shiftLinks p.1 p.2) (magField X t) ∘
        fun y => ∑ i, y i • restr X t (shiftLinks p.1 p.2) (fieldsL l i) := by
    funext y
    simp only [sliceX, Function.comp_apply, tTerm_eq_chart, zero_add, restr_sum]
  rw [this]
  have hl : ContDiff ℝ n (fun y : Fin l.length → ℝ => ∑ i, y i • restr X t (shiftLinks p.1 p.2) (fieldsL l i)) := by
    fun_prop
  refine ContDiffAt.comp (0 : Fin l.length → ℝ) ?_ hl.contDiffAt
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero]
  exact h0.of_le (by exact_mod_cast le_top)

/-- **The gauge identity of one term**: for every list `l`, the sum over the links `k` at `y`, the colours `γ` and
the splittings `(p,q)` of `l` of `∂_{p,(k,γ)}T(0) ∂_q⟨u_γ,(𝒟(·)φ)_k⟩(0)` vanishes, provided the derivatives of `𝒟(·)φ`
exist (`hG`). -/
theorem term_split_sum (W : LocalTerms N c Cj) (X : Lie N) (t : ℝ) (p : Pt ℤ × Finset (Link ℤ)) (y : Pt ℤ)
    (Z : Lie N) (l : List (Link ℤ × Lie N))
    (hG : ∀ k ∈ YMFlow.Lib.Misc.sL y, ∀ γ, SmL l.length (fun A => inner ℝ (lieBasis N γ) (transDA X t A (Pi.single y Z) k)) 0 l) :
    ∑ k ∈ YMFlow.Lib.Misc.sL y, ∑ γ : LieIdx N, ((YMFlow.Lib.Graphs.split l).map fun pq =>
      dD (tTerm W X t p) 0 (pq.1 ++ [(k, lieBasis N γ)]) *
        dD (fun A => inner ℝ (lieBasis N γ) (transDA X t A (Pi.single y Z) k)) 0 pq.2).sum = 0 := by
  obtain ⟨S, hS, hcurve⟩ := curve_exists X t y Z
  refine orbit_dD_eq_zero (tTerm W X t p) 0 (YMFlow.Lib.Misc.sL y)
    (fun k γ A => inner ℝ (lieBasis N γ) (transDA X t A (Pi.single y Z) k)) (hS.inter (term_smooth_nhd W X t p))
    ?_ l (fun _ _ _ => term_SmL W X t p _ _) hG
  rintro A ⟨hA, hAs⟩
  obtain ⟨cv, hc0, hcd, hinv⟩ := hcurve A hA
  refine orbit_sum_eq_zero (tTerm W X t p) A (YMFlow.Lib.Misc.sL y) ?_ cv (transDA X t A (Pi.single y Z)) hc0 hcd ?_
  · have : (fun b : YMFlow.Lib.Misc.sL y → Lie N => tTerm W X t p (A + extK (YMFlow.Lib.Misc.sL y) b)) =
        fun b => chart (fun V => W.a p.2 (translate p.1 V)) (shiftLinks p.1 p.2) (magField X t)
          (restr X t (shiftLinks p.1 p.2) A + restrExtL X t (shiftLinks p.1 p.2) (YMFlow.Lib.Misc.sL y) b) := by
      funext b
      rw [tTerm_eq_chart, restr_add]
      rfl
    rw [this]
    have hA' : ContDiffAt ℝ 1 (chart (fun V => W.a p.2 (translate p.1 V)) (shiftLinks p.1 p.2) (magField X t))
        (restr X t (shiftLinks p.1 p.2) A + restrExtL X t (shiftLinks p.1 p.2) (YMFlow.Lib.Misc.sL y) 0) := by
      rw [map_zero, add_zero]
      exact hAs
    have hf : ContDiffAt ℝ 1 (fun b : YMFlow.Lib.Misc.sL y → Lie N => restr X t (shiftLinks p.1 p.2) A +
        restrExtL X t (shiftLinks p.1 p.2) (YMFlow.Lib.Misc.sL y) b) 0 :=
      (contDiff_const.add (restrExtL X t _ _).contDiff).contDiffAt
    exact ContDiffAt.comp (g := chart (fun V => W.a p.2 (translate p.1 V)) (shiftLinks p.1 p.2) (magField X t))
      (0 : YMFlow.Lib.Misc.sL y → Lie N) hA' hf
  · filter_upwards [hinv] with s hs
    exact tTerm_gauge W X t p _ hs

theorem contDiffAt_chartT (W : LocalTerms N c Cj) (X : Lie N) (t : ℝ) (p : Pt ℤ × Finset (Link ℤ)) (n : ℕ) :
    ContDiffAt ℝ n (chartT W X t p) 0 :=
  (YMFlow.Lib.Torus.isCk_shift (W.smooth p.2) p.1 (magField X t)).of_le (by exact_mod_cast le_top)

/-- **The derivatives of one term at `0`.** -/
theorem dD_tTerm (W : LocalTerms N c Cj) (X : Lie N) (t : ℝ) (p : Pt ℤ × Finset (Link ℤ))
    (l : List (Link ℤ × Lie N)) :
    dD (tTerm W X t p) 0 l = iteratedFDeriv ℝ l.length (chartT W X t p) 0
      (fun i => restr X t (shiftLinks p.1 p.2) (fieldsL l i)) := by
  set r := fun i => restr X t (shiftLinks p.1 p.2) (fieldsL l i)
  have hs : sliceX (tTerm W X t p) 0 (fieldsL l) = fun y => chartT W X t p (0 + YMFlow.Lib.Misc.sliceL r y) := by
    funext y
    simp only [sliceX, tTerm_eq_chart, zero_add, restr_sum, YMFlow.Lib.Misc.sliceL_apply, r]
  rw [dD_eq, hs]
  have h := contDiffAt_chartT W X t p l.length
  rw [show (0 : shiftLinks p.1 p.2 → Lie N) = 0 + YMFlow.Lib.Misc.sliceL r 0 by simp] at h
  rw [iteratedFDeriv_comp_affine (YMFlow.Lib.Misc.sliceL r) h]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, YMFlow.Lib.Misc.sliceL_single, map_zero, add_zero]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem contDiffAt_chart_fT (W : LocalTerms N c Cj) (p : Pt ℤ × Finset (Link ℤ)) (V : Field ℤ (SU N)) {n : ℕ∞} :
    ContDiffAt ℝ n (chart (YMFlow.Lib.Series.fT W p) (shiftLinks p.1 p.2) V) 0 :=
  ((YMFlow.Lib.Torus.isCk_shift (W.smooth p.2) p.1) V).of_le (by exact_mod_cast le_top)

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Matrix.Norms.Frobenius Topology
open Filter
open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem contDiffAt_HT (W : LocalTerms N c Cj) (X : Lie N) (t : ℝ) (p : Pt ℤ × Finset (Link ℤ)) (n : ℕ) :
    ContDiffAt ℝ n (HT W X t p) 0 := by
  have hg : ContDiffAt ℝ n (chartT W X t p) (LamT X (shiftLinks p.1 p.2) 0) := by
    rw [LamT_zero]; exact contDiffAt_chartT W X t p n
  exact hg.comp (0 : ℝ × (shiftLinks p.1 p.2 → Lie N))
    ((contDiffAt_LamT X _).of_le (by exact_mod_cast le_top))

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem D3_polar (W : LocalTerms N c Cj) (X : Lie N) (t : ℝ) (p : Pt ℤ × Finset (Link ℤ))
    (a b c' : Field ℤ (Lie N)) :
    24 * D3 W X t p a b c' = D3 W X t p (a + b + c') (a + b + c') (a + b + c') -
      D3 W X t p (a + b - c') (a + b - c') (a + b - c') - D3 W X t p (a - b + c') (a - b + c') (a - b + c') +
      D3 W X t p (a - b - c') (a - b - c') (a - b - c') := by
  have hF : ContDiffAt ℝ 3 (chartT W X t p) 0 := contDiffAt_chartT W X t p 3
  refine polar3 (D3 W X t p) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ a b c'
  · intro x x' y z; simp only [D3, restr_add]; exact cml_add0 _ _ _ _ _
  · intro x y y' z; simp only [D3, restr_add]; exact cml_add1 _ _ _ _ _
  · intro x y z z'; simp only [D3, restr_add]; exact cml_add2 _ _ _ _ _
  · intro x y z; simp only [D3, restr_neg]; exact cml_neg0 _ _ _ _
  · intro x y z; simp only [D3, restr_neg]; exact cml_neg1 _ _ _ _
  · intro x y z; simp only [D3, restr_neg]; exact cml_neg2 _ _ _ _
  · intro x y z
    have := iteratedFDeriv_swap01 (k := 1) hF
      ![restr X t (shiftLinks p.1 p.2) x, restr X t (shiftLinks p.1 p.2) y, restr X t (shiftLinks p.1 p.2) z]
    have e : ![restr X t (shiftLinks p.1 p.2) y, restr X t (shiftLinks p.1 p.2) x, restr X t (shiftLinks p.1 p.2) z] =
        ![restr X t (shiftLinks p.1 p.2) x, restr X t (shiftLinks p.1 p.2) y, restr X t (shiftLinks p.1 p.2) z] ∘
          Equiv.swap 0 1 := by
      funext i; fin_cases i <;> rfl
    unfold D3; rw [e]; exact this
  · intro x y z
    have := iteratedFDeriv_swap12 hF
      ![restr X t (shiftLinks p.1 p.2) x, restr X t (shiftLinks p.1 p.2) y, restr X t (shiftLinks p.1 p.2) z]
    have e : ![restr X t (shiftLinks p.1 p.2) x, restr X t (shiftLinks p.1 p.2) z, restr X t (shiftLinks p.1 p.2) y] =
        ![restr X t (shiftLinks p.1 p.2) x, restr X t (shiftLinks p.1 p.2) y, restr X t (shiftLinks p.1 p.2) z] ∘
          Equiv.swap 1 2 := by
      funext i; fin_cases i <;> rfl
    unfold D3; rw [e]; exact this

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Topology
open Filter
open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem eventually_hT_eq (W : LocalTerms N c Cj) (X : Lie N) (t : ℝ) (p : Pt ℤ × Finset (Link ℤ)) {m : ℕ}
    (w : Fin m → (shiftLinks p.1 p.2 → Lie N)) :
    ∀ᶠ τ in 𝓝 (0 : ℝ), hT W X p w (t + τ) = PsiT W X t p w τ := by
  set Y := shiftLinks p.1 p.2
  have h1 := eventually_chartT_eq W X t p
  rw [← Prod.mk_zero_zero, nhds_prod_eq] at h1
  have h2 := h1.curry
  have hcd : ∀ᶠ τ in 𝓝 (0 : ℝ), ContDiffAt ℝ m (HT W X t p) (0 + inlT Y τ) := by
    have h := (contDiffAt_HT W X t p m).eventually (by simp)
    have hc : Continuous fun τ : ℝ => (0 : ℝ × (Y → Lie N)) + inlT Y τ :=
      continuous_const.add (inlT Y).continuous
    have := hc.tendsto 0
    simp only [map_zero, add_zero] at this
    exact this.eventually h
  filter_upwards [h2, hcd] with τ hτ hc
  unfold hT PsiT
  have hev : chartT W X (t + τ) p =ᶠ[𝓝 0] fun a => HT W X t p (τ, a) := hτ
  have e1 : iteratedFDeriv ℝ m (chartT W X (t + τ) p) 0 = iteratedFDeriv ℝ m (fun a => HT W X t p (τ, a)) 0 :=
    (hev.iteratedFDeriv ℝ m).eq_of_nhds
  have hfun : (fun a => HT W X t p (τ, a)) =
      fun a => HT W X t p ((0 + inlT Y τ) + ContinuousLinearMap.inr ℝ ℝ (Y → Lie N) a) := by
    funext a; congr 1; ext <;> simp
  have hc' : ContDiffAt ℝ m (HT W X t p) ((0 + inlT Y τ) + ContinuousLinearMap.inr ℝ ℝ (Y → Lie N) 0) := by
    simpa using hc
  rw [e1, hfun, iteratedFDeriv_comp_affine' _ hc']
  simp

theorem contDiffAt_iter_HT (W : LocalTerms N c Cj) (X : Lie N) (t : ℝ) (p : Pt ℤ × Finset (Link ℤ)) (m k : ℕ) :
    ContDiffAt ℝ k (iteratedFDeriv ℝ m (HT W X t p)) (0 + inlT (shiftLinks p.1 p.2) 0) := by
  simp only [map_zero, add_zero]
  exact (contDiffAt_HT W X t p (k + m)).iteratedFDeriv_right (by push_cast; exact le_rfl)

theorem contDiffAt_PsiT (W : LocalTerms N c Cj) (X : Lie N) (t : ℝ) (p : Pt ℤ × Finset (Link ℤ)) (m k : ℕ) :
    ContDiffAt ℝ k (fun τ => iteratedFDeriv ℝ m (HT W X t p) (0 + inlT (shiftLinks p.1 p.2) τ)) 0 :=
  (contDiffAt_iter_HT W X t p m k).comp (0 : ℝ) (contDiffAt_const.add (inlT _).contDiff.contDiffAt)

theorem norm_iteratedFDeriv_PsiT_le (W : LocalTerms N c Cj) (X : Lie N) (t : ℝ) (p : Pt ℤ × Finset (Link ℤ))
    {m : ℕ} (w : Fin m → (shiftLinks p.1 p.2 → Lie N)) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (PsiT W X t p w) 0‖ ≤ (∏ i, ‖w i‖) * ‖iteratedFDeriv ℝ (k + m) (HT W X t p) 0‖ := by
  have hLw : ‖(evalL (F := ℝ) (fun i => ((0 : ℝ), w i)))‖ ≤ ∏ i, ‖w i‖ :=
    (norm_evalL_le _).trans (Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ =>
      norm_prod_le_iff.2 ⟨by simp, le_rfl⟩)
  have hL : ‖inlT (N := N) (shiftLinks p.1 p.2)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun τ => ?_
    rw [one_mul]
    exact norm_prod_le_iff.2 ⟨by simp, by simp⟩
  rw [PsiT_eq]
  refine ((evalL (F := ℝ) (fun i => ((0 : ℝ), w i))).norm_iteratedFDeriv_comp_left (contDiffAt_PsiT W X t p m k) le_rfl).trans ?_
  have h2 := norm_iteratedFDeriv_comp_affine_le (inlT (shiftLinks p.1 p.2)) (contDiffAt_iter_HT W X t p m k)
  rw [YMFlow.Lib.Taylor.norm_iteratedFDeriv_iteratedFDeriv_Ward] at h2
  simp only [map_zero, add_zero] at h2
  have h3 : ‖iteratedFDeriv ℝ (k + m) (HT W X t p) 0‖ * ‖inlT (N := N) (shiftLinks p.1 p.2)‖ ^ k ≤
      ‖iteratedFDeriv ℝ (k + m) (HT W X t p) 0‖ :=
    mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (ContinuousLinearMap.opNorm_nonneg _) hL)
  exact mul_le_mul hLw (h2.trans h3) (norm_nonneg _) (by positivity)

theorem contDiff_hT (W : LocalTerms N c Cj) (X : Lie N) (p : Pt ℤ × Finset (Link ℤ)) {m : ℕ}
    (w : Fin m → (shiftLinks p.1 p.2 → Lie N)) (n : ℕ) : ContDiff ℝ n (hT W X p w) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  have h1 : ContDiffAt ℝ n (PsiT W X t p w) 0 := by
    rw [PsiT_eq]
    exact (ContinuousLinearMap.contDiff _).contDiffAt.comp (0 : ℝ) (contDiffAt_PsiT W X t p m n)
  have h2 : ContDiffAt ℝ n (fun τ => hT W X p w (t + τ)) 0 :=
    h1.congr_of_eventuallyEq (eventually_hT_eq W X t p w)
  have h3 : hT W X p w = (fun τ => hT W X p w (t + τ)) ∘ fun s => s - t := by
    funext s; simp
  have h4 : ContDiffAt ℝ n (fun s : ℝ => s - t) t := contDiffAt_id.sub contDiffAt_const
  have h5 : ContDiffAt ℝ n (fun τ => hT W X p w (t + τ)) ((fun s : ℝ => s - t) t) := by simpa using h2
  rw [h3]
  exact ContDiffAt.comp (f := fun s : ℝ => s - t) t h5 h4

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- `∂³W` at `U^{(t)}` in transport coordinates is the sum of the third derivatives of the terms. -/
theorem transDerivW_three (W : LocalTerms N c Cj) (X : Lie N) (t : ℝ) (es : Fin 3 → Link ℤ) (Ys : Fin 3 → Lie N) :
    transDerivW W X t es Ys =
      ∑' p, D3 W X t p (atLink (es 0) (Ys 0)) (atLink (es 1) (Ys 1)) (atLink (es 2) (Ys 2)) := by
  unfold transDerivW
  refine tsum_congr fun p => ?_
  rw [← dD_ofFn_dirDeriv (fun A => W.a p.2 (translate p.1 (transField X t A)))]
  have hl : (List.ofFn fun i => (es i, Ys i)) = [(es 0, Ys 0), (es 1, Ys 1), (es 2, Ys 2)] := by
    simp [List.ofFn_succ]
  rw [hl]
  show dD (tTerm W X t p) 0 _ = _
  rw [dD_tTerm]
  unfold D3
  congr 1
  funext i
  fin_cases i <;> rfl

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Matrix.Norms.Frobenius Topology
open Filter
open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem dD_tTerm_expand (W : LocalTerms N c Cj) (X : Lie N) (t : ℝ) (p : Pt ℤ × Finset (Link ℤ))
    (l : List (Link ℤ × Lie N)) :
    dD (tTerm W X t p) 0 l = ∑ r : Fin l.length → LieIdx N, (∏ i, YMFlow.Lib.Taylor.cfL_Ward X t l i (r i)) * hT W X p (wrL p l r) t := by
  rw [dD_tTerm]
  have h : (fun i => restr X t (shiftLinks p.1 p.2) (fieldsL l i)) =
      fun i => ∑ β, YMFlow.Lib.Taylor.cfL_Ward X t l i β • rawDir (shiftLinks p.1 p.2) (l.get i).1 (lieBasis N β) := by
    funext i
    rw [← rawDir_sum]
    simp only [YMFlow.Lib.Taylor.cfL_Ward, (lieBasis N).sum_repr', fieldsL, restr_atI]
    rfl
  rw [h, ContinuousMultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul]
  rfl

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Matrix.Norms.Frobenius
open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- The derivatives of one term at `0` in the chart. -/
theorem dirDeriv_tTerm (W : LocalTerms N c Cj) (X : Lie N) (t : ℝ) (p : Pt ℤ × Finset (Link ℤ)) {k : ℕ}
    (es : Fin k → Link ℤ) (Ys : Fin k → Lie N) :
    dirDeriv (tTerm W X t p) 0 es Ys = iteratedFDeriv ℝ k (chartT W X t p) 0
      (fun i => restr X t (shiftLinks p.1 p.2) (atLink (es i) (Ys i))) := by
  set r := fun i => restr X t (shiftLinks p.1 p.2) (atLink (es i) (Ys i))
  have hs : (fun y : Fin k → ℝ => tTerm W X t p (0 + ∑ i, y i • atLink (es i) (Ys i))) =
      fun y => chartT W X t p (0 + YMFlow.Lib.Misc.sliceL r y) := by
    funext y
    simp only [tTerm_eq_chart, zero_add, restr_sum, YMFlow.Lib.Misc.sliceL_apply, r]
  unfold dirDeriv
  rw [hs]
  have h := contDiffAt_chartT W X t p k
  rw [show (0 : shiftLinks p.1 p.2 → Lie N) = 0 + YMFlow.Lib.Misc.sliceL r 0 by simp] at h
  rw [iteratedFDeriv_comp_affine (YMFlow.Lib.Misc.sliceL r) h]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, YMFlow.Lib.Misc.sliceL_single, map_zero, add_zero]

/-- **The derivatives of one term are multilinear in the directions.** -/
theorem dirDeriv_tTerm_matAct (W : LocalTerms N c Cj) (X : Lie N) (t : ℝ) (p : Pt ℤ × Finset (Link ℤ))
    {k : ℕ} (es : Fin k → Link ℤ) (M : Fin k → LieEnd N) (r : Fin k → LieIdx N) :
    dirDeriv (tTerm W X t p) 0 es (fun i => matAct (M i) (lieBasis N (r i))) =
      ∑ r' : Fin k → LieIdx N, (∏ i, M i (r' i) (r i)) *
        dirDeriv (tTerm W X t p) 0 es (fun i => lieBasis N (r' i)) := by
  rw [dirDeriv_tTerm]
  simp_rw [dirDeriv_tTerm]
  have h : (fun i => restr X t (shiftLinks p.1 p.2) (atLink (es i) (matAct (M i) (lieBasis N (r i))))) =
      fun i => ∑ β, M i β (r i) • restr X t (shiftLinks p.1 p.2) (atLink (es i) (lieBasis N β)) := by
    funext i
    rw [YMFlow.Lib.SUChart.matAct_basis, YMFlow.Lib.Taylor.atLink_sum_Ward, restr_sumIdx]
  rw [h, ContinuousMultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun r' _ => ?_
  rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow YMFlow.LocalTerms
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem HH_symm (W : LocalTerms N c Cj) (X : Lie N) (e e' : Link ℤ) (t : ℝ) :
    HH W X e' e t = (HH W X e e' t).transpose := by
  ext γ δ
  simp only [HH, Hp, Matrix.transpose_apply]
  exact tsum_congr fun p => hess2_comm (hT_dep W p) (hT_smooth W p) _ _ _

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped ENNReal NNReal
open YMFlow YMFlow.LocalTerms
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem cNorm_hT_le (W : LocalTerms N c Cj) (p : Pt ℤ × Finset (Link ℤ)) (j : ℕ) :
    cNorm (YMFlow.Lib.Series.fT W p) (YMFlow.Lib.Misc.supp p) j ≤ cNorm (W.a p.2) p.2 j := by
  unfold cNorm
  refine iSup₂_mono fun i _ => ?_
  unfold supDeriv
  refine iSup_le fun U => ?_
  have h := YMFlow.Lib.Torus.norm_derivX_shift (W.a p.2) p.1 p.2 U i
  have h' : (‖derivX (YMFlow.Lib.Series.fT W p) (YMFlow.Lib.Misc.supp p) U i‖₊ : ℝ≥0∞) = ‖derivX (W.a p.2) p.2 (translate p.1 U) i‖₊ := by
    congr 1; exact NNReal.eq h
  rw [h']
  exact le_iSup (fun U => (‖derivX (W.a p.2) p.2 U i‖₊ : ℝ≥0∞)) _

theorem cNorm_hT_ne_top (W : LocalTerms N c Cj) (p : Pt ℤ × Finset (Link ℤ)) (j : ℕ) :
    cNorm (YMFlow.Lib.Series.fT W p) (YMFlow.Lib.Misc.supp p) j ≠ ⊤ :=
  ne_top_of_le_ne_top (YMFlow.Lib.OneStep.cNorm_ne_top W p.2 j) (cNorm_hT_le W p j)

theorem cNorm_hT_toReal_le (W : LocalTerms N c Cj) (p : Pt ℤ × Finset (Link ℤ)) {j k : ℕ} (hjk : j ≤ k) :
    (cNorm (YMFlow.Lib.Series.fT W p) (YMFlow.Lib.Misc.supp p) j).toReal ≤ (cNorm (W.a p.2) p.2 k).toReal :=
  ENNReal.toReal_mono (YMFlow.Lib.OneStep.cNorm_ne_top W p.2 k) ((cNorm_hT_le W p j).trans (cNorm_mono _ _ hjk))

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Topology
open Filter
open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem norm_chartT_le (W : LocalTerms N c Cj) (X : Lie N) (t : ℝ) (p : Pt ℤ × Finset (Link ℤ)) (m : ℕ) :
    ‖iteratedFDeriv ℝ m (chartT W X t p) 0‖ ≤ (cNorm (W.a p.2) p.2 m).toReal := by
  have := YMFlow.Lib.Torus.norm_derivX_shift (W.a p.2) p.1 p.2 (magField X t) m
  unfold derivX at this
  rw [this]
  exact norm_derivX_le W p.2 _ le_rfl

/-- **The bound of one term**: `|∂_lT_p(0)| ≤ w(l) ‖a_X‖_{C^{|l|}}`, and `0` unless the first link of `l` is in `X + x`. -/
theorem abs_dD_tTerm_le (W : LocalTerms N c Cj) (X : Lie N) (t : ℝ) (p : Pt ℤ × Finset (Link ℤ))
    (a : Link ℤ × Lie N) (l : List (Link ℤ × Lie N)) :
    |dD (tTerm W X t p) 0 (a :: l)| ≤
      wtL X t (a :: l) * (if a.1 ∈ shiftLinks p.1 p.2 then (cNorm (W.a p.2) p.2 (a :: l).length).toReal else 0) := by
  rw [dD_tTerm, ← Real.norm_eq_abs]
  set f := iteratedFDeriv ℝ (a :: l).length (chartT W X t p) 0
  set r := fun i => restr X t (shiftLinks p.1 p.2) (fieldsL (a :: l) i)
  have hw : 0 ≤ wtL X t (a :: l) := Finset.prod_nonneg fun _ _ => norm_nonneg _
  split_ifs with ha
  · calc ‖f r‖ ≤ ‖f‖ * ∏ i, ‖r i‖ := f.le_opNorm r
      _ ≤ (cNorm (W.a p.2) p.2 (a :: l).length).toReal * wtL X t (a :: l) := by
          refine mul_le_mul (norm_chartT_le W X t p _) ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _)
            ENNReal.toReal_nonneg
          exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => norm_restr_atI_le X t _ _ _
      _ = _ := mul_comm _ _
  · have h0 : r ⟨0, by simp⟩ = 0 := restr_atI_eq_zero X t _ ha
    rw [f.map_coord_zero _ h0, norm_zero, mul_zero]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Matrix.Norms.Frobenius Topology
open Filter
open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem norm_chartT_le' (W : LocalTerms N c Cj) (X : Lie N) (t : ℝ) (p : Pt ℤ × Finset (Link ℤ)) {i j : ℕ}
    (hij : i ≤ j) : ‖iteratedFDeriv ℝ i (chartT W X t p) 0‖ ≤ (cNorm (W.a p.2) p.2 j).toReal := by
  have := YMFlow.Lib.Torus.norm_derivX_shift (W.a p.2) p.1 p.2 (magField X t) i
  unfold derivX at this
  rw [this]
  exact norm_derivX_le W p.2 _ hij

/-- **Faà di Bruno for one term.** -/
theorem norm_iteratedFDeriv_HT_le (W : LocalTerms N c Cj) (X : Lie N) (t : ℝ) (p : Pt ℤ × Finset (Link ℤ))
    {K : ℝ} (hK : 0 ≤ K) (hκ : ∀ f : shiftLinks p.1 p.2, |YMFlow.Lib.Laplace.th1 f.1| ≤ K) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (HT W X t p) 0‖ ≤
      (n.factorial : ℝ) * (cNorm (W.a p.2) p.2 n).toReal * (MLg N n * (1 + K * ‖X‖)) ^ n := by
  have hg : ContDiffAt ℝ n (chartT W X t p) (LamT X (shiftLinks p.1 p.2) 0) := by
    rw [LamT_zero]; exact contDiffAt_chartT W X t p n
  have := YMFlow.Lib.Taylor.norm_iteratedFDeriv_comp_le_at_Ward hg ((contDiffAt_LamT X _).of_le (by exact_mod_cast le_top))
    (C := (cNorm (W.a p.2) p.2 n).toReal) (D := MLg N n * (1 + K * ‖X‖))
    (fun i hi => by rw [LamT_zero]; exact norm_chartT_le' W X t p hi)
    (fun i hi1 hi => norm_iteratedFDeriv_LamT_le X _ hK hκ hi1 hi)
  exact this

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Topology
open Filter
open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- **The derivatives in `t` of one term**, bounded uniformly in `t`. -/
theorem norm_iteratedFDeriv_hT_le (W : LocalTerms N c Cj) (X : Lie N) (p : Pt ℤ × Finset (Link ℤ)) {m : ℕ}
    (w : Fin m → (shiftLinks p.1 p.2 → Lie N)) {K : ℝ} (hK : 0 ≤ K)
    (hκ : ∀ f : shiftLinks p.1 p.2, |YMFlow.Lib.Laplace.th1 f.1| ≤ K) (k : ℕ) (t : ℝ) :
    ‖iteratedFDeriv ℝ k (hT W X p w) t‖ ≤ (∏ i, ‖w i‖) * (((k + m).factorial : ℝ) *
      (cNorm (W.a p.2) p.2 (k + m)).toReal * (MLg N (k + m) * (1 + K * ‖X‖)) ^ (k + m)) := by
  have hev : (fun τ => hT W X p w (t + τ)) =ᶠ[𝓝 0] PsiT W X t p w := eventually_hT_eq W X t p w
  have e : iteratedFDeriv ℝ k (fun τ => hT W X p w (t + τ)) 0 = iteratedFDeriv ℝ k (PsiT W X t p w) 0 :=
    (hev.iteratedFDeriv ℝ k).eq_of_nhds
  rw [iteratedFDeriv_comp_add_left] at e
  simp only [add_zero] at e
  rw [e]
  exact (norm_iteratedFDeriv_PsiT_le W X t p w k).trans
    (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_HT_le W X t p hK hκ (k + m)) (by positivity))

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped ENNReal NNReal
open YMFlow YMFlow.LocalTerms
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- For a link `e`, `Σ_{p : e ∈ T_p} |S| (1 + d(S))^k ‖a_S‖_{C^j}` converges. -/
theorem summable_mem_weight (W : LocalTerms N c Cj) (e : Link ℤ) (k j : ℕ) :
    Summable fun p : Pt ℤ × Finset (Link ℤ) =>
      if e ∈ shiftLinks p.1 p.2 then (p.2.card : ℝ) * (1 + (dOrigin p.2 : ℝ)) ^ k *
        (cNorm (W.a p.2) p.2 j).toReal else 0 := by
  let S := {t : Pt ℤ × Finset (Link ℤ) // ((e.1 - t.1, e.2) : Link ℤ) ∈ t.2}
  let F : Pt ℤ × Finset (Link ℤ) → ℝ := fun t =>
    if e ∈ shiftLinks t.1 t.2 then (t.2.card : ℝ) * (1 + (dOrigin t.2 : ℝ)) ^ k *
      (cNorm (W.a t.2) t.2 j).toReal else 0
  have hF : ∀ t, t ∉ Set.range (Subtype.val : S → _) → F t = 0 := by
    intro t ht
    have : e ∉ shiftLinks t.1 t.2 := by
      intro h
      exact ht ⟨⟨t, (YMFlow.Lib.Torus.mem_shiftLinks t.1 t.2 e).1 h⟩, rfl⟩
    simp only [F, this, if_false]
  show Summable F
  rw [← Function.Injective.summable_iff (g := (Subtype.val : S → _)) Subtype.val_injective hF]
  let ι : S → (Σ X : Finset (Link ℤ), ↥X) := fun t => ⟨t.1.2, ⟨(e.1 - t.1.1, e.2), t.2⟩⟩
  have hι : Function.Injective ι := by
    rintro ⟨⟨x₁, X₁⟩, h₁⟩ ⟨⟨x₂, X₂⟩, h₂⟩ h
    have hX : X₁ = X₂ := congrArg Sigma.fst h
    subst hX
    have h' := congrArg (fun σ : (Σ X : Finset (Link ℤ), ↥X) => (σ.2 : Link ℤ)) h
    simp only [ι, Prod.mk.injEq, sub_right_inj, and_true] at h'
    subst h'
    rfl
  let G : (Σ X : Finset (Link ℤ), ↥X) → ℝ := fun σ =>
    (σ.1.card : ℝ) * (1 + (dOrigin σ.1 : ℝ)) ^ k * (cNorm (W.a σ.1) σ.1 j).toReal
  have hG : Summable G := by
    refine (summable_sigma_of_nonneg fun σ => by positivity).2 ⟨fun _ => Summable.of_finite, ?_⟩
    have h : ∀ X : Finset (Link ℤ), ∑' y : ↥X, G ⟨X, y⟩ =
        (X.card : ℝ) * ((X.card : ℝ) * (1 + (dOrigin X : ℝ)) ^ k * (cNorm (W.a X) X j).toReal) :=
      fun X => by rw [tsum_fintype]; simp [G, Finset.sum_const]
    simp only [h]
    refine Summable.of_nonneg_of_le (fun X => by positivity) (fun X => ?_)
      ((YMFlow.Lib.OneStep.summable_pow_cNorm W (k + 8) j).mul_left (64 * 64))
    have hc := YMFlow.Lib.Graphs.card_le_ball_CriticalField X
    have h0 : (0 : ℝ) ≤ X.card := Nat.cast_nonneg _
    have hd : (1 : ℝ) ≤ 1 + (dOrigin X : ℝ) := by have := Nat.cast_nonneg (α := ℝ) (dOrigin X); linarith
    have hn : 0 ≤ (cNorm (W.a X) X j).toReal := ENNReal.toReal_nonneg
    have h2 : (X.card : ℝ) * (X.card : ℝ) ≤ 64 * 64 * (1 + (dOrigin X : ℝ)) ^ 8 := by
      have := mul_le_mul hc hc h0 (by positivity)
      calc _ ≤ 64 * (1 + (dOrigin X : ℝ)) ^ 4 * (64 * (1 + (dOrigin X : ℝ)) ^ 4) := this
        _ = _ := by ring
    calc (X.card : ℝ) * ((X.card : ℝ) * (1 + (dOrigin X : ℝ)) ^ k * (cNorm (W.a X) X j).toReal)
        = ((X.card : ℝ) * (X.card : ℝ)) * ((1 + (dOrigin X : ℝ)) ^ k * (cNorm (W.a X) X j).toReal) := by ring
      _ ≤ (64 * 64 * (1 + (dOrigin X : ℝ)) ^ 8) * ((1 + (dOrigin X : ℝ)) ^ k * (cNorm (W.a X) X j).toReal) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = 64 * 64 * ((1 + (dOrigin X : ℝ)) ^ (k + 8) * (cNorm (W.a X) X j).toReal) := by ring
  refine Summable.of_nonneg_of_le (f := G ∘ ι) (g := F ∘ Subtype.val)
    (fun t => by simp only [Function.comp_apply, F]; split_ifs <;> positivity)
    (fun t => ?_) (Summable.comp_injective (f := G) (i := ι) hG hι)
  simp only [Function.comp_apply, F, G, ι]
  split_ifs
  · exact le_rfl
  · positivity

/-- A link of `T_p` is within `|e| + 2d(S)` of the origin when `e ∈ T_p`. -/
theorem pdist_le_of_mem {p : Pt ℤ × Finset (Link ℤ)} {e f : Link ℤ} (he : e ∈ YMFlow.Lib.Misc.supp p) (hf : f ∈ YMFlow.Lib.Misc.supp p) :
    pdist f.1 0 ≤ pdist e.1 0 + 2 * dOrigin p.2 := by
  rw [YMFlow.Lib.Torus.mem_shiftLinks] at he hf
  have h1 : pdist (e.1 - p.1) 0 ≤ dOrigin p.2 := pdist_le_dOrigin he
  have h2 : pdist (f.1 - p.1) 0 ≤ dOrigin p.2 := pdist_le_dOrigin hf
  have tri : ∀ a b : Pt ℤ, pdist (a + b) 0 ≤ pdist a 0 + pdist b 0 := by
    intro a b
    unfold pdist
    refine Finset.sup_le fun i _ => ?_
    have ha := Finset.le_sup (f := fun i => CoordAbs.cabs (a i - (0 : Pt ℤ) i)) (Finset.mem_univ i)
    have hb := Finset.le_sup (f := fun i => CoordAbs.cabs (b i - (0 : Pt ℤ) i)) (Finset.mem_univ i)
    simp only [CoordAbs.cabs, Pi.zero_apply, sub_zero, Pi.add_apply] at ha hb ⊢
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add ha hb)
  have hneg : ∀ a : Pt ℤ, pdist (-a) 0 = pdist a 0 := by
    intro a; unfold pdist; simp [CoordAbs.cabs]
  have e1 : f.1 = (f.1 - p.1) + (-(e.1 - p.1)) + e.1 := by abel
  have := tri ((f.1 - p.1) + (-(e.1 - p.1))) e.1
  have h3 := tri (f.1 - p.1) (-(e.1 - p.1))
  rw [hneg] at h3
  rw [← e1] at this
  omega

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open Filter Topology
open scoped ENNReal NNReal
open YMFlow YMFlow.LocalTerms
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- `|T_p| ≥ 1` when `e ∈ T_p`. -/
theorem one_le_card {p : Pt ℤ × Finset (Link ℤ)} {e : Link ℤ} (he : e ∈ YMFlow.Lib.Misc.supp p) : (1 : ℝ) ≤ p.2.card := by
  have : p.2.Nonempty := ⟨_, (YMFlow.Lib.Torus.mem_shiftLinks p.1 p.2 e).1 he⟩
  exact_mod_cast Finset.card_pos.2 this

/-- `bnd p ≤ C(e) |S| (1 + d(S))^M (1 + d(S))⁴ ‖a_S‖_{C⁴}` and the weighted sums converge. -/
theorem summable_bnd_weight (W : LocalTerms N c Cj) (e : Link ℤ) (M : ℕ) :
    Summable fun p : Pt ℤ × Finset (Link ℤ) =>
      (p.2.card : ℝ) * (1 + (dOrigin p.2 : ℝ)) ^ M * bnd W e p := by
  have hs := (summable_mem_weight W e (M + 4) 4).mul_left
    (24 * (gamC N * (2 * (2 + (pdist e.1 0 : ℝ)))) ^ 4)
  refine Summable.of_nonneg_of_le (fun p => ?_) (fun p => ?_) hs
  · have := bnd_nonneg W e p; positivity
  · unfold bnd
    split_ifs with he
    · have hr := rad_le e p
      have h1 : (0 : ℝ) ≤ gamC N := by linarith [one_le_gamC (N := N)]
      have hr0 : 0 ≤ rad e p := by linarith [one_le_rad e p]
      have hg : (gamC N * rad e p) ^ 4 ≤
          (gamC N * (2 * (2 + (pdist e.1 0 : ℝ)))) ^ 4 * (1 + (dOrigin p.2 : ℝ)) ^ 4 := by
        rw [← mul_pow]
        apply pow_le_pow_left₀ (by positivity)
        calc gamC N * rad e p ≤ gamC N * (2 * (2 + (pdist e.1 0 : ℝ)) * (1 + (dOrigin p.2 : ℝ))) :=
              mul_le_mul_of_nonneg_left hr h1
          _ = _ := by ring
      have hc0 : 0 ≤ (cNorm (W.a p.2) p.2 4).toReal := ENNReal.toReal_nonneg
      have hd0 : (0 : ℝ) ≤ (1 + (dOrigin p.2 : ℝ)) ^ M := by positivity
      have hk0 : (0 : ℝ) ≤ p.2.card := Nat.cast_nonneg _
      calc (p.2.card : ℝ) * (1 + (dOrigin p.2 : ℝ)) ^ M *
            (24 * (cNorm (W.a p.2) p.2 4).toReal * (gamC N * rad e p) ^ 4)
          ≤ (p.2.card : ℝ) * (1 + (dOrigin p.2 : ℝ)) ^ M * (24 * (cNorm (W.a p.2) p.2 4).toReal *
            ((gamC N * (2 * (2 + (pdist e.1 0 : ℝ)))) ^ 4 * (1 + (dOrigin p.2 : ℝ)) ^ 4)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul_of_nonneg_left hg (by positivity)
        _ = 24 * (gamC N * (2 * (2 + (pdist e.1 0 : ℝ)))) ^ 4 * ((p.2.card : ℝ) *
            (1 + (dOrigin p.2 : ℝ)) ^ (M + 4) * (cNorm (W.a p.2) p.2 4).toReal) := by ring
    · simp

theorem summable_bnd (W : LocalTerms N c Cj) (e : Link ℤ) : Summable (bnd W e) := by
  refine Summable.of_nonneg_of_le (bnd_nonneg W e) (fun p => ?_) (summable_bnd_weight W e 0)
  by_cases he : e ∈ YMFlow.Lib.Misc.supp p
  · have := one_le_card he
    have := bnd_nonneg W e p
    simp only [pow_zero, mul_one]
    nlinarith
  · simp [bnd, he]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open Filter Topology
open YMFlow YMFlow.LocalTerms
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem summable_mem_cNorm (W : LocalTerms N c Cj) (e : Link ℤ) (j : ℕ) :
    Summable fun p : Pt ℤ × Finset (Link ℤ) =>
      if e ∈ YMFlow.Lib.Misc.supp p then (cNorm (W.a p.2) p.2 j).toReal else 0 := by
  refine Summable.of_nonneg_of_le (fun p => by split_ifs <;> positivity) (fun p => ?_)
    (summable_mem_weight W e 0 j)
  by_cases he : e ∈ YMFlow.Lib.Misc.supp p
  · have h1 := one_le_card he
    have h0 : 0 ≤ (cNorm (W.a p.2) p.2 j).toReal := ENNReal.toReal_nonneg
    simp only [YMFlow.Lib.Misc.supp] at he
    simp only [YMFlow.Lib.Misc.supp, he, if_true, pow_zero, mul_one]
    nlinarith
  · simp only [YMFlow.Lib.Misc.supp] at he
    simp [YMFlow.Lib.Misc.supp, he]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Topology
open Filter
open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem summable_dD_tTerm (W : LocalTerms N c Cj) (X : Lie N) (t : ℝ) (l : List (Link ℤ × Lie N)) (hl : l ≠ []) :
    Summable fun p : Pt ℤ × Finset (Link ℤ) => dD (tTerm W X t p) 0 l := by
  obtain ⟨a, l', rfl⟩ := List.exists_cons_of_ne_nil hl
  refine Summable.of_norm_bounded ((YMFlow.Lib.Series.summable_mem_cNorm W a.1 (a :: l').length).mul_left (wtL X t (a :: l'))) ?_
  intro p
  rw [Real.norm_eq_abs]
  exact abs_dD_tTerm_le W X t p a l'

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open Filter Topology
open YMFlow YMFlow.LocalTerms
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem summable_ubd (W : LocalTerms N c Cj) (e e' : Link ℤ) (v w : Lie N) : Summable (ubd W e e' v w) := by
  have hs := ((summable_mem_cNorm W e 2).add (summable_mem_cNorm W e' 2)).mul_left
    (2 * (1 + (‖v‖ + ‖w‖)) ^ 2)
  refine Summable.of_nonneg_of_le (fun p => ?_) (fun p => ?_) hs
  · unfold ubd; split_ifs
    · have := ENNReal.toReal_nonneg (a := cNorm (W.a p.2) p.2 2); positivity
    · exact le_rfl
  · have h0 : 0 ≤ (cNorm (W.a p.2) p.2 2).toReal := ENNReal.toReal_nonneg
    unfold ubd
    by_cases he : e ∈ YMFlow.Lib.Misc.supp p <;> by_cases he' : e' ∈ YMFlow.Lib.Misc.supp p <;> simp only [he, he', or_true,
      or_false, if_true, if_false] <;> nlinarith [sq_nonneg (1 + (‖v‖ + ‖w‖))]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem summable_vB (W : LocalTerms N c Cj) (S : Finset (Link ℤ)) (M : ℝ) : Summable (vB W S M) := by
  unfold vB
  refine summable_sum fun e _ => ?_
  have := ((YMFlow.Lib.Series.summable_mem_cNorm W e 3).mul_left (2 * (1 + M) ^ 3))
  refine this.congr fun p => ?_
  split_ifs <;> ring

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow YMFlow.LocalTerms
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem summable_hbf (W : LocalTerms N c Cj) (e e' : Link ℤ) : Summable (hbf W e e') :=
  Summable.of_nonneg_of_le (hbf_nonneg W e e') (hbf_le W e e') (summable_bnd W e)

theorem Rr_le_of_mem {p : Pt ℤ × Finset (Link ℤ)} {e e' : Link ℤ} (he : e ∈ YMFlow.Lib.Misc.supp p) (he' : e' ∈ YMFlow.Lib.Misc.supp p) :
    Rr e' ≤ 2 * Rr e * (1 + (dOrigin p.2 : ℝ)) := by
  have h := pdist_le_of_mem he he'
  have h' : (pdist e'.1 0 : ℝ) ≤ pdist e.1 0 + 2 * dOrigin p.2 := by exact_mod_cast h
  have h0 : (0 : ℝ) ≤ dOrigin p.2 := Nat.cast_nonneg _
  have h2 := two_le_Rr e
  unfold Rr at *
  nlinarith

theorem summable_hb_weight (W : LocalTerms N c Cj) (e : Link ℤ) (K : ℕ) :
    Summable fun e' => hb W e e' * Rr e' ^ K := by
  let g : (Pt ℤ × Finset (Link ℤ)) × Link ℤ → ℝ := fun q => hbf W e q.2 q.1 * Rr q.2 ^ K
  have hR : ∀ f, 0 ≤ Rr f := fun f => by linarith [two_le_Rr f]
  have hg0 : 0 ≤ g := fun q => mul_nonneg (hbf_nonneg _ _ _ _) (pow_nonneg (hR _) _)
  have hzero : ∀ p e', e' ∉ YMFlow.Lib.Misc.supp p → g (p, e') = 0 := fun p e' h => by
    simp only [g, hbf, if_neg h, zero_mul]
  have hsec : ∀ p, Summable fun e' => g (p, e') := fun p =>
    summable_of_ne_finset_zero (s := YMFlow.Lib.Misc.supp p) fun e' h => hzero p e' h
  have hpos : ∀ {p : Pt ℤ × Finset (Link ℤ)}, 0 ≤ 2 * Rr e * (1 + (dOrigin p.2 : ℝ)) := fun {p} =>
    mul_nonneg (mul_nonneg zero_le_two (hR e)) (by positivity)
  have hterm : ∀ p e', g (p, e') ≤ bnd W e p * (2 * Rr e * (1 + (dOrigin p.2 : ℝ))) ^ K := by
    intro p e'
    by_cases h : e' ∈ YMFlow.Lib.Misc.supp p
    · by_cases he : e ∈ YMFlow.Lib.Misc.supp p
      · simp only [g, hbf, if_pos h]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hR _) (Rr_le_of_mem he h) K) (bnd_nonneg W e p)
      · simp only [g, hbf, if_pos h, bnd, if_neg he, zero_mul, le_refl]
    · rw [hzero p e' h]
      exact mul_nonneg (bnd_nonneg W e p) (pow_nonneg hpos K)
  have hmarg : Summable fun p => ∑' e', g (p, e') := by
    refine Summable.of_nonneg_of_le (fun p => tsum_nonneg fun e' => hg0 (p, e')) (fun p => ?_)
      ((summable_bnd_weight W e K).mul_left ((2 * Rr e) ^ K))
    rw [tsum_eq_sum (s := YMFlow.Lib.Misc.supp p) fun e' h => hzero p e' h]
    refine (Finset.sum_le_sum fun e' _ => hterm p e').trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hc : ((YMFlow.Lib.Misc.supp p).card : ℝ) ≤ p.2.card := by exact_mod_cast Finset.card_image_le
    have hb0 : 0 ≤ bnd W e p * (2 * Rr e * (1 + (dOrigin p.2 : ℝ))) ^ K :=
      mul_nonneg (bnd_nonneg W e p) (pow_nonneg hpos K)
    refine (mul_le_mul_of_nonneg_right hc hb0).trans (le_of_eq ?_)
    rw [mul_pow]
    ring
  have hs : Summable g := (summable_prod_of_nonneg hg0).2 ⟨hsec, hmarg⟩
  have hs' : Summable (g ∘ Equiv.prodComm (Link ℤ) (Pt ℤ × Finset (Link ℤ))) :=
    (Equiv.prodComm (Link ℤ) (Pt ℤ × Finset (Link ℤ))).summable_iff.2 hs
  have h3 := ((summable_prod_of_nonneg (f := g ∘ Equiv.prodComm (Link ℤ) (Pt ℤ × Finset (Link ℤ)))
    fun q => hg0 _).1 hs').2
  refine h3.congr fun e' => ?_
  simp only [Function.comp_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, g]
  rw [tsum_mul_right]
  rfl

theorem summable_dom_weight (W : LocalTerms N c Cj) (e : Link ℤ) (M : ℕ) :
    Summable fun e' => dom W e e' * (1 + ‖midpt e - midpt e'‖) ^ M := by
  unfold dom
  simp only [add_mul]
  refine Summable.add ?_ ?_
  · have hK := KA_nonneg (N := N)
    have hm := mx_nonneg (1 : LieEnd N)
    have hRe := two_le_Rr e
    refine Summable.of_nonneg_of_le (fun e' => ?_) (fun e' => ?_)
      ((summable_hb_weight W e (M + 4)).mul_left
        (3 * (nC N * nC N) * mx (1 : LieEnd N) * (2 * (1 + KA N)) ^ 2 * 2 ^ M * Rr e ^ (M + 4)))
    · exact mul_nonneg (mul_nonneg (by have := hb_nonneg W e e'; have := nC_nonneg (N := N); positivity)
        (mul_nonneg hm (sq_nonneg _))) (pow_nonneg (by positivity) _)
    · have hRe' := two_le_Rr e'
      have hS : Rr e + Rr e' ≤ Rr e * Rr e' := by nlinarith
      have hP : 1 ≤ Rr e * Rr e' := by nlinarith
      have ha : |aE e e'| ≤ 2 * (Rr e * Rr e') ^ 2 :=
        (abs_aE_le e e').trans (by gcongr)
      have hd := norm_d_le e e'
      have hbn := hb_nonneg W e e'
      have hn := nC_nonneg (N := N)
      have hP0 : 0 ≤ 2 * (Rr e * Rr e') := by linarith
      have h1 : 1 + |aE e e'| * KA N ≤ 2 * (1 + KA N) * (Rr e * Rr e') ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_right ha hK]
      have h2 : (1 + |aE e e'| * KA N) ^ 2 ≤ (2 * (1 + KA N) * (Rr e * Rr e') ^ 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1 2
      have h3 : (1 + ‖midpt e - midpt e'‖) ^ M ≤ (2 * (Rr e * Rr e')) ^ M :=
        pow_le_pow_left₀ (by positivity) (by linarith) M
      calc 3 * (nC N * (nC N * hb W e e')) * (mx (1 : LieEnd N) * (1 + |aE e e'| * KA N) ^ 2) *
            (1 + ‖midpt e - midpt e'‖) ^ M =
          (3 * (nC N * (nC N * hb W e e')) * mx (1 : LieEnd N)) *
            ((1 + |aE e e'| * KA N) ^ 2 * (1 + ‖midpt e - midpt e'‖) ^ M) := by ring
        _ ≤ (3 * (nC N * (nC N * hb W e e')) * mx (1 : LieEnd N)) *
            ((2 * (1 + KA N) * (Rr e * Rr e') ^ 2) ^ 2 * (2 * (Rr e * Rr e')) ^ M) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h2 h3 (by positivity) (by positivity))
            (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg hn (mul_nonneg hn hbn))) hm)
        _ = _ := by ring
  · refine summable_of_ne_finset_zero (s := YMFlow.Lib.Misc.sL e.1 ∪ YMFlow.Lib.Misc.sL e.tgt) fun e' h => ?_
    rw [Finset.mem_union, not_or] at h
    have h0 : ∑ x ∈ ({e.1, e.tgt} : Finset (Pt ℤ)),
        |sg e x * sg e' x| * (mx (1 : LieEnd N) * (1 + |bx e e' x| * KA N) ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · rw [sg_eq_zero h.1]; simp
      · rw [sg_eq_zero h.2]; simp
    rw [h0, zero_mul]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Matrix.Norms.Frobenius Topology
open Filter
open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem abs_kap_le {x : Pt ℤ} {Y : Finset (Link ℤ)} {e f : Link ℤ} (he : e ∈ shiftLinks x Y)
    (hf : f ∈ shiftLinks x Y) : |YMFlow.Lib.Laplace.th1 f| ≤ |(e.1 0 : ℝ)| + 2 * (dOrigin Y : ℝ) := by
  rw [YMFlow.Lib.Torus.mem_shiftLinks] at he hf
  have h1 := YMFlow.Lib.Graphs.subset_ballLinks Y he
  have h2 := YMFlow.Lib.Graphs.subset_ballLinks Y hf
  simp only [ballLinks, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc] at h1 h2
  have a1 := h1.1 0
  have a2 := h2.1 0
  simp only [Pi.sub_apply] at a1 a2
  have hz : |f.1 0| ≤ |e.1 0| + 2 * (dOrigin Y : ℤ) :=
    abs_le.2 ⟨by linarith [neg_abs_le (e.1 0)], by linarith [le_abs_self (e.1 0)]⟩
  have hz' : (|f.1 0| : ℝ) ≤ |(e.1 0 : ℝ)| + 2 * (dOrigin Y : ℝ) := by exact_mod_cast hz
  unfold YMFlow.Lib.Laplace.th1
  split_ifs
  · exact hz'
  · simp only [abs_zero]; positivity

/-- A weight of the terms: summable over the terms whose links contain `e` if `|X| g(X)` is summable. -/
theorem summable_mem_weight_Ward (e : Link ℤ) (g : Finset (Link ℤ) → ℝ) (hg0 : ∀ X, 0 ≤ g X)
    (hg : Summable fun X => (X.card : ℝ) * g X) :
    Summable fun t : Pt ℤ × Finset (Link ℤ) => if e ∈ shiftLinks t.1 t.2 then g t.2 else 0 := by
  let S := {t : Pt ℤ × Finset (Link ℤ) // ((e.1 - t.1, e.2) : Link ℤ) ∈ t.2}
  let F : Pt ℤ × Finset (Link ℤ) → ℝ := fun t => if e ∈ shiftLinks t.1 t.2 then g t.2 else 0
  have hF : ∀ t, t ∉ Set.range (Subtype.val : S → _) → F t = 0 := by
    intro t ht
    have : e ∉ shiftLinks t.1 t.2 := by
      intro h
      exact ht ⟨⟨t, (YMFlow.Lib.Torus.mem_shiftLinks t.1 t.2 e).1 h⟩, rfl⟩
    simp only [F, this, if_false]
  show Summable F
  rw [← Function.Injective.summable_iff (g := (Subtype.val : S → _)) Subtype.val_injective hF]
  let ι : S → (Σ X : Finset (Link ℤ), ↥X) := fun t => ⟨t.1.2, ⟨(e.1 - t.1.1, e.2), t.2⟩⟩
  have hι : Function.Injective ι := by
    rintro ⟨⟨x₁, X₁⟩, h₁⟩ ⟨⟨x₂, X₂⟩, h₂⟩ h
    have hX : X₁ = X₂ := congrArg Sigma.fst h
    subst hX
    have h' := congrArg (fun σ : (Σ X : Finset (Link ℤ), ↥X) => (σ.2 : Link ℤ)) h
    simp only [ι, Prod.mk.injEq, sub_right_inj, and_true] at h'
    subst h'
    rfl
  let G : (Σ X : Finset (Link ℤ), ↥X) → ℝ := fun σ => g σ.1
  have hG : Summable G := by
    refine (summable_sigma_of_nonneg fun σ => hg0 _).2 ⟨fun _ => Summable.of_finite, ?_⟩
    have h : ∀ X : Finset (Link ℤ), ∑' _ : ↥X, g X = (X.card : ℝ) * g X := fun X => by
      rw [tsum_fintype]
      simp [Finset.sum_const]
    show Summable fun X : Finset (Link ℤ) => ∑' _ : ↥X, g X
    simp only [h]
    exact hg
  refine Summable.of_nonneg_of_le (f := G ∘ ι) (g := F ∘ Subtype.val)
    (fun t => by simp only [Function.comp_apply, F]; split_ifs <;> simp [hg0])
    (fun t => ?_) (Summable.comp_injective (f := G) (i := ι) hG hι)
  simp only [Function.comp_apply, F, G, ι]
  split_ifs
  · exact le_rfl
  · exact hg0 _

end YMFlow.Lib.Taylor
