module

public import YMFlow.M3.Proofs.Ends.CoupJet
public import YMFlow.Lib.Ward.PK2
public import YMFlow.Lib.Ward.Ward05

/-!
# l.ends, helper: the coupling of the joint space in the coordinates of `CoupJet` (B:394-402, B:586)

For a coarse link `f` and small `t` the coupling `cpT K X f t` of the joint space (`YMFlow.Lib.Ward`), as a function of the finitely many
fields on which it depends, is near `0` the function `h(Lu, β_t(u))` of `CoupJet`: `L` reads the coarse coordinate at `f`, and `β_t` is the
coordinate of `Q_f` of the fine field at `U^{(t)}`, whose derivative at `0` is `Q'` (`QprimeKer`). The direction of the coarse
coordinate is gapped. The hypothesis `CpTau` contains `Q(U^{(t/b²)}) = U^{(t)}` (l.image).
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Ends

open Filter Topology YMFlow YMFlow.Lib.Ward
open scoped Matrix.Norms.Frobenius ContDiff

variable {N : ℕ}

/-- `h` is invariant under the rotations `exp(r ad_X)` of both arguments. -/
theorem hq_rot (X : Lie N) (r : ℝ) (x y : Lie N) :
    hq (matAct (YMFlow.Lib.SUChart.Ex X r) x, matAct (YMFlow.Lib.SUChart.Ex X r) y) = hq (x, y) := by
  unfold hq
  rw [← YMFlow.Lib.SUChart.adSU_expSU_eq, ← YMFlow.Lib.SUChart.adSU_expSU_eq, YMFlow.Lib.SUChart.expSU_adSU,
    YMFlow.Lib.SUChart.expSU_adSU, ← YMFlow.Lib.Haar.rho_conj (expSU (r • X)) (expSU x * (expSU y)⁻¹)]
  congr 1; group

variable {ε : ℝ} (K : Construction N ε) (X : Lie N)

/-- The label of the coarse link in the set on which the coupling depends. -/
@[expose] def cLab (f : Link ℤ) : cpK K f := ⟨.inr f, Finset.inr_mem_disjSum.2 (Finset.mem_singleton_self f)⟩

/-- The coarse coordinate at `f`. -/
@[expose] def cL (f : Link ℤ) : (cpK K f → Lie N) →L[ℝ] Lie N := ContinuousLinearMap.proj (cLab K f)

/-- The coordinate of `Q_f` of the fine field (the function of which `QprimeKer` is the derivative). -/
@[expose] def cB (f : Link ℤ) (t : ℝ) (a : cpK K f → Lie N) : Lie N :=
  matAct (Upsilon X t (midpt f) (ptR f.1))
    (logSU (coarseQ K (transField (fineX K.b X) t (jFine (YMFlow.Lib.Taylor.extK (cpK K f) a))) f * (magField X t f)⁻¹))

/-- `Q_f(U)(U^{(t)}_f)⁻¹`. -/
private def cW (f : Link ℤ) (t : ℝ) (a : cpK K f → Lie N) : SU N :=
  coarseQ K (transField (fineX K.b X) t (jFine (YMFlow.Lib.Taylor.extK (cpK K f) a))) f * (magField X t f)⁻¹

variable {K X} {τ : ℝ} (hτ : CpTau K X τ) (f : Link ℤ) {t : ℝ} (ht : |t| < τ)
include hτ ht

private theorem cW_zero : cW K X f t 0 = 1 := by
  unfold cW
  have e : jFine (YMFlow.Lib.Taylor.extK (cpK K f) (0 : cpK K f → Lie N)) = 0 := by rw [YMFlow.Lib.Taylor.extK_zero]; rfl
  rw [e, transField_zero, hτ.im t ht f, mul_inv_cancel]

private theorem cW_smooth : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
    (fun a => ((cW K X f t a : SU N) : Matrix (Fin N) (Fin N) ℂ)) 0 := by
  have h (i j : Fin N) : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun a : cpK K f → Lie N =>
      (coarseQ K (transField (fineX K.b X) t (jFine (YMFlow.Lib.Taylor.extK (cpK K f) a))) f).1 i j) 0 :=
    (contDiffAt_Q K X hτ f ht i j).comp (0 : cpK K f → Lie N) (contDiffAt_const.prodMk contDiffAt_id)
  have h2 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun a : cpK K f → Lie N =>
      ∑ i, ∑ j, (Matrix.singleLinearMap ℝ i j).toContinuousLinearMap
        ((coarseQ K (transField (fineX K.b X) t (jFine (YMFlow.Lib.Taylor.extK (cpK K f) a))) f).1 i j)) 0 :=
    ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => (ContinuousLinearMap.contDiff _).contDiffAt.comp _ (h i j)
  have h3 := h2.mul (contDiffAt_const (c := (((magField X t f)⁻¹ : SU N) : Matrix (Fin N) (Fin N) ℂ)))
  refine h3.congr_of_eventuallyEq (Eventually.of_forall fun a => ?_)
  show (coarseQ K _ f).1 * _ = _
  congr 1
  exact Matrix.matrix_eq_sum_single _

omit hτ ht in
private theorem cB_eq (a : cpK K f → Lie N) : cB K X f t a =
    matAct (Upsilon X t (midpt f) (ptR f.1)) (YMFlow.Lib.SUChart.skewL N (logSeries (cW K X f t a).1)) := rfl

/-- The coordinate of `Q_f` is smooth near `0`. -/
theorem cB_smooth : ContDiffAt ℝ 4 (cB K X f t) 0 := by
  have h1 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) logSeries ((cW K X f t 0 : SU N) : Matrix (Fin N) (Fin N) ℂ) := by
    rw [cW_zero hτ f ht]; exact YMFlow.Lib.Taylor.contDiffAt_log_one
  have h2 := (YMFlow.Lib.SUChart.skewL N).contDiff.contDiffAt.comp (0 : cpK K f → Lie N) (h1.comp (0 : cpK K f → Lie N) (cW_smooth hτ f ht))
  have h3 := (YMFlow.Lib.SUChart.matActLin (Upsilon X t (midpt f) (ptR f.1))).toContinuousLinearMap.contDiff.contDiffAt.comp
    (0 : cpK K f → Lie N) h2
  have h4 : ((4 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.2 le_top
  exact (h3.of_le h4).congr_of_eventuallyEq (Eventually.of_forall fun a => rfl)

theorem cB_zero : cB K X f t 0 = 0 := by
  rw [cB_eq f, cW_zero hτ f ht]
  have h := (YMFlow.Lib.Taylor.eventually_good (N := N)).self_of_nhds.1.self_of_nhds
  have h' : YMFlow.Lib.SUChart.skewL N (logSeries ((1 : SU N) : Matrix (Fin N) (Fin N) ℂ)) = 0 := by
    have e : YMFlow.Lib.Taylor.EL (0 : Lie N) = ((1 : SU N) : Matrix (Fin N) (Fin N) ℂ) := YMFlow.Lib.Taylor.EL_zero
    rw [← e]; exact h
  rw [h', YMFlow.Lib.Misc.matAct_zero]

/-- **The coupling of the joint space is `h(Lu, β_t(u))`.** -/
theorem cpT_eq : ∀ᶠ a in 𝓝 (0 : cpK K f → Lie N),
    cpT K X f t (YMFlow.Lib.Taylor.extK (cpK K f) a) = cG (cL K f) (cB K X f t) a := by
  have hc : Tendsto (fun a => cW K X f t a) (𝓝 0) (𝓝 1) := by
    have h := (cW_smooth hτ f ht).continuousAt
    have h' : ContinuousAt (fun a => cW K X f t a) 0 := by
      rw [ContinuousAt, tendsto_subtype_rng]; exact h
    have := h'.tendsto
    rwa [cW_zero hτ f ht] at this
  filter_upwards [hc.eventually eventually_expSU_logSU'] with a ha
  have e1 : cL K f a = jCoarse (YMFlow.Lib.Taylor.extK (cpK K f) a) f := by
    show a (cLab K f) = YMFlow.Lib.Taylor.extK (cpK K f) a (.inr f)
    unfold YMFlow.Lib.Taylor.extK
    rw [dif_pos (show (Sum.inr f : JLink) ∈ cpK K f from (cLab K f).2)]; rfl
  have hu : Upsilon X t (ptR f.1) (midpt f) * Upsilon X t (midpt f) (ptR f.1) = 1 := YMFlow.Lib.Misc.Upsilon_mul_symm X t _ _
  have e2 : matAct (Upsilon X t (ptR f.1) (midpt f)) (cB K X f t a) = logSU (cW K X f t a) := by
    show matAct _ (matAct _ (logSU (cW K X f t a))) = _
    rw [← YMFlow.Lib.SUChart.matAct_mul, hu, YMFlow.Lib.SUChart.matAct_one]
  unfold cG
  rw [← hq_rot X ((1 / 2 : ℝ) * (ptR f.1 0 + midpt f 0) * (midpt f 1 - ptR f.1 1) * t), ← YMFlow.Lib.SUChart.Upsilon_eq_Ex, e2, e1]
  unfold hq cpT
  rw [ha]
  unfold cW transField
  congr 1
  group

omit hτ ht in
/-- The direction of the coarse coordinate is gapped. -/
theorem gap_coarse (Y : Lie N) : Gap (cB K X f t) (Pi.single (cLab K f) Y) := by
  refine Eventually.of_forall fun u => ?_
  have hj (s : ℝ) : jFine (YMFlow.Lib.Taylor.extK (cpK K f) (u + s • (Pi.single (cLab K f) Y : cpK K f → Lie N))) =
      jFine (YMFlow.Lib.Taylor.extK (cpK K f) u) := by
    funext e
    show YMFlow.Lib.Taylor.extK (cpK K f) _ (.inl e) = YMFlow.Lib.Taylor.extK (cpK K f) _ (.inl e)
    unfold YMFlow.Lib.Taylor.extK
    split_ifs with h
    · have hne : (⟨.inl e, h⟩ : cpK K f) ≠ cLab K f := fun h' => by simpa [cLab] using congrArg Subtype.val h'
      simp [Pi.single_eq_of_ne hne]
    · rfl
  have hc (s : ℝ) : cB K X f t (u + s • (Pi.single (cLab K f) Y : cpK K f → Lie N)) = cB K X f t u := by
    unfold cB; rw [hj]
  unfold dd
  by_cases hd : DifferentiableAt ℝ (cB K X f t) u
  · rw [← hd.lineDeriv_eq_fderiv]
    unfold lineDeriv
    simp only [hc, deriv_const]
  · rw [fderiv_zero_of_not_differentiableAt hd]; rfl

omit hτ ht in
theorem cL_single (Y : Lie N) : cL K f (Pi.single (cLab K f) Y) = Y := by
  show (Pi.single (cLab K f) Y : cpK K f → Lie N) (cLab K f) = Y
  rw [Pi.single_eq_same]

/-- **The coupling of a coarse link against its Haar density** (B:595-600), for retained directions `r`, `r'`. -/
theorem cp_haar (H : HaarChart N) {r r' : cpK K f → Lie N} (hr : Ret (cL K f) (cB K X f t) r) (hr' : Ret (cL K f) (cB K X f t) r') :
    ∑ γ, dd r (dd r' (dd (Pi.single (cLab K f) (lieBasis N γ)) (dd (Pi.single (cLab K f) (lieBasis N γ))
      (fun a => cpT K X f t (YMFlow.Lib.Taylor.extK (cpK K f) a))))) 0 +
      2 * dd (cL K f r) (dd (cL K f r') (logUpsilonNeg H)) 0 = 0 := by
  rw [← gap_haar (cB_smooth hτ f ht) (cB_zero hτ f ht) H hr hr' (fun γ => Pi.single (cLab K f) (lieBasis N γ))
    (fun γ => gap_coarse f _) (fun γ => cL_single f _)]
  congr 1
  refine Finset.sum_congr rfl fun γ _ => ?_
  exact (dd_congr (dd_congr (dd_congr (dd_congr (cpT_eq hτ f ht) _) _) _) _).self_of_nhds

/-- The cubic vertex of the coupling: three retained directions. -/
theorem cp_rrr {a b c : cpK K f → Lie N} (ha : Ret (cL K f) (cB K X f t) a) (hb : Ret (cL K f) (cB K X f t) b)
    (hc : Ret (cL K f) (cB K X f t) c) : dd c (dd b (dd a (fun a => cpT K X f t (YMFlow.Lib.Taylor.extK (cpK K f) a)))) 0 = 0 := by
  rw [← cG_rrr (cB_smooth hτ f ht) (cB_zero hτ f ht) ha hb hc]
  exact (dd_congr (dd_congr (dd_congr (cpT_eq hτ f ht) _) _) _).self_of_nhds

/-- The cubic vertex of the coupling: the coarse coordinate and two retained directions. -/
theorem cp_grr (Y : Lie N) {a b : cpK K f → Lie N} (ha : Ret (cL K f) (cB K X f t) a) (hb : Ret (cL K f) (cB K X f t) b) :
    dd (Pi.single (cLab K f) Y) (dd b (dd a (fun a => cpT K X f t (YMFlow.Lib.Taylor.extK (cpK K f) a)))) 0 =
      -inner ℝ Y (dd b (dd a (cB K X f t)) 0) := by
  have h := cG_xrr (cB_smooth hτ f ht) (cB_zero hτ f ht) (Pi.single (cLab K f) Y) ha hb
  rw [cL_single, (gap_coarse f Y).self_of_nhds, sub_zero] at h
  rw [← h]
  exact (dd_congr (dd_congr (dd_congr (cpT_eq hτ f ht) _) _) _).self_of_nhds

/-- **The Schur complement of the coupling** (B:590): the quartic vertex of four retained directions minus the three contractions of the
cubic vertices over the coarse coordinate vanishes. -/
theorem cp_schur {a b c d : cpK K f → Lie N} (ha : Ret (cL K f) (cB K X f t) a) (hb : Ret (cL K f) (cB K X f t) b)
    (hc : Ret (cL K f) (cB K X f t) c) (hd : Ret (cL K f) (cB K X f t) d) :
    let G := fun a => cpT K X f t (YMFlow.Lib.Taylor.extK (cpK K f) a)
    let g := fun γ => (Pi.single (cLab K f) (lieBasis N γ) : cpK K f → Lie N)
    dd d (dd c (dd b (dd a G))) 0 =
      ∑ γ, (dd (g γ) (dd c (dd b G)) 0 * dd (g γ) (dd d (dd a G)) 0 + dd (g γ) (dd d (dd b G)) 0 * dd (g γ) (dd c (dd a G)) 0 +
        dd (g γ) (dd d (dd c G)) 0 * dd (g γ) (dd b (dd a G)) 0) := by
  intro G g
  have p (u v : Lie N) : ∑ γ, inner ℝ (lieBasis N γ) u * inner ℝ (lieBasis N γ) v = inner ℝ u v := by
    rw [← (lieBasis N).sum_inner_mul_inner u v]
    exact Finset.sum_congr rfl fun γ _ => by rw [real_inner_comm (lieBasis N γ) u]
  have e : dd d (dd c (dd b (dd a G))) 0 = dd d (dd c (dd b (dd a (cG (cL K f) (cB K X f t))))) 0 :=
    (dd_congr (dd_congr (dd_congr (dd_congr (cpT_eq hτ f ht) _) _) _) _).self_of_nhds
  rw [e, cG_rrrr (cB_smooth hτ f ht) (cB_zero hτ f ht) ha hb hc hd]
  simp only [G, g, cp_grr hτ f ht _ hb hc, cp_grr hτ f ht _ ha hd, cp_grr hτ f ht _ hb hd, cp_grr hτ f ht _ ha hc,
    cp_grr hτ f ht _ hc hd, cp_grr hτ f ht _ ha hb, neg_mul_neg, Finset.sum_add_distrib, p]

end YMFlow.M3.Proofs.Ends
