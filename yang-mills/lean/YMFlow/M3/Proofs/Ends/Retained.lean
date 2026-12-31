module

public import YMFlow.M3.Proofs.Ends.CoupLink
public import YMFlow.Lib.Ward.RL1

/-!
# l.ends, helper: the retained directions at `ϑ = 0` are the columns of `Ξ_f` (B:418, B:586)

At the coarse link `f` the column of `Ξ_f = (1, Q')` at a fine link `e` and a colour `Y` has the fine part `Y` at `e` and the coarse part
`Q'(f,e)Y`. The derivative of the coordinate of `Q_f` is `Q'` (`Qprime_eq`: its entries are the Taylor coefficients of `β_t'(0)`), so this
column is a retained direction (`ret_col`) and the identities of `CoupLink` apply. A fine link outside the ball on which `Q_f` depends has
`Q'(f,e) = 0` (`Qprime_off`).
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Ends

open Filter Topology YMFlow YMFlow.Lib.Ward

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {X : Lie N} {τ : ℝ}

/-- The label of a fine link in the set on which the coupling at `f` depends. -/
@[expose] def fLab {f : Link ℤ} {e : Link ℤ} (he : e ∈ ballF K f) : cpK K f := ⟨.inl e, Finset.inl_mem_disjSum.2 he⟩

/-- The column of `Ξ_f` at the fine direction `a`: the fine part is `a`, the coarse part is `β_t'(0)a`. -/
@[expose] def colF (K : Construction N ε) (X : Lie N) (f : Link ℤ) (t : ℝ) (a : cpK K f → Lie N) : cpK K f → Lie N :=
  a + Pi.single (cLab K f) (dd a (cB K X f t) 0)

/-- **The columns of `Ξ_f` are retained directions.** -/
theorem ret_col (f : Link ℤ) (t : ℝ) {a : cpK K f → Lie N} (ha : a (cLab K f) = 0) :
    Ret (cL K f) (cB K X f t) (colF K X f t a) := by
  unfold Ret colF
  rw [dd_add_dir, (gap_coarse f _).self_of_nhds, add_zero, map_add, cL_single]
  show _ = a (cLab K f) + _
  rw [ha, zero_add]

/-- The coordinate of `Q_f` as a function of the fine field. -/
private def cBF (K : Construction N ε) (X : Lie N) (f : Link ℤ) (t : ℝ) (A : Field ℤ (Lie N)) : Lie N :=
  matAct (Upsilon X t (midpt f) (ptR f.1)) (logSU (coarseQ K (transField (fineX K.b X) t A) f * (magField X t f)⁻¹))

private theorem cBF_congr (f : Link ℤ) (t : ℝ) {A A' : Field ℤ (Lie N)} (h : ∀ e ∈ ballF K f, A e = A' e) :
    cBF K X f t A = cBF K X f t A' := by
  unfold cBF
  rw [coarseQ_congr K fun e he => ?_]
  unfold transField
  rw [h e he]

private theorem dirDeriv_of {F : Field ℤ (Lie N) → ℝ} {e : Link ℤ} {Y : Lie N} {g : ℝ → ℝ} {d : ℝ} (hg : HasDerivAt g d 0)
    (h : ∀ s : ℝ, F (0 + s • atLink e Y) = g s) : dirDeriv F 0 ![e] ![Y] = d :=
  dirDeriv_one F 0 e Y (hg.congr_of_eventuallyEq (Eventually.of_forall h))

private theorem atLink_ne {e e' : Link ℤ} (h : e' ≠ e) (Y : Lie N) : (atLink e Y : Field ℤ (Lie N)) e' = 0 :=
  Pi.single_eq_of_ne (M := fun _ => Lie N) h Y

/-- The coordinate of `Q_f` along one fine link. -/
private theorem cBF_line (f : Link ℤ) (t : ℝ) {e : Link ℤ} (he : e ∈ ballF K f) (Y : Lie N) (s : ℝ) :
    cBF K X f t (0 + s • atLink e Y) = cB K X f t (s • (Pi.single (fLab he) Y : cpK K f → Lie N)) := by
  have h : cB K X f t (s • (Pi.single (fLab he) Y : cpK K f → Lie N)) =
      cBF K X f t (jFine (YMFlow.Lib.Taylor.extK (cpK K f) (s • (Pi.single (fLab he) Y : cpK K f → Lie N)))) := by
    unfold cB cBF; rfl
  rw [h]
  refine cBF_congr f t fun e' he' => ?_
  rw [zero_add, YMFlow.Lib.Taylor.extK_smul, YMFlow.Lib.Taylor.extK_single]
  have hr : jFine (s • YMFlow.Lib.Taylor.atI (fLab he).1 Y) e' = s • YMFlow.Lib.Taylor.atI (Sum.inl e : JLink) Y (.inl e') := rfl
  rw [hr, Pi.smul_apply]
  congr 1
  by_cases hee : e' = e
  · subst hee
    unfold atLink YMFlow.Lib.Taylor.atI
    rw [Pi.single_eq_same, Pi.single_eq_same]
  · rw [atLink_ne hee]
    unfold YMFlow.Lib.Taylor.atI
    rw [Pi.single_eq_of_ne fun h => hee (Sum.inl.inj h)]

/-- The entries of `Q'` as derivatives of `β_t`. -/
private theorem dirDeriv_cB (hτ : CpTau K X τ) (f : Link ℤ) {t : ℝ} (ht : |t| < τ) {e : Link ℤ} (he : e ∈ ballF K f) (α : LieIdx N)
    (Y : Lie N) : dirDeriv (fun A => inner ℝ (lieBasis N α) (cBF K X f t A)) 0 ![e] ![Y] =
      inner ℝ (lieBasis N α) (dd (Pi.single (fLab he) Y) (cB K X f t) 0) := by
  have hs : HasFDerivAt (cB K X f t) (fderiv ℝ (cB K X f t) 0) ((0 : ℝ) • (Pi.single (fLab he) Y : cpK K f → Lie N)) := by
    rw [zero_smul]; exact ((cB_smooth hτ f ht).differentiableAt (by norm_num)).hasFDerivAt
  have hl : HasDerivAt (fun s : ℝ => s • (Pi.single (fLab he) Y : cpK K f → Lie N)) (Pi.single (fLab he) Y) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (Pi.single (fLab he) Y : cpK K f → Lie N)
  have h := (innerSL ℝ (lieBasis N α)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hs.comp_hasDerivAt (0 : ℝ) hl)
  refine dirDeriv_of h fun s => ?_
  rw [cBF_line f t he Y s]
  rfl

/-- **`Q'` is the derivative of the coordinate of `Q`.** -/
theorem Qprime_eq (hτ : CpTau K X τ) (f : Link ℤ) {e : Link ℤ} (he : e ∈ ballF K f) (n : Fin 3) (α β : LieIdx N) :
    QprimeKer K X n f e α β =
      taylorCoeff n fun t => inner ℝ (lieBasis N α) (dd (Pi.single (fLab he) (lieBasis N β)) (cB K X f t) 0) := by
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), |t| < τ := by
    have := (continuous_abs (G := ℝ)).tendsto 0
    rw [abs_zero] at this
    exact this.eventually (gt_mem_nhds hτ.pos)
  unfold QprimeKer taylorCoeff
  congr 1
  refine Filter.EventuallyEq.iteratedDeriv_eq n ?_
  filter_upwards [hev] with t ht
  exact dirDeriv_cB hτ f ht he α (lieBasis N β)

/-- The entries of `β_t'(0)` are smooth in `t`. -/
theorem cB_entry_smooth (hτ : CpTau K X τ) (f : Link ℤ) {e : Link ℤ} (he : e ∈ ballF K f) (α : LieIdx N) (Y : Lie N) :
    ContDiffAt ℝ 2 (fun t => inner ℝ (lieBasis N α) (dd (Pi.single (fLab he) Y) (cB K X f t) 0)) 0 := by
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), |t| < τ := by
    have := (continuous_abs (G := ℝ)).tendsto 0
    rw [abs_zero] at this
    exact this.eventually (gt_mem_nhds hτ.pos)
  refine (contDiffAt_qEntry K X f e (lieBasis N α) Y 2).congr_of_eventuallyEq ?_
  filter_upwards [hev, eventually_differentiableAt_Lq K X f] with t ht hD
  rw [← dirDeriv_cB hτ f ht he α Y]
  exact dirDeriv_of (hasDerivAt_qLine K X f e t (lieBasis N α) Y hD) fun s => rfl

/-- `Q'` has finite range. -/
theorem Qprime_off (f : Link ℤ) {e : Link ℤ} (he : e ∉ ballF K f) (n : Fin 3) : QprimeKer K X n f e = 0 := by
  funext α β
  have h (t : ℝ) : dirDeriv (fun A => inner ℝ (lieBasis N α) (cBF K X f t A)) 0 ![e] ![lieBasis N β] = 0 := by
    refine dirDeriv_of (hasDerivAt_const (0 : ℝ) (inner ℝ (lieBasis N α) (cBF K X f t 0))) fun s => ?_
    rw [cBF_congr (A' := 0) f t fun e' he' => ?_]
    rw [zero_add, Pi.smul_apply, atLink_ne (fun h : e' = e => he (h ▸ he')), smul_zero]; rfl
  show taylorCoeff n (fun t => dirDeriv (fun A => inner ℝ (lieBasis N α) (cBF K X f t A)) 0 ![e] ![lieBasis N β]) = 0
  simp only [h]
  unfold taylorCoeff
  rw [iteratedDeriv_const]; split_ifs <;> simp

end YMFlow.M3.Proofs.Ends
