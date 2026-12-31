module

public import YMFlow.M1.Proofs.Mixed.Mat
public import YMFlow.Lib.Misc.Misc19
public import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.Lib.SUChart.SUChart06
import YMFlow.Lib.Taylor.Taylor02

@[expose] public section

open scoped Matrix.Norms.Frobenius

namespace YMFlow.M1.Mixed

variable {N : ℕ}

/-- The clauses of `LogRadius` which are used: a smooth local inverse `L` of `exp` near `1`. -/
def LogOK (N : ℕ) (c₁ : ℝ) (L : Lib.SUChart.Mat N → Lib.SUChart.Mat N) : Prop :=
  0 < c₁ ∧ (∀ᶠ X in nhds (0 : Lib.SUChart.Mat N), L (NormedSpace.exp X) = X) ∧
    ∀ V : SU N, absSU V < c₁ → L (V : Lib.SUChart.Mat N) = (logSU V).mat ∧
      ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) L (V : Lib.SUChart.Mat N)

theorem logOK_of_logRadius {c₁ : ℝ} (h : LogRadius N c₁) : ∃ L, LogOK N c₁ L := by
  obtain ⟨h0, -, -, -, L, h1, -, h3⟩ := h
  exact ⟨L, h0, h1, fun V hV => ⟨(h3 V hV).2.1, (h3 V hV).2.2⟩⟩

variable {c₁ : ℝ} {L : Lib.SUChart.Mat N → Lib.SUChart.Mat N}

/-- The smooth function of `(Y, t)` which is the logarithm of the product near `t = 0`. -/
noncomputable def FL (N : ℕ) (L : Lib.SUChart.Mat N → Lib.SUChart.Mat N) {k : ℕ} (p : (Fin k → Lie N) × (Fin k → ℝ)) :
    Lie N :=
  Lib.SUChart.skewL N (L (Lib.SUChart.PM p.1 p.2))

/-- The open set where the product is within `c₁` of the identity. -/
def Wset (N : ℕ) (c₁ : ℝ) (k : ℕ) : Set ((Fin k → Lie N) × (Fin k → ℝ)) :=
  {p | Lib.Misc.absMat (Lib.SUChart.PM p.1 p.2) < c₁}

theorem isOpen_Wset {k : ℕ} : IsOpen (Wset N c₁ k) :=
  isOpen_lt (Lib.Misc.continuous_absMat.comp (Lib.SUChart.contDiff_PM (n := 0)).continuous) continuous_const

theorem absSU_Psu {k : ℕ} (Y : Fin k → Lie N) (t : Fin k → ℝ) :
    absSU (Lib.SUChart.Psu Y t) = Lib.Misc.absMat (Lib.SUChart.PM Y t) := by
  rw [Lib.Misc.absSU_eq, Lib.SUChart.coe_Psu]

theorem logProd_eq_FL (hL : LogOK N c₁ L) {k : ℕ} {p : (Fin k → Lie N) × (Fin k → ℝ)}
    (hp : p ∈ Wset N c₁ k) : _root_.YMFlow.Mixed.logProd p.1 p.2 = FL N L p := by
  have hV : absSU (Lib.SUChart.Psu p.1 p.2) < c₁ := by rw [absSU_Psu]; exact hp
  have := (hL.2.2 _ hV).1
  rw [Lib.SUChart.coe_Psu] at this
  rw [logProd_eq, FL, this]
  exact (Lib.SUChart.skewL_matL _).symm

theorem contDiffOn_FL (hL : LogOK N c₁ L) {k : ℕ} :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (FL N L) (Wset N c₁ k) := by
  intro p hp
  have hV : absSU (Lib.SUChart.Psu p.1 p.2) < c₁ := by rw [absSU_Psu]; exact hp
  have h1 := (hL.2.2 _ hV).2
  rw [Lib.SUChart.coe_Psu] at h1
  refine ContDiffAt.contDiffWithinAt ?_
  exact (Lib.SUChart.skewL N).contDiff.contDiffAt.comp p
    (h1.comp p (Lib.SUChart.contDiff_PM.contDiffAt (x := p)))

theorem mem_Wset_zero (hL : LogOK N c₁ L) (hN : N ≠ 0) {k : ℕ} (Y : Fin k → Lie N) :
    (Y, (0 : Fin k → ℝ)) ∈ Wset N c₁ k := by
  show Lib.Misc.absMat (Lib.SUChart.PM Y 0) < c₁
  rw [Lib.SUChart.PM_zero, Lib.Misc.absMat_one hN]
  exact hL.1

theorem eventually_mem_Wset (hL : LogOK N c₁ L) (hN : N ≠ 0) {k : ℕ} (Y : Fin k → Lie N) :
    ∀ᶠ t in nhds (0 : Fin k → ℝ), (Y, t) ∈ Wset N c₁ k :=
  (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
    (isOpen_Wset.mem_nhds (mem_Wset_zero hL hN Y))

theorem contDiffAt_logProd (hL : LogOK N c₁ L) (hN : N ≠ 0) {k : ℕ} (Y : Fin k → Lie N) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (_root_.YMFlow.Mixed.logProd Y) 0 := by
  have hFL := (contDiffOn_FL hL (k := k)).contDiffAt
    (isOpen_Wset.mem_nhds (mem_Wset_zero hL hN Y))
  have hc : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t : Fin k → ℝ => (Y, t)) 0 :=
    (contDiff_const.prodMk contDiff_id).contDiffAt
  have := hFL.comp (0 : Fin k → ℝ) hc
  have hev : _root_.YMFlow.Mixed.logProd Y =ᶠ[nhds (0 : Fin k → ℝ)]
      (FL N L ∘ fun t : Fin k → ℝ => (Y, t)) := by
    filter_upwards [eventually_mem_Wset hL hN Y] with t ht
    have h := logProd_eq_FL hL ht
    simp only at h
    exact h
  exact this.congr_of_eventuallyEq hev

theorem hasFDerivAt_L_one (hL : LogOK N c₁ L) (hN : N ≠ 0) :
    HasFDerivAt L (1 : Lib.SUChart.Mat N →L[ℝ] Lib.SUChart.Mat N) 1 := by
  have h1 : absSU (1 : SU N) < c₁ := by
    rw [Lib.Misc.absSU_eq]
    show Lib.Misc.absMat (1 : Lib.SUChart.Mat N) < c₁
    rw [Lib.Misc.absMat_one hN]; exact hL.1
  have hc := (hL.2.2 1 h1).2
  have hdiff : DifferentiableAt ℝ L (1 : Lib.SUChart.Mat N) :=
    hc.differentiableAt (by simp)
  have hd : HasFDerivAt L (fderiv ℝ L 1) 1 := hdiff.hasFDerivAt
  have hcomp : HasFDerivAt (L ∘ NormedSpace.exp) ((fderiv ℝ L 1).comp (1 : Lib.SUChart.Mat N →L[ℝ] Lib.SUChart.Mat N)) 0 := by
    have : HasFDerivAt L (fderiv ℝ L 1) (NormedSpace.exp (0 : Lib.SUChart.Mat N)) := by
      rw [NormedSpace.exp_zero]; exact hd
    exact this.comp 0 (hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := Lib.SUChart.Mat N))
  have hid : HasFDerivAt (L ∘ NormedSpace.exp) (1 : Lib.SUChart.Mat N →L[ℝ] Lib.SUChart.Mat N) 0 :=
    (hasFDerivAt_id (0 : Lib.SUChart.Mat N)).congr_of_eventuallyEq (by
      filter_upwards [hL.2.1] with X hX using hX)
  have := hcomp.unique hid
  have e : fderiv ℝ L 1 = 1 := by
    rw [← ContinuousLinearMap.comp_id (fderiv ℝ L 1)]
    exact this
  rw [e] at hd
  exact hd

theorem hasFDerivAt_logProd (hL : LogOK N c₁ L) (hN : N ≠ 0) {k : ℕ} (Y : Fin k → Lie N) :
    HasFDerivAt (_root_.YMFlow.Mixed.logProd Y)
      (∑ i, (ContinuousLinearMap.proj i : (Fin k → ℝ) →L[ℝ] ℝ).smulRight (Y i)) 0 := by
  have h1' : HasFDerivAt L (1 : Lib.SUChart.Mat N →L[ℝ] Lib.SUChart.Mat N) (Lib.SUChart.PM Y 0) := by
    rw [Lib.SUChart.PM_zero]; exact hasFDerivAt_L_one hL hN
  have h3 := (Lib.SUChart.skewL N).hasFDerivAt.comp (0 : Fin k → ℝ) (h1'.comp 0 (hasFDerivAt_PM Y))
  have e : (Lib.SUChart.skewL N).comp ((1 : Lib.SUChart.Mat N →L[ℝ] Lib.SUChart.Mat N).comp
      (∑ i, (ContinuousLinearMap.proj i : (Fin k → ℝ) →L[ℝ] ℝ).smulRight (Lib.SUChart.iota N (Y i)))) =
      ∑ i, (ContinuousLinearMap.proj i : (Fin k → ℝ) →L[ℝ] ℝ).smulRight (Y i) := by
    ext t
    simp [map_sum, Lib.SUChart.skewL_matL]
  have hev : _root_.YMFlow.Mixed.logProd Y =ᶠ[nhds (0 : Fin k → ℝ)]
      (⇑(Lib.SUChart.skewL N) ∘ L ∘ Lib.SUChart.PM Y) := by
    filter_upwards [eventually_mem_Wset hL hN Y] with t ht
    have h := logProd_eq_FL hL ht
    simp only at h
    exact h
  exact (h3.congr_fderiv e).congr_of_eventuallyEq hev

theorem exists_bound_logProd (hL : LogOK N c₁ L) (hN : N ≠ 0) (k i : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ Y : Fin k → Lie N, (∀ l, ‖Y l‖ ≤ 1) →
      ‖iteratedFDeriv ℝ i (_root_.YMFlow.Mixed.logProd Y) 0‖ ≤ B := by
  have hK : IsCompact (Metric.closedBall (0 : Fin k → Lie N) 1) := isCompact_closedBall _ _
  have hS : IsCompact ((fun Y : Fin k → Lie N => (Y, (0 : Fin k → ℝ))) ''
      Metric.closedBall (0 : Fin k → Lie N) 1) :=
    hK.image (continuous_id.prodMk continuous_const)
  have hSW : ((fun Y : Fin k → Lie N => (Y, (0 : Fin k → ℝ))) ''
      Metric.closedBall (0 : Fin k → Lie N) 1) ⊆ Wset N c₁ k := by
    rintro _ ⟨Y, -, rfl⟩
    exact mem_Wset_zero hL hN Y
  have hcont : ContinuousOn (iteratedFDeriv ℝ i (FL N L)) (Wset N c₁ k) := by
    have h := (contDiffOn_FL hL (k := k)).continuousOn_iteratedFDerivWithin (m := i)
      (by exact_mod_cast le_top) isOpen_Wset.uniqueDiffOn
    exact h.congr (iteratedFDerivWithin_of_isOpen i isOpen_Wset).symm
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn (hcont.mono hSW)
  refine ⟨max B 0, le_max_right _ _, fun Y hY => ?_⟩
  have hYK : Y ∈ Metric.closedBall (0 : Fin k → Lie N) 1 := by
    rw [mem_closedBall_zero_iff]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 hY
  have hB1 := hB _ ⟨Y, hYK, rfl⟩
  have hev : _root_.YMFlow.Mixed.logProd Y =ᶠ[nhds (0 : Fin k → ℝ)]
      (fun t : Fin k → ℝ => FL N L (Y, t)) := by
    filter_upwards [eventually_mem_Wset hL hN Y] with t ht
    have h := logProd_eq_FL hL ht
    simp only at h
    exact h
  rw [(hev.iteratedFDeriv ℝ i).eq_of_nhds,
    Lib.Taylor.iteratedFDeriv_slice_Mixed (FL N L) isOpen_Wset (contDiffOn_FL hL) Y (mem_Wset_zero hL hN Y)
      (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hp : ∏ _l : Fin i, ‖ContinuousLinearMap.inr ℝ (Fin k → Lie N) (Fin k → ℝ)‖ ≤ 1 :=
    Finset.prod_le_one (fun _ _ => ContinuousLinearMap.opNorm_nonneg _) (fun _ _ => ContinuousLinearMap.norm_inr_le_one ℝ _ _)
  calc _ ≤ ‖iteratedFDeriv ℝ i (FL N L) (Y, 0)‖ * 1 :=
        mul_le_mul_of_nonneg_left hp (norm_nonneg _)
    _ ≤ max B 0 := by rw [mul_one]; exact hB1.trans (le_max_left _ _)

theorem logProd_of_logOK (hL : LogOK N c₁ L) (hN : N ≠ 0) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ _root_.YMFlow.Mixed.LogProd N j C := by
  have h := fun k i => exists_bound_logProd hL hN k i
  choose B hB0 hB using h
  refine ⟨1 + ∑ k ∈ Finset.range (j + 1), ∑ i ∈ Finset.range (j + 1), B k i, ?_, ?_⟩
  · have : 0 ≤ ∑ k ∈ Finset.range (j + 1), ∑ i ∈ Finset.range (j + 1), B k i :=
      Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun i _ => hB0 k i
    linarith
  intro k _ hkj Xs hXs
  refine ⟨contDiffAt_logProd hL hN Xs, hasFDerivAt_logProd hL hN Xs, fun i hi => ?_⟩
  have h1 : B k i ≤ ∑ k ∈ Finset.range (j + 1), ∑ i ∈ Finset.range (j + 1), B k i := by
    refine le_trans ?_ (Finset.single_le_sum (f := fun k => ∑ i ∈ Finset.range (j + 1), B k i)
      (fun k _ => Finset.sum_nonneg fun i _ => hB0 k i) (Finset.mem_range.2 (by omega : k < j + 1)))
    exact Finset.single_le_sum (f := fun i => B k i) (fun i _ => hB0 k i)
      (Finset.mem_range.2 (by omega : i < j + 1))
  linarith [hB k i Xs hXs]

theorem logProd_of_small (hN : N < 2) (j : ℕ) : _root_.YMFlow.Mixed.LogProd N j 1 := by
  haveI := Lib.SUChart.subsingleton_lie hN
  intro k _ _ Xs _
  refine ⟨contDiffAt_of_subsingleton, ?_, fun i _ => ?_⟩
  · rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    simp [Subsingleton.elim _ (0 : Lie N)]
  · have : iteratedFDeriv ℝ i (_root_.YMFlow.Mixed.logProd Xs) 0 = 0 :=
      ContinuousMultilinearMap.ext fun m => Subsingleton.elim _ _
    rw [this, norm_zero]; exact zero_le_one

/-- The facts on the logarithm used below, and the bounds of `LogProd` for every `j`. -/
theorem logFacts (hS : _root_.YMFlow.Facts.SU.Stmt N) :
    (∃ c₁ : ℝ, absSU (1 : SU N) < c₁ ∧ ∀ V : SU N, absSU V < c₁ → expSU (logSU V) = V) ∧
      ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ _root_.YMFlow.Mixed.LogProd N j C := by
  by_cases hN : 2 ≤ N
  · obtain ⟨-, -, -, -, -, ⟨c₁, hc⟩, -⟩ := hS hN
    obtain ⟨L, hL⟩ := logOK_of_logRadius hc
    have hN0 : N ≠ 0 := by omega
    refine ⟨⟨c₁, ?_, fun V hV => (hc.2.2.1 V hV).2.1⟩, fun j => logProd_of_logOK hL hN0 j⟩
    rw [Lib.Misc.absSU_eq]
    show Lib.Misc.absMat (1 : Lib.SUChart.Mat N) < c₁
    rw [Lib.Misc.absMat_one hN0]; exact hc.1
  · have hN' : N < 2 := by omega
    haveI := Lib.Misc.subsingleton_SU hN'
    exact ⟨⟨absSU (1 : SU N) + 1, by linarith, fun V _ => Subsingleton.elim _ _⟩,
      fun j => ⟨1, one_pos, logProd_of_small hN' j⟩⟩

end YMFlow.M1.Mixed
