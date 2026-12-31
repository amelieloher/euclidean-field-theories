module

public import YMFlow.M1.Defs.Gauge
public import YMFlow.M1.Proofs.Pointwise.Mat
public import YMFlow.Lib.Misc.Misc19
public import YMFlow.Lib.SUChart.SUChart01
import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.Lib.SUChart.SUChart06
import YMFlow.Lib.Taylor.Taylor02
public import YMFlow.Lib.Taylor.Taylor12

@[expose] public section

open scoped Matrix.Norms.Frobenius ContDiff

namespace YMFlow.M1.Pointwise

open YMFlow

variable {N : ℕ}

/-- The clauses of `LogRadius` which are used. -/
def LogOK (N : ℕ) (c₁ : ℝ) (L : Lib.SUChart.Mat N → Lib.SUChart.Mat N) : Prop :=
  0 < c₁ ∧ (∀ᶠ X in nhds (0 : Lib.SUChart.Mat N), L (NormedSpace.exp X) = X) ∧
    ∀ V : SU N, absSU V < c₁ → expSU (logSU V) = V ∧ L (V : Lib.SUChart.Mat N) = (logSU V).mat ∧
      ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) L (V : Lib.SUChart.Mat N)

theorem logOK_of_logRadius {c₁ : ℝ} (h : LogRadius N c₁) : ∃ L, LogOK N c₁ L := by
  obtain ⟨h0, -, h2, -, L, h1, -, h3⟩ := h
  exact ⟨L, h0, h1, fun V hV => ⟨(h2 V hV).2.1, (h3 V hV).2.1, (h3 V hV).2.2⟩⟩

/-- The logarithm of `exp(c + y) exp(-c)`, a smooth function of `(c, y)` near `y = 0`. -/
noncomputable def Psi (N : ℕ) (L : Lib.SUChart.Mat N → Lib.SUChart.Mat N) (p : Lie N × Lie N) : Lie N :=
  Lib.SUChart.skewL N (L (Lib.Taylor.psiArg N p))

/-- The open set where `exp(c + y) exp(-c)` is within `c₁` of the identity. -/
def Wtr (N : ℕ) (c₁ : ℝ) : Set (Lie N × Lie N) := {p | Lib.Misc.absMat (Lib.Taylor.psiArg N p) < c₁}

theorem isOpen_Wtr {c₁ : ℝ} : IsOpen (Wtr N c₁) :=
  isOpen_lt (Lib.Misc.continuous_absMat.comp (Lib.Taylor.contDiff_psiArg (n := 0)).continuous) continuous_const

theorem Vm_eq (p : Lie N × Lie N) :
    ((expSU (p.1 + p.2) * expSU (-p.1) : SU N) : Lib.SUChart.Mat N) = Lib.Taylor.psiArg N p := rfl

variable {c₁ : ℝ} {L : Lib.SUChart.Mat N → Lib.SUChart.Mat N}

theorem mem_Wtr_zero (hL : LogOK N c₁ L) (hN : N ≠ 0) (c : Lie N) : (c, (0 : Lie N)) ∈ Wtr N c₁ := by
  show Lib.Misc.absMat (Lib.Taylor.psiArg N (c, 0)) < c₁
  rw [Lib.Taylor.psiArg_zero_right, Lib.Misc.absMat_one hN]
  exact hL.1

theorem Psi_eq (hL : LogOK N c₁ L) {p : Lie N × Lie N} (hp : p ∈ Wtr N c₁) :
    Psi N L p = logSU (expSU (p.1 + p.2) * expSU (-p.1)) := by
  have hV : absSU (expSU (p.1 + p.2) * expSU (-p.1)) < c₁ := by
    rw [Lib.Misc.absSU_eq, Vm_eq]; exact hp
  have := (hL.2.2 _ hV).2.1
  rw [Vm_eq] at this
  rw [Psi, this]
  exact Lib.SUChart.skewL_matL _

theorem expSU_Psi (hL : LogOK N c₁ L) {p : Lie N × Lie N} (hp : p ∈ Wtr N c₁) :
    expSU (Psi N L p) * expSU p.1 = expSU (p.1 + p.2) := by
  have hV : absSU (expSU (p.1 + p.2) * expSU (-p.1)) < c₁ := by
    rw [Lib.Misc.absSU_eq, Vm_eq]; exact hp
  rw [Psi_eq hL hp, (hL.2.2 _ hV).1, mul_assoc, Lib.SUChart.expSU_neg_mul, mul_one]

theorem contDiffOn_Psi (hL : LogOK N c₁ L) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Psi N L) (Wtr N c₁) := by
  intro p hp
  have hV : absSU (expSU (p.1 + p.2) * expSU (-p.1)) < c₁ := by
    rw [Lib.Misc.absSU_eq, Vm_eq]; exact hp
  have h1 := (hL.2.2 _ hV).2.2
  rw [Vm_eq] at h1
  refine ContDiffAt.contDiffWithinAt ?_
  exact (Lib.SUChart.skewL N).contDiff.contDiffAt.comp p (h1.comp p (Lib.Taylor.contDiff_psiArg.contDiffAt (x := p)))

theorem Psi_zero (hL : LogOK N c₁ L) (hN : N ≠ 0) (c : Lie N) : Psi N L (c, 0) = 0 := by
  have h := Psi_eq hL (mem_Wtr_zero hL hN c)
  have e : expSU (c + 0) * expSU (-c) = 1 := by
    rw [add_zero]
    exact Lib.SUChart.expSU_mul_neg c
  simp only at h
  rw [h, e]
  have h1 : absSU (1 : SU N) < c₁ := by
    rw [Lib.Misc.absSU_eq]
    show Lib.Misc.absMat (1 : Lib.SUChart.Mat N) < c₁
    rw [Lib.Misc.absMat_one hN]; exact hL.1
  have h2 := (hL.2.2 1 h1).1
  have h3 := (hL.2.2 1 h1).2.1
  have h5 : (logSU (1 : SU N)).mat = 0 := by
    have : L (NormedSpace.exp (0 : Lib.SUChart.Mat N)) = 0 := hL.2.1.self_of_nhds
    rw [NormedSpace.exp_zero] at this
    rw [← h3]
    exact this
  exact Lib.SUChart.lie_ext h5

theorem exists_bound_Psi (hL : LogOK N c₁ L) (hN : N ≠ 0) (i : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ c : Lie N, ‖c‖ ≤ 1 →
      ‖iteratedFDeriv ℝ i (fun y => Psi N L (c, y)) 0‖ ≤ B := by
  have hK : IsCompact ((fun c : Lie N => (c, (0 : Lie N))) '' Metric.closedBall (0 : Lie N) 1) :=
    (isCompact_closedBall _ _).image (continuous_id.prodMk continuous_const)
  have hSW : ((fun c : Lie N => (c, (0 : Lie N))) '' Metric.closedBall (0 : Lie N) 1) ⊆
      Wtr N c₁ := by
    rintro _ ⟨c, -, rfl⟩
    exact mem_Wtr_zero hL hN c
  have hcont : ContinuousOn (iteratedFDeriv ℝ i (Psi N L)) (Wtr N c₁) := by
    have h := (contDiffOn_Psi hL).continuousOn_iteratedFDerivWithin (m := i)
      (by exact_mod_cast le_top) isOpen_Wtr.uniqueDiffOn
    exact h.congr (iteratedFDerivWithin_of_isOpen i isOpen_Wtr).symm
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hcont.mono hSW)
  refine ⟨max B 0, le_max_right _ _, fun c hc => ?_⟩
  have hcK : c ∈ Metric.closedBall (0 : Lie N) 1 := by simpa using hc
  have hB1 := hB _ ⟨c, hcK, rfl⟩
  rw [Lib.Taylor.iteratedFDeriv_slice_Mixed (Psi N L) isOpen_Wtr (contDiffOn_Psi hL) c (mem_Wtr_zero hL hN c)
      (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hp : ∏ _l : Fin i, ‖ContinuousLinearMap.inr ℝ (Lie N) (Lie N)‖ ≤ 1 :=
    Finset.prod_le_one (fun _ _ => ContinuousLinearMap.opNorm_nonneg _)
      (fun _ _ => ContinuousLinearMap.norm_inr_le_one ℝ _ _)
  calc _ ≤ ‖iteratedFDeriv ℝ i (Psi N L) (c, 0)‖ * 1 :=
        mul_le_mul_of_nonneg_left hp (norm_nonneg _)
    _ ≤ max B 0 := by rw [mul_one]; exact hB1.trans (le_max_left _ _)

end YMFlow.M1.Pointwise
