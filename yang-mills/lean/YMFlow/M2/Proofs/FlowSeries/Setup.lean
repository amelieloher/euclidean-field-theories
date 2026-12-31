module

public import YMFlow.M2.Proofs.FlowSeries.Limit2
import YMFlow.Lib.Misc.Misc05
import YMFlow.Lib.OneStep.OneStep01
import YMFlow.Lib.OneStep.OneStep02
import YMFlow.Lib.Resolvent.Resolvent03
import YMFlow.Lib.Misc.Misc14

/-!
# The common constants of l.graphs along the flow (l.flowseries, helper)

From l.km: every `K_m` and every limit `K_∞` is in the class (e.class) with the constants `c₀`, `ν₀`, and
`‖K_m - K_∞‖_{ν₀} ≤ C b^{-m}`. With M1 DerivNorm: for every weight `n` and rate bound `ν₁ > 0` there are
`0 < η ≤ 1` and `0 < ν ≤ min(ν₁, c/2)` such that all these kernels are in the class `(η, ν)` and the forms
`D^lW(1)` of every family of local actions with the constants of the flow are inputs of l.graphs up to the weight `n`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.FlowSeries

open YMFlow Filter Topology
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {q : ℕ}

/-- The facts of l.km used here. -/
theorem km_facts (hKm : KmAll.Stmt N ε K) :
    ∃ c₀ ν₀ Ckm : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < ν₀ ∧ (∀ m, InClass c₀ ν₀ (Kseq K.params m)) ∧
      ∀ Kinf : Kern, IsKinf K.params Kinf → InClass c₀ ν₀ Kinf ∧ Kinf.prime K.params = Kinf ∧
        Kinf.HasMaxwell 1 ∧
        ∀ m, (Kseq K.params m - Kinf).wnorm ν₀ ≤ ENNReal.ofReal (Ckm * ((K.b : ℝ)⁻¹) ^ m) := by
  obtain ⟨-, -, c₀, ν₀, C, hc, hc1, hν, -, hm, -, ⟨G, hG⟩, hinf⟩ := hKm
  refine ⟨c₀, ν₀, C, hc, hc1, hν, fun m => (hm m 0).1.2.1, fun Kinf hK => ?_⟩
  obtain ⟨hB, hp, hr⟩ := hinf Kinf G hK hG
  exact ⟨hB.2.1, hp, hB.2.2.2.2.2.2.1, fun m => (hr m).1⟩

/-- **The constants of l.graphs along the flow.** -/
theorem setup (hKm : KmAll.Stmt N ε K) (hD : DerivNorm.Stmt N) (Fd : PertFlow K q) (n : ℕ) {ν₁ : ℝ}
    (hν₁ : 0 < ν₁) :
    ∃ η ν Ckm : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < ν ∧ ν ≤ ν₁ ∧ ν ≤ Fd.c / 2 ∧
      (∀ m, InClass η ν (Kseq K.params m)) ∧
      (∀ Kinf : Kern, IsKinf K.params Kinf → InClass η ν Kinf ∧
        ∀ m, (Kseq K.params m - Kinf).wnorm ν ≤ ENNReal.ofReal (Ckm * ((K.b : ℝ)⁻¹) ^ m)) ∧
      ∀ W : Fin (q + 1) → LocalAction N Fd.c Fd.Cj, GraphsInput q n η ν (actionForms W) := by
  obtain ⟨c₀, ν₀, Ckm, hc₀, hc₁, hν₀, hm, hinf⟩ := km_facts hKm
  have hc := Lib.Misc.flow_c_pos Fd
  obtain ⟨B, hB0, hB⟩ := Lib.OneStep.forms_bound (q := q) (Cj := Fd.Cj) hD hc n
  set η := min c₀ (1 + B)⁻¹
  set ν := min ν₀ (min ν₁ (Fd.c / 2))
  have hη : 0 < η := lt_min hc₀ (inv_pos.2 (by linarith))
  have hν : 0 < ν := lt_min hν₀ (lt_min hν₁ (by linarith))
  have hην : ν ≤ ν₀ := min_le_left _ _
  refine ⟨η, ν, Ckm, hη, (min_le_left _ _).trans hc₁, hν, (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _), fun m => Lib.Resolvent.inClass_mono (hm m) hη (min_le_left _ _) hην,
    fun Kinf hK => ⟨Lib.Resolvent.inClass_mono (hinf Kinf hK).1 hη (min_le_left _ _) hην,
      fun m => ((@Lib.OneStep.wnorm_mono _ _ _ hην)).trans ((hinf Kinf hK).2.2.2 m)⟩, fun W h hq l hl h1 hn => ?_⟩
  have hl1 : 1 ≤ l := by omega
  have hh : h < q + 1 := by omega
  refine ⟨?_, ?_, ?_⟩
  · rw [Lib.Misc.actionForms_eq W hh hl1]; exact coverForm_symm hD _ l hl1
  · rw [Lib.Misc.actionForms_eq W hh hl1]; exact coverForm_transInv _ l hl1
  · refine (Lib.OneStep.wnorm_mono_Actions _ ((min_le_right _ _).trans (min_le_right _ _))).trans
      ((hB W h l (by omega)).trans (ENNReal.ofReal_le_ofReal ?_))
    have : (1 + B)⁻¹⁻¹ ≤ η⁻¹ := inv_anti₀ hη (min_le_right _ _)
    rw [inv_inv] at this
    linarith

end YMFlow.M2.Proofs.FlowSeries
