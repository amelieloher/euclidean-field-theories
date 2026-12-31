module

public import YMFlow.M2.Proofs.PertStep.StepF
import YMFlow.Lib.Misc.Misc14
import YMFlow.Lib.Misc.Misc18
import YMFlow.Lib.OneStep.OneStep01
import YMFlow.Lib.OneStep.OneStep02
import YMFlow.Lib.OneStep.OneStep07
import YMFlow.Lib.Resolvent.Resolvent06

/-!
# x.pertstep, helper: Step 2 (`PartStep`)

The inputs `G_{h,l} = D^lW_h(1)` satisfy the hypotheses of l.graphs (i) with a small `η` and the rate
`ν₀ = min(c/2, ν_K)` (symmetric by x.gaugeobs, translation invariant, finite norm by M1 DerivNorm (1)); so the
forms `G'_{h,l}` of weight `1, …, 2q+1` have a finite norm at a rate `ν'`, and `G'_{0,2} = K_{m+1} ⊗ ⟨,⟩` has
`‖G'_{0,2}‖_ν ≤ ‖K_{m+1}‖_{ν_K}` (l.km). With their invariances (l.output) they are as l.actions asks for. The
numbers `a_h = π(G'_{h,2})` exist by l.quadratic. The local actions `W'_h` of `StepF`, with a common rate
`min(c_K, c'_h)` and common constants, give (e.change), hence (iii) (Step 1), and (ii) at the level `m+1`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.PertStep

open YMFlow

variable {N : ℕ} {ε : ℝ}

theorem le_sum_toReal {q : ℕ} {ν : ℝ} (G : ℕ → (l : ℕ) → Form N l) {h l : ℕ} (hh : h < q + 1)
    (hl : l < 2 * q + 4) : ((G h l).wnorm ν).toReal ≤
      ∑ h ∈ Finset.range (q + 1), ∑ l ∈ Finset.range (2 * q + 4), ((G h l).wnorm ν).toReal := by
  refine le_trans ?_ (Finset.single_le_sum
    (f := fun h => ∑ l ∈ Finset.range (2 * q + 4), ((G h l).wnorm ν).toReal)
    (fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_range.2 hh))
  exact Finset.single_le_sum (f := fun l => ((G h l).wnorm ν).toReal)
    (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_range.2 hl)

/-- The inputs satisfy the hypotheses of l.graphs (i). -/
theorem inputs (hD : DerivNorm.Stmt N) (hPL : GaugeDiff.PartLocal N) {cK νK : ℝ} (hcK : 0 < cK)
    (hcK1 : cK ≤ 1) (hνK : 0 < νK) {Kq : Kern} (hcl : InClass cK νK Kq) {q : ℕ} {c : ℝ} {Cj : ℕ → ℝ}
    (W : Fin (q + 1) → LocalAction N c Cj) :
    ∃ η ν₀ : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < ν₀ ∧ InClass η ν₀ Kq ∧
      GraphsInput q (2 * q + 1) η ν₀ (actionForms W) := by
  have hc := (W 0).c_pos
  have hν₀ : 0 < min (c / 2) νK := lt_min (by linarith) hνK
  set ν₀ := min (c / 2) νK
  set M : ℝ := ∑ h ∈ Finset.range (q + 1), ∑ l ∈ Finset.range (2 * q + 4),
    ((actionForms W h l).wnorm ν₀).toReal with hMdef
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hη : 0 < min cK (1 / (1 + M)) := lt_min hcK (by positivity)
  set η := min cK (1 / (1 + M))
  have hηinv : 1 + M ≤ η⁻¹ := by
    rw [le_inv_comm₀ (by positivity) hη, ← one_div]
    exact min_le_right _ _
  refine ⟨η, ν₀, hη, (min_le_left _ _).trans hcK1, hν₀,
    Lib.Misc.inClass_mono hcl (min_le_left _ _) hη (min_le_right _ _),
    fun h hh l hl h1 hn => ⟨Lib.Misc.actionForms_symm hPL W h l, Lib.OneStep.actionForms_transInv W h l, ?_⟩⟩
  have hfin : (actionForms W h l).wnorm ν₀ ≠ ⊤ := by
    rw [Lib.Misc.actionForms_eq W (show h < q + 1 by omega) (show 1 ≤ l by omega)]
    exact ne_top_of_le_ne_top (Lib.OneStep.wnorm_cover_ne_top hD (W ⟨h, by omega⟩).toLocalTerms l (by omega))
      (Lib.OneStep.wnorm_mono_Actions _ (min_le_left _ _))
  rw [← ENNReal.ofReal_toReal hfin]
  refine ENNReal.ofReal_le_ofReal ?_
  have := le_sum_toReal (ν := ν₀) (actionForms W) (show h < q + 1 by omega)
    (show l < 2 * q + 4 by omega)
  linarith

theorem gprime_zero_two (K : Construction N ε) (H : HaarChart N) (q : ℕ) (Kq : Kern)
    (G : ℕ → (l : ℕ) → Form N l) :
    GprimeZ K H q Kq G 0 2 = CKern.toForm (primeCoord (Kq.prime K.params) 2) := by
  unfold GprimeZ
  rw [if_neg (by norm_num), if_pos ⟨rfl, le_rfl⟩]

theorem formKern_prime (hN : 2 ≤ N) (Kp : Kern) :
    M2.QuadForm.formKern (CKern.toForm (primeCoord (N := N) Kp 2)) = Kp := by
  unfold M2.QuadForm.formKern
  have : (fun e e' (X Y : Lie N) => CKern.toForm (primeCoord (N := N) Kp 2) ![e, e'] ![X, Y]) =
      fun e e' X Y => Kp e e' * inner ℝ X Y := by
    funext e e' X Y
    rw [Lib.OneStep.toForm_prime_apply]
    rfl
  rw [this]
  exact Lib.Resolvent.scalarPart_inner hN Kp

/-- The forms `G'_{h,l}` are as l.actions asks for, at some rate `ν₁`. -/
theorem gp_good {K : Construction N ε} (hO : Output.Stmt N ε K) (hGB : GraphsBound.Stmt N ε K)
    (H : HaarChart N) {q : ℕ} {c : ℝ} {Cj : ℕ → ℝ} (W : Fin (q + 1) → LocalAction N c Cj)
    (hSD : ∃ C : ℝ, SecondDerivBounds (W 0).toLocalTerms C) {Kq : Kern} (hk : (W 0).kernel = Kq)
    {η ν₀ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hν₀ : 0 < ν₀) (hcl : InClass η ν₀ Kq)
    (hin : GraphsInput q (2 * q + 1) η ν₀ (actionForms W)) {cK νK : ℝ} (hνK : 0 < νK)
    (hcl1 : InClass cK νK (Kq.prime K.params)) :
    ∃ ν₁ : ℝ, 0 < ν₁ ∧ ∀ h ≤ q, ∀ l, 2 ≤ l → l + 2 * h ≤ 2 * q + 3 →
      GoodF ν₁ (GprimeZ K H q Kq (actionForms W) h l) := by
  obtain ⟨ν', C', hν', hB, -⟩ := hGB.2 (2 * q + 1) η ν₀ hη hη1 hν₀
  have hBd := (hB H q Kq (actionForms W) hcl hin).2
  refine ⟨min ν' νK, lt_min hν' hνK, fun h hq l hl hw => ?_⟩
  have hI := (hO.2.1 q c Cj W hSD H).1
  have hII := hO.2.2 q c Cj W hSD H h l (by omega)
  rw [hk] at hI hII
  refine ⟨hII.1.2.1 l (by omega) le_rfl, (hI h l).1, (hI h l).2.1, (hI h l).2.2, ?_⟩
  by_cases h0 : h = 0 ∧ l = 2
  · obtain ⟨rfl, rfl⟩ := h0
    rw [gprime_zero_two]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((Lib.OneStep.wnorm_toForm_prime_le _ (lt_min hν' hνK).le).trans
        (((@Lib.OneStep.wnorm_mono _ _ _ (min_le_right _ _))).trans hcl1.wnorm_le))
  · exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((Lib.OneStep.wnorm_mono_Actions _ (min_le_left _ _)).trans (hBd h l (by omega) (by omega) (by omega)))

/-- The numbers `a_h = π(G'_{h,2})` (l.quadratic). -/
theorem gp_maxwell (hQ : M2.QuadForm.Stmt N) {q : ℕ} {ν₁ : ℝ} (hν₁ : 0 < ν₁)
    {Gp : ℕ → (l : ℕ) → Form N l}
    (hgood : ∀ h ≤ q, ∀ l, 2 ≤ l → l + 2 * h ≤ 2 * q + 3 → GoodF ν₁ (Gp h l))
    (hv : ∀ h, (Gp h 2).VanishesOnGrad) :
    ∃ a : ℕ → ℝ, ∀ h, 1 ≤ h → h ≤ q → (M2.QuadForm.formKern (Gp h 2)).HasMaxwell (a h) := by
  have hex : ∀ h, 1 ≤ h → h ≤ q → ∃ π, (M2.QuadForm.formKern (Gp h 2)).HasMaxwell π := by
    intro h _ hq
    obtain ⟨C, -, hC⟩ := hQ.1
    obtain ⟨Cν, -, hCν⟩ := hQ.2.1 ν₁ hν₁
    obtain ⟨s, t, sy, cj, w⟩ := hgood h hq 2 le_rfl (by omega)
    have h4 : M2.QuadForm.formNorm4 (Gp h 2) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top w) (hCν _)
    exact (hC _ s (hv h) t sy cj h4).2.1
  refine ⟨fun h => if hh : 1 ≤ h ∧ h ≤ q then (hex h hh.1 hh.2).choose else 0, fun h h1 hq => ?_⟩
  dsimp only
  rw [dif_pos ⟨h1, hq⟩]
  exact (hex h h1 hq).choose_spec

end YMFlow.M2.Proofs.PertStep
