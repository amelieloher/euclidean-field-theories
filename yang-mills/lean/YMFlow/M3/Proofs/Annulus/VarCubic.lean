module

public import YMFlow.M3.Proofs.Annulus.VarId
public import YMFlow.Lib.Taylor.Taylor08

/-!
# l.annulus, helper: the varied cubic graphs (B:952, B:988-992)

For the varied line at `b`: `Σ_p xSummand(1, lst b V_x 𝒢_R) = -4∫Σ_c 𝔙_x(lst c G̊^χ_x G̊_R) + O(R⁻¹(log R)³)`.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory
open scoped ContDiff

namespace YMFlow.M3.Proofs.Annulus

variable {N : ℕ} {χ : ℝ → ℝ}

lemma card_perm_fiber : ∀ b c : Fin 3, (univ.filter fun τ : Equiv.Perm (Fin 3) => τ b = c).card = 2 := by
  decide

lemma sum_perm_symm (f : Fin 3 → ℝ) (b : Fin 3) :
    ∑ τ : Equiv.Perm (Fin 3), f (τ.symm b) = 2 * ∑ c, f c := by
  have e1 : ∑ τ : Equiv.Perm (Fin 3), f (τ.symm b) = ∑ τ : Equiv.Perm (Fin 3), f (τ b) :=
    Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin 3))) _ _ fun τ => rfl
  rw [e1, ← sum_fiberwise univ (fun τ : Equiv.Perm (Fin 3) => τ b) (fun τ => f (τ b)), mul_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_congr rfl fun τ hτ => by rw [(mem_filter.1 hτ).2], sum_const, card_perm_fiber, nsmul_eq_mul]
  norm_num

/-- The lines of `𝔄_R` with `G̊^χ_x` at `c`. -/
def linesA (χ : ℝ → ℝ) (X : Lie N) (R : ℝ) (x : Dir → ℝ) (c : Fin 3) : Fin 3 → MatLine N :=
  lst c (fun t => GchiLine χ X t R x) (fun t => Gcirc X t R)

lemma var_pt (hχ : IsCutoff χ) (X : Lie N) (R : ℝ) (b : Fin 3) {x : Dir → ℝ} (hx : x ≠ 0) :
    ∑ τ : Equiv.Perm (Fin 3), Vgraph X x (fun c => LtV b χ X R x (τ c)) =
      2 * ∑ c, Vgraph X x (linesA χ X R x c) := by
  have hO : IsOpen {y : Dir → ℝ | enorm4 x / 2 < enorm4 y} :=
    isOpen_lt continuous_const YMFlow.Lib.Misc.continuous_enorm4
  have hpos : 0 < enorm4 x := lt_of_le_of_ne (YMFlow.Lib.Misc.enorm4_nonneg x)
    (Ne.symm (YMFlow.Lib.Misc.enorm4_ne_zero hx))
  have e : ∀ τ : Equiv.Perm (Fin 3), Vgraph X x (fun c => LtV b χ X R x (τ c)) =
      Vgraph X x (linesA χ X R x (τ.symm b)) := fun τ => by
    refine Vgraph_congr X hO (fun c t i j z hz => ?_) (show enorm4 x / 2 < enorm4 x by linarith)
    have hz' : enorm4 x / 2 ≤ enorm4 z := le_of_lt hz
    simp only [LtV, linesA, lst]
    by_cases hc : τ c = b
    · have hc' : c = τ.symm b := by rw [← hc, Equiv.symm_apply_apply]
      rw [if_pos hc, if_pos hc']
    · have hc' : c ≠ τ.symm b := fun h => hc (by rw [h, Equiv.apply_symm_apply])
      rw [if_neg hc, if_neg hc', bumpX_one hχ hx hz', one_smul]
  rw [sum_congr rfl fun τ _ => e τ, sum_perm_symm (fun c => Vgraph X x (linesA χ X R x c)) b]

/-- **The leading integrals of a varied graph.** -/
theorem var_ident (hLF : M3.LineFrame.Stmt N) (hχ : IsCutoff χ) {c₀ : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c₀ Cj)
    (X : Lie N) (hMo : ∀ δ α, Mo W X δ α 0 = cComp (α 0) (α 1) (α 2) • mvec δ) {R : ℝ} (hR : 32 ≤ R) (b : Fin 3) :
    ∑ q : Fin 3 → LieIdx N, ∑ r : Fin 3 → LieIdx N,
      leadP χ (fun _ _ => 1) W X (FAof (LfV b χ X)) q r (0, 0, 2) R =
      -4 * ∫ x, ∑ c, Vgraph X x (linesA χ X R x c) := by
  rw [leadP_ident hLF hχ W X (BdR.const (fun R _ => isOpen_OA _ _ R) 1) (LfV b χ X) (LtV b χ X)
    (fun i i' c γ ρ => (bdT_FAof_LfV hχ X b i i' c γ ρ).mono le_rfl (Nat.zero_le 1)) hMo hR
    (hpt_var hχ X hR b), ← integral_const_mul]
  refine integral_congr_ae (YMFlow.Lib.Taylor.ae_ne_zero.mono fun x hx => ?_)
  simp only
  rw [var_pt hχ X R b hx]
  ring

theorem var_int (hLF : M3.LineFrame.Stmt N) (hχ : IsCutoff χ) (X : Lie N) {R : ℝ} (hR : 32 ≤ R) :
    Integrable (fun x => ∑ c, Vgraph X x (linesA χ X R x c)) := by
  have h := (leadP_ident_int hLF hχ X (BdR.const (fun R _ => isOpen_OA _ _ R) 1) (LfV 0 χ X) (LtV 0 χ X)
    (fun i i' c γ ρ => (bdT_FAof_LfV hχ X 0 i i' c γ ρ).mono le_rfl (Nat.zero_le 1)) hR
    (hpt_var hχ X hR 0)).const_mul (-1 / 4)
  refine h.congr (YMFlow.Lib.Taylor.ae_ne_zero.mono fun x hx => ?_)
  simp only
  rw [var_pt hχ X R 0 hx]
  ring

/-- **A varied cubic graph** (B:952): for `R ≥ 32`,
`|Σ_p xSummand(1, lst b V_x 𝒢_R) + 4∫Σ_c𝔙_x(lst c G̊^χ_x G̊_R)| ≤ C R⁻¹(log R)³`. -/
theorem cubic_var (hLF : M3.LineFrame.Stmt N) (hχ : IsCutoff χ) {c' : ℝ} {Cj' : ℕ → ℝ} {W0 : LocalTerms N c' Cj'}
    {X : Lie N} {c A : ℝ} (hc : 0 < c) (hW : WgtFacts W0 X c A)
    (hMo : ∀ (δ : D3) (α : Fin 3 → LieIdx N), Mo W0 X δ α 0 = cComp (α 0) (α 1) (α 2) • mvec δ)
    {G : ℝ → TKer N (Link ℤ) (Link ℤ)} {S : ℝ → TKer N (Pt ℤ) (Pt ℤ)} (h : IsFundSol W0 X G S) {FI : FGIns N}
    (hcd : ∀ R j i i' α β, ContDiff ℝ ∞ (FI R j i i' α β)) {Cd : ℕ → ℝ} (hb : InsBd FI Cd)
    (hI : ∀ R, 32 ≤ R → InsAgree χ X FI R) (hA : ∀ R, 32 ≤ R → InsSupp χ X R) (b : Fin 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 32 ≤ R →
      Summable (xSummand W0 X (fun _ => 1) (fun x => lst b (Vk χ X R x) (G R)) 2) →
      |∑' p, xSummand W0 X (fun _ => 1) (fun x => lst b (Vk χ X R x) (G R)) 2 p -
        -4 * ∫ x, ∑ c, Vgraph X x (linesA χ X R x c)| ≤ C * R⁻¹ * Real.log R ^ 3 := by
  obtain ⟨FG, Kg, m, hH, hCom, hFG⟩ := lineHyp_var hχ h hcd hb hI hA b
  obtain ⟨C₁, hC₁0, hC₁⟩ := xGraph_bound hLF hχ hc hW hH hCom
  have hd := fun (q r : Fin 3 → LieIdx N) (k : Fin 3 × Fin 3 × Fin 3) =>
    leadP_var_err (χ := χ) hχ hW hcd hb hFG b q r k
  choose Cf hCf0 hCf using hd
  refine ⟨C₁ + ∑ q, ∑ r, ∑ k, Cf q r k, add_nonneg hC₁0 (sum_nonneg fun q _ => sum_nonneg fun r _ =>
    sum_nonneg fun k _ => hCf0 q r k), fun R hR hs => ?_⟩
  have e1 := hC₁ R hR hs
  rw [← var_ident hLF hχ W0 X hMo hR b]
  have e2 : ∑ q : Fin 3 → LieIdx N, ∑ r : Fin 3 → LieIdx N,
      leadP χ (fun _ _ => 1) W0 X (FAof (LfV b χ X)) q r (0, 0, 2) R =
      ∑ q : Fin 3 → LieIdx N, ∑ r : Fin 3 → LieIdx N, ∑ k : Fin 3 × Fin 3 × Fin 3,
        (if k = (0, 0, 2) then leadP χ (fun _ _ => 1) W0 X (FAof (LfV b χ X)) q r k R else 0) := by
    simp only [sum_ite_eq', mem_univ, if_true]
  rw [e2]
  have e3 : |∑ q : Fin 3 → LieIdx N, ∑ r : Fin 3 → LieIdx N, ∑ k : Fin 3 × Fin 3 × Fin 3,
      leadP χ (fun _ _ => 1) W0 X (FV b χ X FI FG) q r k R -
      ∑ q : Fin 3 → LieIdx N, ∑ r : Fin 3 → LieIdx N, ∑ k : Fin 3 × Fin 3 × Fin 3,
        (if k = (0, 0, 2) then leadP χ (fun _ _ => 1) W0 X (FAof (LfV b χ X)) q r k R else 0)| ≤
      (∑ q, ∑ r, ∑ k, Cf q r k) * R⁻¹ * Real.log R ^ 3 := by
    simp only [← sum_sub_distrib, sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q _ => ?_)
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ => ?_)
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => hCf q r k R hR)
  have := abs_sub_le (∑' p, xSummand W0 X (fun _ => 1) (fun x => lst b (Vk χ X R x) (G R)) 2 p)
    (∑ q : Fin 3 → LieIdx N, ∑ r : Fin 3 → LieIdx N, ∑ k : Fin 3 × Fin 3 × Fin 3,
      leadP χ (fun _ _ => 1) W0 X (FV b χ X FI FG) q r k R) (∑ q : Fin 3 → LieIdx N, ∑ r : Fin 3 → LieIdx N,
        ∑ k : Fin 3 × Fin 3 × Fin 3,
          (if k = (0, 0, 2) then leadP χ (fun _ _ => 1) W0 X (FAof (LfV b χ X)) q r k R else 0))
  linarith

end YMFlow.M3.Proofs.Annulus
