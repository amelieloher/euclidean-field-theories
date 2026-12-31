module

public import YMFlow.M3.Proofs.Annulus.Bump
public import YMFlow.M3.Proofs.Annulus.MainLines

/-!
# l.annulus, helper: the leading integrals of the main cubic graph (B:988-992)

For the continuum lines `G̊_R` (`LfM`) and the weight `ψ = -2χ^{⟨1⟩}`:
`Σ_{q,r} leadP(0,0,2) = -12 ∫ ψ_R(x)𝔙_x(G̊_R, G̊_R, G̊_R) dx`. The lines are made smooth near `0` by `bumpX`
(`LtM`), which changes nothing near `x` (`|x| ≥ R` on the support of `ψ`).
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory
open scoped ContDiff

namespace YMFlow.M3.Proofs.Annulus

variable {N : ℕ} {χ : ℝ → ℝ}

/-- The continuum lines `G̊_R` of the main graph. -/
def LfM (X : Lie N) : ℝ → (Dir → ℝ) → Fin 3 → MatLine N := fun R _ _ t i j y => Gcirc X t R i j y

/-- The lines `G̊_R` made smooth near `0` (for the point `x`). -/
def LtM (χ : ℝ → ℝ) (X : Lie N) : ℝ → (Dir → ℝ) → Fin 3 → MatLine N :=
  fun R x _ t i j y => bumpX χ x y • Gcirc X t R i j y

lemma cd_LtM (hχ : IsCutoff χ) (X : Lie N) {R : ℝ} (hR : R ≠ 0) (x : Dir → ℝ) (c : Fin 3) (i i' : Dir)
    (α β : LieIdx N) : ContDiff ℝ ∞ (fun z : ℝ × (Dir → ℝ) => LtM χ X R x c z.1 i i' z.2 α β) := by
  have h := cd_bump_line hχ x (M := fun t y => Gcirc X t R i i' y α β) fun t y hy =>
    (sm_Gcirc X hR i i' (p := ((t, 0, y) : P3)) hy α β).comp (t, y)
      (f := fun z : ℝ × (Dir → ℝ) => ((z.1, 0, z.2) : P3)) (by fun_prop)
  have e : (fun z : ℝ × (Dir → ℝ) => LtM χ X R x c z.1 i i' z.2 α β) =
      fun z => bumpX χ x z.2 * Gcirc X z.1 R i i' z.2 α β := by
    funext z; simp [LtM]
  rw [e]; exact h

lemma bdT_FAof_LfM (X : Lie N) (i i' : Dir) (b : Fin 3) (γ ρ : LieIdx N) :
    BdT OL (-2) 1 (fun R w => FAof (LfM X) i i' b R w γ ρ) := fun n =>
  ((bdR_Gcirc X i i' n γ ρ).mono le_rfl (Nat.zero_le 1)).congr fun _ _ _ _ => rfl

lemma leg_far {R : ℝ} {x : Dir → ℝ} (hx : R ≤ enorm4 x) {U U' : Fin 3 → Dir → ℝ} (hU : ‖U‖ < R / 2048)
    (hU' : ‖U'‖ < R / 2048) (b : Fin 3) : enorm4 x / 2 ≤ enorm4 (x + U b - U' b) := by
  have e : x = (x + U b - U' b) + (U' b - U b) := by abel
  have h1 := YMFlow.Lib.Taylor.enorm4_add_le (x + U b - U' b) (U' b - U b)
  rw [← e] at h1
  have h2 := YMFlow.Lib.Poly.enorm4_le (U' b - U b)
  have h3 : ‖U' b - U b‖ ≤ ‖U'‖ + ‖U‖ := (norm_sub_le _ _).trans (add_le_add (norm_le_pi_norm U' b)
    (norm_le_pi_norm U b))
  linarith [norm_nonneg U, norm_nonneg U']

lemma gL_LfM_LtM (hχ : IsCutoff χ) (X : Lie N) {R : ℝ} {x : Dir → ℝ} (hx0 : x ≠ 0) (hx : R ≤ enorm4 x)
    {U U' : Fin 3 → Dir → ℝ} (hU : ‖U‖ < R / 2048) (hU' : ‖U'‖ < R / 2048) (δ : D3 × D3) (q r : Fin 3 → LieIdx N) :
    gL X (Fd (FAof (LfM X)) δ) q r R (x, U, U') = gL X (Fd (FAof (LtM χ X)) δ) q r R (x, U, U') := by
  unfold gL
  refine prod_congr rfl fun b _ => sum_congr rfl fun γ _ => ?_
  congr 1
  show FAof (LfM X) (dirs δ.1 b) (dirs δ.2 b) b R (legMap b (x, U, U')) γ (r b) =
    FAof (LtM χ X) (dirs δ.1 b) (dirs δ.2 b) b R (legMap b (x, U, U')) γ (r b)
  unfold FAof
  congr 1
  funext t
  simp only [LfM, LtM, legMap_apply]
  rw [bumpX_one hχ hx0 (leg_far hx hU hU' b), one_smul]

lemma hpt_main (hχ : IsCutoff χ) (X : Lie N) {R : ℝ} (hR : 32 ≤ R) (x : Dir → ℝ) :
    (∀ c i i' α β, ContDiff ℝ ∞ (fun z : ℝ × (Dir → ℝ) => LtM χ X R x c z.1 i i' z.2 α β)) ∧
      ∃ ε > 0, ∀ q r δ (U U' : Fin 3 → Dir → ℝ), ‖U‖ < ε → ‖U'‖ < ε →
        gF χ (psi1 χ) X (Fd (FAof (LfM X)) δ) q r 2 R (x, U, U') =
          psi1 χ R x * gL X (Fd (FAof (LtM χ X)) δ) q r R (x, U, U') 2 := by
  have hR0 : 0 < R := by linarith
  refine ⟨fun c i i' α β => cd_LtM hχ X hR0.ne' x c i i' α β, ?_⟩
  by_cases h : psi1 χ R x = 0
  · refine ⟨1, one_pos, fun q r δ U U' _ _ => ?_⟩
    show cutF χ R (x, U, U') * psi1 χ R x * gL X (Fd (FAof (LfM X)) δ) q r R (x, U, U') 2 = _
    rw [h]; ring
  have hc : chiBr χ R 1 x ≠ 0 := fun h' => h (by simp [psi1, h'])
  obtain ⟨hx1, hx2⟩ := chiBr_supp hχ hR0 hc
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [YMFlow.Lib.Misc.enorm4_zero] at hx1
    linarith
  refine ⟨R / 2048, by positivity, fun q r δ U U' hU hU' => ?_⟩
  show cutF χ R (x, U, U') * psi1 χ R x * gL X (Fd (FAof (LfM X)) δ) q r R (x, U, U') 2 = _
  rw [cutF_one hχ hR0 (p := (x, U, U')) (by show R / 4 ≤ enorm4 x; linarith)
    (by show enorm4 x ≤ 4 * R; linarith) hU.le hU'.le, one_mul, gL_LfM_LtM hχ X hx0 hx1 hU hU']

/-- The integrand of the identification of the main graph, point by point. -/
lemma main_pt (hχ : IsCutoff χ) (X : Lie N) {R : ℝ} (hR : 32 ≤ R) (x : Dir → ℝ) :
    -2 * psi1 χ R x * ∑ τ : Equiv.Perm (Fin 3), Vgraph X x (fun b => LtM χ X R x (τ b)) =
      -12 * (psi1 χ R x * Vgraph X x ![fun t => Gcirc X t R, fun t => Gcirc X t R, fun t => Gcirc X t R]) := by
  have e6 : ∑ τ : Equiv.Perm (Fin 3), Vgraph X x (fun b => LtM χ X R x (τ b)) = 6 * Vgraph X x (fun _ => LtM χ X R x 0) := by
    have hc : ∀ τ : Equiv.Perm (Fin 3), (Vgraph X x fun b => LtM χ X R x (τ b)) =
        Vgraph X x (fun _ => LtM χ X R x 0) := fun τ => rfl
    rw [Finset.sum_congr rfl fun τ _ => hc τ, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, nsmul_eq_mul]
    norm_num
  rw [e6]
  by_cases h : psi1 χ R x = 0
  · simp [h]
  have hR0 : 0 < R := by linarith
  have hc : chiBr χ R 1 x ≠ 0 := fun h' => h (by simp [psi1, h'])
  obtain ⟨hx1, -⟩ := chiBr_supp hχ hR0 hc
  have hpos : 0 < enorm4 x := by linarith
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [YMFlow.Lib.Misc.enorm4_zero] at hpos
    exact lt_irrefl _ hpos
  have hO : IsOpen {y : Dir → ℝ | enorm4 x / 2 < enorm4 y} := isOpen_lt continuous_const YMFlow.Lib.Misc.continuous_enorm4
  have hV : Vgraph X x (fun _ => LtM χ X R x 0) =
      Vgraph X x ![fun t => Gcirc X t R, fun t => Gcirc X t R, fun t => Gcirc X t R] := by
    refine Vgraph_congr X hO (fun b t i j z hz => ?_) (show enorm4 x / 2 < enorm4 x by linarith)
    have hz' : enorm4 x / 2 ≤ enorm4 z := le_of_lt hz
    fin_cases b <;> simp [LtM, bumpX_one hχ hx0 hz']
  rw [hV]
  ring

/-- **The leading integrals of the main cubic graph.** -/
theorem main_ident (hLF : M3.LineFrame.Stmt N) (hχ : IsCutoff χ) {c₀ : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c₀ Cj)
    (X : Lie N) (hMo : ∀ δ α, Mo W X δ α 0 = cComp (α 0) (α 1) (α 2) • mvec δ) {R : ℝ} (hR : 32 ≤ R) :
    ∑ q : Fin 3 → LieIdx N, ∑ r : Fin 3 → LieIdx N, leadP χ (psi1 χ) W X (FAof (LfM X)) q r (0, 0, 2) R =
      -12 * ∫ x, psi1 χ R x * Vgraph X x ![fun t => Gcirc X t R, fun t => Gcirc X t R, fun t => Gcirc X t R] := by
  rw [leadP_ident hLF hχ W X (bdR_psi1 hχ) (LfM X) (LtM χ X) (fun i i' b γ ρ => bdT_FAof_LfM X i i' b γ ρ) hMo hR
    (hpt_main hχ X hR), ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => main_pt hχ X hR x)

/-- The integrand of the main graph is integrable. -/
theorem main_int (hLF : M3.LineFrame.Stmt N) (hχ : IsCutoff χ) (X : Lie N) {R : ℝ} (hR : 32 ≤ R) :
    Integrable (fun x => psi1 χ R x *
      Vgraph X x ![fun t => Gcirc X t R, fun t => Gcirc X t R, fun t => Gcirc X t R]) := by
  have h := (leadP_ident_int hLF hχ X (bdR_psi1 hχ) (LfM X) (LtM χ X) (fun i i' b γ ρ => bdT_FAof_LfM X i i' b γ ρ)
    hR (hpt_main hχ X hR)).const_mul (-1 / 12)
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only
  rw [main_pt hχ X hR x]
  ring

end YMFlow.M3.Proofs.Annulus
