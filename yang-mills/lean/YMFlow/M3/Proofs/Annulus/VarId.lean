module

public import YMFlow.M3.Proofs.Annulus.VarHyp
public import YMFlow.M3.Proofs.Annulus.CubicMain

/-!
# l.annulus, helper: the continuum lines of the varied graphs (B:952)

The continuum data `LfV` (`G̊^χ_x` at `b`, `G̊_R` elsewhere), their smooth versions `LtV` (`G̊_R` cut near `0` by
`bumpX`), the bounds for `leadP_sub`, and the local agreement `hpt_var` asked by `leadP_ident` (weight `1`).
-/

@[expose] public section

noncomputable section

open Finset
open scoped ContDiff

namespace YMFlow.M3.Proofs.Annulus

variable {N : ℕ} {χ : ℝ → ℝ}

/-- The continuum lines of the varied graph. -/
def LfV (b : Fin 3) (χ : ℝ → ℝ) (X : Lie N) : ℝ → (Dir → ℝ) → Fin 3 → MatLine N :=
  fun R x c t i j y => lst b (GchiLine χ X t R x i j y) (Gcirc X t R i j y) c

/-- The continuum lines of the varied graph, smooth near `0`. -/
def LtV (b : Fin 3) (χ : ℝ → ℝ) (X : Lie N) : ℝ → (Dir → ℝ) → Fin 3 → MatLine N :=
  fun R x c t i j y => lst b (GchiLine χ X t R x i j y) (bumpX χ x y • Gcirc X t R i j y) c

lemma GchiCirc_small (hχ : IsCutoff χ) (X : Lie N) {R : ℝ} (hR : 0 < R) (t : ℝ) (i j : Dir) {y : Dir → ℝ}
    (hy : enorm4 y < R ∨ 2 * R < enorm4 y) : GchiCirc χ X t R i j y = 0 := by
  have h : chiBr χ R 1 y = 0 := by
    by_contra h0
    obtain ⟨h1, h2⟩ := chiBr_supp hχ hR h0
    rcases hy with hy | hy <;> linarith
  simp [GchiCirc, h]

lemma GchiLine_small (hχ : IsCutoff χ) (X : Lie N) {R : ℝ} (hR : 0 < R) (t : ℝ) {x : Dir → ℝ} (i j : Dir)
    {y : Dir → ℝ} (hy : (enorm4 x < R ∧ enorm4 y < R) ∨ (2 * R < enorm4 x ∧ 2 * R < enorm4 y)) :
    GchiLine χ X t R x i j y = 0 := by
  unfold GchiLine
  rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [GchiCirc_small hχ X hR t i j (Or.inl h2), chiR_in hχ hR h1, chiR_in hχ hR h2]; simp
  · rw [GchiCirc_small hχ X hR t i j (Or.inr h2), chiR_out hχ hR h1, chiR_out hχ hR h2]; simp

lemma cd_GchiCirc (hχ : IsCutoff χ) (X : Lie N) {R : ℝ} (hR : 0 < R) (i j : Dir) (α β : LieIdx N) :
    ContDiff ℝ ∞ (fun z : ℝ × (Dir → ℝ) => GchiCirc χ X z.1 R i j z.2 α β) := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  by_cases hz : z.2 = 0
  · have hev : (fun z : ℝ × (Dir → ℝ) => GchiCirc χ X z.1 R i j z.2 α β) =ᶠ[nhds z] fun _ => 0 := by
      have ho : IsOpen {w : ℝ × (Dir → ℝ) | enorm4 w.2 < R} :=
        isOpen_lt (YMFlow.Lib.Misc.continuous_enorm4.comp continuous_snd) continuous_const
      have hm : z ∈ {w : ℝ × (Dir → ℝ) | enorm4 w.2 < R} := by
        show enorm4 z.2 < R; rw [hz, YMFlow.Lib.Misc.enorm4_zero]; exact hR
      filter_upwards [ho.mem_nhds hm] with w hw
      rw [GchiCirc_small hχ X hR w.1 i j (Or.inl hw)]; rfl
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · exact (sm_GchiCirc hχ.1 X R i j (p := ((z.1, 0, z.2) : P3)) hz α β).comp z
      (f := fun z : ℝ × (Dir → ℝ) => ((z.1, 0, z.2) : P3)) (by fun_prop)

lemma cd_GchiLine (hχ : IsCutoff χ) (X : Lie N) {R : ℝ} (hR : 0 < R) (x : Dir → ℝ) (i j : Dir) (α β : LieIdx N) :
    ContDiff ℝ ∞ (fun z : ℝ × (Dir → ℝ) => GchiLine χ X z.1 R x i j z.2 α β) := by
  have e : (fun z : ℝ × (Dir → ℝ) => GchiLine χ X z.1 R x i j z.2 α β) = fun z =>
      GchiCirc χ X z.1 R i j z.2 α β + (chiR χ R x - chiR χ R z.2) * Gdot X z.1 i j z.2 α β := by
    funext z; simp [GchiLine]
  rw [e]
  refine (cd_GchiCirc hχ X hR i j α β).add (contDiff_const.sub ((cd_chiR hχ.1 R).comp contDiff_snd) |>.mul ?_)
  exact contDiff_iff_contDiffAt.2 fun z => (sm_Gdot X i j ((z.1, 0, z.2) : P3) α β).comp z
    (f := fun z : ℝ × (Dir → ℝ) => ((z.1, 0, z.2) : P3)) (by fun_prop)

lemma cd_LtV (hχ : IsCutoff χ) (X : Lie N) {R : ℝ} (hR : 0 < R) (b : Fin 3) (x : Dir → ℝ) (c : Fin 3) (i i' : Dir)
    (α β : LieIdx N) : ContDiff ℝ ∞ (fun z : ℝ × (Dir → ℝ) => LtV b χ X R x c z.1 i i' z.2 α β) := by
  by_cases hc : c = b
  · simp only [LtV, hc, lst_self]; exact cd_GchiLine hχ X hR x i i' α β
  · simp only [LtV, lst_ne hc]; exact cd_LtM hχ X hR.ne' x c i i' α β

/-! ## The bounds for the replacement by continuum lines -/

lemma bdT_FAof_LfV (hχ : IsCutoff χ) (X : Lie N) (b : Fin 3) (i i' : Dir) (c : Fin 3) (γ ρ : LieIdx N) :
    BdT OL (-2) 0 (fun R w => FAof (LfV b χ X) i i' c R w γ ρ) := by
  by_cases hc : c = b
  · exact fun n => (bdR_GchiLine hχ X i i' n γ ρ).congr fun R _ w _ => by
      simp only [FAof, LfV, hc, lst_self, Lib.Ward.tT_apply]
  · exact (bdT_FAof_LfM0 X i i' c γ ρ).congr fun R _ w _ => by simp only [FAof, LfV, LfM, lst_ne hc]

lemma bdT_FV_sub (X : Lie N) {FI : FGIns N} (hcd : ∀ R j i i' α β, ContDiff ℝ ∞ (FI R j i i' α β))
    {Cd : ℕ → ℝ} (hb : InsBd FI Cd) {FG : FGRem N}
    (hFG : ∀ (j : Fin 3) i i' α β, IsFundSolBound (-4) j (FG j i i' α β)) (b : Fin 3) (i i' : Dir) (c : Fin 3)
    (γ ρ : LieIdx N) :
    BdT OL (-4) 1 (fun R w => FV b χ X FI FG i i' c R w γ ρ - FAof (LfV b χ X) i i' c R w γ ρ) := by
  by_cases hc : c = b
  · exact fun n => ((bdR_FI hcd hb i i' n γ ρ).mono le_rfl (Nat.zero_le 1)).congr fun R _ w _ => by
      simp only [FV, FVd, FAof, LfV, hc, lst_self, Lib.Ward.T3.sub_apply, Lib.Ward.T3.mk_apply, Lib.Ward.tT_apply]
      ring
  · exact (bdT_FG_sub X hFG i i' c γ ρ).congr fun R _ w _ => by simp only [FV, FAof, LfV, LfM, lst_ne hc]

/-- **The leading integrals of a varied graph**: small off `k = (0,0,2)`, continuum data at `k = (0,0,2)`. -/
lemma leadP_var_err (hχ : IsCutoff χ) {c₀ : ℝ} {Cj : ℕ → ℝ} {W : LocalTerms N c₀ Cj} {X : Lie N} {c A : ℝ}
    (hW : WgtFacts W X c A) {FI : FGIns N} (hcd : ∀ R j i i' α β, ContDiff ℝ ∞ (FI R j i i' α β))
    {Cd : ℕ → ℝ} (hb : InsBd FI Cd) {FG : FGRem N}
    (hFG : ∀ (j : Fin 3) i i' α β, IsFundSolBound (-4) j (FG j i i' α β)) (b : Fin 3)
    (q r : Fin 3 → LieIdx N) (k : Fin 3 × Fin 3 × Fin 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 32 ≤ R →
      |leadP χ (fun _ _ => 1) W X (FV b χ X FI FG) q r k R -
        (if k = (0, 0, 2) then leadP χ (fun _ _ => 1) W X (FAof (LfV b χ X)) q r k R else 0)| ≤
        C * R⁻¹ * Real.log R ^ 3 := by
  have hψ : BdR (OA (1 / 9) 9) 0 0 (fun _ _ => (1 : ℝ)) := BdR.const (fun R _ => isOpen_OA _ _ R) 1
  by_cases hk : k = (0, 0, 2)
  · simp only [hk, if_true]
    exact leadP_sub hχ hW hψ (bdT_FAof_LfV hχ X b) (bdT_FV_sub X hcd hb hFG b) q r _
  simp only [hk, if_false, sub_zero]
  by_cases h2 : (k.2.2 : ℕ) ≤ 1
  · exact leadP_low hχ hW hψ (bdT_FV hχ X hcd hb hFG b) q r k h2
  refine ⟨0, le_rfl, fun R _ => ?_⟩
  have hs : (k.1 : ℕ) + k.2.1 + k.2.2 ≠ 2 := by
    intro hs
    apply hk
    obtain ⟨⟨a, ha⟩, ⟨b', hb'⟩, ⟨d, hd⟩⟩ := k
    simp only at hs h2
    have : a = 0 ∧ b' = 0 ∧ d = 2 := by omega
    obtain ⟨rfl, rfl, rfl⟩ := this
    rfl
  simp [leadP, hs]

/-! ## The local agreement -/

lemma leg_near {R : ℝ} (x : Dir → ℝ) {U U' : Fin 3 → Dir → ℝ} (hU : ‖U‖ < R / 2048) (hU' : ‖U'‖ < R / 2048)
    (c : Fin 3) : enorm4 (x + U c - U' c) ≤ enorm4 x + R / 512 ∧ enorm4 x ≤ enorm4 (x + U c - U' c) + R / 512 := by
  have h2 := YMFlow.Lib.Poly.enorm4_le (U' c - U c)
  have h2' := YMFlow.Lib.Poly.enorm4_le (U c - U' c)
  have h3 : ‖U' c - U c‖ ≤ ‖U'‖ + ‖U‖ := (norm_sub_le _ _).trans (add_le_add (norm_le_pi_norm U' c)
    (norm_le_pi_norm U c))
  have h3' : ‖U c - U' c‖ ≤ ‖U‖ + ‖U'‖ := (norm_sub_le _ _).trans (add_le_add (norm_le_pi_norm U c)
    (norm_le_pi_norm U' c))
  constructor
  · have h1 := YMFlow.Lib.Taylor.enorm4_add_le x (U c - U' c)
    rw [← add_sub_assoc] at h1
    linarith
  · have e : x = (x + U c - U' c) + (U' c - U c) := by abel
    have h1 := YMFlow.Lib.Taylor.enorm4_add_le (x + U c - U' c) (U' c - U c)
    rw [← e] at h1
    linarith

lemma gL_LfV_LtV (hχ : IsCutoff χ) (X : Lie N) {R : ℝ} (hR : 0 < R) (b : Fin 3) {x : Dir → ℝ} (hx0 : x ≠ 0)
    (hx : R / 4 ≤ enorm4 x) {U U' : Fin 3 → Dir → ℝ} (hU : ‖U‖ < R / 2048) (hU' : ‖U'‖ < R / 2048)
    (δ : D3 × D3) (q r : Fin 3 → LieIdx N) :
    gL X (Fd (FAof (LfV b χ X)) δ) q r R (x, U, U') = gL X (Fd (FAof (LtV b χ X)) δ) q r R (x, U, U') := by
  unfold gL
  refine prod_congr rfl fun c _ => sum_congr rfl fun γ _ => ?_
  congr 1
  show FAof (LfV b χ X) (dirs δ.1 c) (dirs δ.2 c) c R (legMap c (x, U, U')) γ (r c) =
    FAof (LtV b χ X) (dirs δ.1 c) (dirs δ.2 c) c R (legMap c (x, U, U')) γ (r c)
  unfold FAof
  congr 1
  funext t
  simp only [LfV, LtV, legMap_apply]
  by_cases hc : c = b
  · rw [hc, lst_self, lst_self]
  · rw [lst_ne hc, lst_ne hc, bumpX_one hχ hx0 (by have := (leg_near x hU hU' c).2; linarith), one_smul]

lemma gL_zero_of (X : Lie N) (Lf : ℝ → (Dir → ℝ) → Fin 3 → MatLine N) {R : ℝ} {x : Dir → ℝ}
    {U U' : Fin 3 → Dir → ℝ} (b : Fin 3) (h : ∀ t i j, Lf R x b t i j (x + U b - U' b) = 0) (δ : D3 × D3)
    (q r : Fin 3 → LieIdx N) : gL X (Fd (FAof Lf) δ) q r R (x, U, U') = 0 := by
  unfold gL
  refine prod_eq_zero (mem_univ b) (sum_eq_zero fun γ _ => ?_)
  show _ * FAof Lf (dirs δ.1 b) (dirs δ.2 b) b R (legMap b (x, U, U')) γ (r b) = 0
  simp only [FAof, legMap_apply, h, Matrix.zero_apply, Lib.Ward.tT_zero, mul_zero]

/-- **The local agreement for the varied graphs** (weight `1`). -/
lemma hpt_var (hχ : IsCutoff χ) (X : Lie N) {R : ℝ} (hR : 32 ≤ R) (b : Fin 3) (x : Dir → ℝ) :
    (∀ c i i' α β, ContDiff ℝ ∞ (fun z : ℝ × (Dir → ℝ) => LtV b χ X R x c z.1 i i' z.2 α β)) ∧
      ∃ ε > 0, ∀ q r δ (U U' : Fin 3 → Dir → ℝ), ‖U‖ < ε → ‖U'‖ < ε →
        gF χ (fun _ _ => 1) X (Fd (FAof (LfV b χ X)) δ) q r 2 R (x, U, U') =
          (fun _ _ => (1 : ℝ)) R x * gL X (Fd (FAof (LtV b χ X)) δ) q r R (x, U, U') 2 := by
  have hR0 : 0 < R := by linarith
  refine ⟨fun c i i' α β => cd_LtV hχ X hR0 b x c i i' α β, R / 2048, by positivity,
    fun q r δ U U' hU hU' => ?_⟩
  show cutF χ R (x, U, U') * 1 * gL X (Fd (FAof (LfV b χ X)) δ) q r R (x, U, U') 2 = _
  obtain ⟨hl1, hl2⟩ := leg_near x hU hU' b
  by_cases h1 : R / 4 ≤ enorm4 x ∧ enorm4 x ≤ 4 * R
  · have hx0 : x ≠ 0 := by
      rintro rfl; rw [YMFlow.Lib.Misc.enorm4_zero] at h1; linarith [h1.1]
    rw [cutF_one hχ hR0 (p := (x, U, U')) h1.1 h1.2 hU.le hU'.le, gL_LfV_LtV hχ X hR0 b hx0 h1.1 hU hU']
    ring
  · have hz : (enorm4 x < R ∧ enorm4 (x + U b - U' b) < R) ∨
        (2 * R < enorm4 x ∧ 2 * R < enorm4 (x + U b - U' b)) := by
      rw [not_and_or, not_le, not_le] at h1
      rcases h1 with h1 | h1
      · left; constructor <;> linarith
      · right; constructor <;> linarith
    have h0 : ∀ (L : ℝ → (Dir → ℝ) → Fin 3 → MatLine N), (∀ t i j, L R x b t i j (x + U b - U' b) =
        GchiLine χ X t R x i j (x + U b - U' b)) → gL X (Fd (FAof L) δ) q r R (x, U, U') = 0 :=
      fun L hL => gL_zero_of X L b (fun t i j => by rw [hL, GchiLine_small hχ X hR0 t i j hz]) δ q r
    rw [h0 (LfV b χ X) (fun t i j => by simp only [LfV, lst_self]),
      h0 (LtV b χ X) (fun t i j => by simp only [LtV, lst_self])]
    simp

end YMFlow.M3.Proofs.Annulus
