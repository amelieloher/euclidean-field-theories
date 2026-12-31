module

public import YMFlow.M3.Proofs.Annulus.IdMain
public import YMFlow.M3.Proofs.Annulus.LeadSmall
public import YMFlow.M3.Proofs.Annulus.Weights
public import YMFlow.M3.Proofs.Annulus.Moments

/-!
# l.annulus, helper: the main cubic graph (B:984-992)

`Σ_p xSummand(ψ = -2χ^{⟨1⟩}, 𝒢_R) = -12∫ψ_R(x)𝔙_x(G̊_R, G̊_R, G̊_R)dx + O(R⁻¹(log R)³)`: the bound by pieces
(`xGraph_bound`), the small leading integrals (`leadP_low`, and `leadP = 0` off the order `2`), the continuum
replacement of the line data (`leadP_sub`) and the identification (`main_ident`).
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory
open scoped ContDiff

namespace YMFlow.M3.Proofs.Annulus

variable {N : ℕ} {χ : ℝ → ℝ}

/-- The weights and the first moments of the vertex of `𝒲_{∞,0}` (l.vertex). -/
theorem wgt_setup {ε : ℝ} {K : Construction N ε} (hV : M3.Vertex.Stmt N ε K) {q : ℕ} (hq : 1 ≤ q)
    (Fd : M2.PertFlow K q) : ∃ c A : ℝ, 0 < c ∧ ∀ X : Lie N, ‖X‖ = 1 →
      WgtFacts (Fd.Winf 0).toLocalTerms X c A ∧
      ∀ (δ : D3) (α : Fin 3 → LieIdx N), Mo (Fd.Winf 0).toLocalTerms X δ α 0 = cComp (α 0) (α 1) (α 2) • mvec δ := by
  obtain ⟨c, A, hc, -, hW⟩ := weights hV hq Fd
  obtain ⟨c', C', -, hF⟩ := vertex_facts hV hq Fd
  refine ⟨c, A, hc, fun X hX => ⟨hW X hX, fun δ α => ?_⟩⟩
  exact Mo_zero _ X δ α (hW X hX δ α 0).2.2.1 fun k => (hF X hX).2.2 ((0 : Pt ℤ), δ.1) δ.2.1 δ.2.2 α k

/-- The difference of the line data of `𝒢_R` and of `G̊_R`: the remainders of l.kernels (i). -/
lemma bdT_FG_sub (X : Lie N) {FG : FGRem N} (hFG : ∀ (j : Fin 3) i i' α β, IsFundSolBound (-4) j (FG j i i' α β))
    (i i' : Dir) (b : Fin 3) (γ ρ : LieIdx N) :
    BdT OL (-4) 1 (fun R w => FGmain X FG i i' b R w γ ρ - FAof (LfM X) i i' b R w γ ρ) := by
  intro n
  refine ((BdR.fund (hFG n i i' γ ρ) (a := 1 / 23) (b := 10) (by norm_num)).snd ⟨rfl, rfl⟩).congr
    fun R _ w _ => ?_
  show _ = (FGmain X FG i i' b R w γ ρ - FAof (LfM X) i i' b R w γ ρ) n
  simp only [FGmain, FAof, LfM, Lib.Ward.T3.sub_apply, Lib.Ward.T3.mk_apply, Lib.Ward.tT_apply]
  ring

lemma bdT_FAof_LfM0 (X : Lie N) (i i' : Dir) (b : Fin 3) (γ ρ : LieIdx N) :
    BdT OL (-2) 0 (fun R w => FAof (LfM X) i i' b R w γ ρ) := fun n =>
  (bdR_Gcirc X i i' n γ ρ).congr fun _ _ _ _ => rfl

/-- The leading integrals of the main graph off `k = (0,0,2)` are small, and at `k = (0,0,2)` the line data may be
replaced by the continuum data. -/
lemma leadP_main_err (hχ : IsCutoff χ) {c₀ : ℝ} {Cj : ℕ → ℝ} {W : LocalTerms N c₀ Cj} {X : Lie N} {c A : ℝ}
    (hW : WgtFacts W X c A) {FG : FGRem N}
    (hFG : ∀ (j : Fin 3) i i' α β, IsFundSolBound (-4) j (FG j i i' α β))
    (q r : Fin 3 → LieIdx N) (k : Fin 3 × Fin 3 × Fin 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 32 ≤ R →
      |leadP χ (psi1 χ) W X (FGmain X FG) q r k R -
        (if k = (0, 0, 2) then leadP χ (psi1 χ) W X (FAof (LfM X)) q r k R else 0)| ≤
        C * R⁻¹ * Real.log R ^ 3 := by
  by_cases hk : k = (0, 0, 2)
  · simp only [hk, if_true]
    exact leadP_sub hχ hW (bdR_psi1 hχ) (bdT_FAof_LfM0 X) (bdT_FG_sub X hFG) q r _
  simp only [hk, if_false, sub_zero]
  by_cases h2 : (k.2.2 : ℕ) ≤ 1
  · exact leadP_low hχ hW (bdR_psi1 hχ) (bdT_FGmain X hFG) q r k h2
  refine ⟨0, le_rfl, fun R _ => ?_⟩
  have hs : (k.1 : ℕ) + k.2.1 + k.2.2 ≠ 2 := by
    intro hs
    apply hk
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨d, hd⟩⟩ := k
    simp only at hs h2
    have : a = 0 ∧ b = 0 ∧ d = 2 := by omega
    obtain ⟨rfl, rfl, rfl⟩ := this
    rfl
  simp [leadP, hs]

/-- **The main cubic graph** (B:984-992): for `R ≥ 32`,
`|Σ_p xSummand(-2χ^{⟨1⟩}, 𝒢_R) + 12∫ψ_R𝔙_x(G̊_R,G̊_R,G̊_R)| ≤ C R⁻¹(log R)³`. -/
theorem cubic_main (hLF : M3.LineFrame.Stmt N) (hχ : IsCutoff χ) {c' : ℝ} {Cj' : ℕ → ℝ} {W0 : LocalTerms N c' Cj'}
    {X : Lie N} {c A : ℝ} (hc : 0 < c) (hW : WgtFacts W0 X c A)
    (hMo : ∀ (δ : D3) (α : Fin 3 → LieIdx N), Mo W0 X δ α 0 = cComp (α 0) (α 1) (α 2) • mvec δ)
    {G : ℝ → TKer N (Link ℤ) (Link ℤ)} {S : ℝ → TKer N (Pt ℤ) (Pt ℤ)} (h : IsFundSol W0 X G S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 32 ≤ R → Summable (xSummand W0 X (psi1 χ R) (fun _ _ => G R) 2) →
      |∑' p, xSummand W0 X (psi1 χ R) (fun _ _ => G R) 2 p -
        -12 * ∫ x, psi1 χ R x * Vgraph X x ![fun t => Gcirc X t R, fun t => Gcirc X t R, fun t => Gcirc X t R]| ≤
        C * R⁻¹ * Real.log R ^ 3 := by
  obtain ⟨FG, Kψ, Kg, m, hH, hCom, hFG⟩ := lineHyp_main hχ h
  obtain ⟨C₁, hC₁0, hC₁⟩ := xGraph_bound hLF hχ hc hW hH hCom
  have hd := fun (q r : Fin 3 → LieIdx N) (k : Fin 3 × Fin 3 × Fin 3) => leadP_main_err (χ := χ) hχ hW hFG q r k
  choose Cf hCf0 hCf using hd
  refine ⟨C₁ + ∑ q, ∑ r, ∑ k, Cf q r k, add_nonneg hC₁0 (sum_nonneg fun q _ => sum_nonneg fun r _ =>
    sum_nonneg fun k _ => hCf0 q r k), fun R hR hs => ?_⟩
  have e1 := hC₁ R hR hs
  rw [← main_ident hLF hχ W0 X hMo hR]
  have e2 : ∑ q : Fin 3 → LieIdx N, ∑ r : Fin 3 → LieIdx N, leadP χ (psi1 χ) W0 X (FAof (LfM X)) q r (0, 0, 2) R =
      ∑ q : Fin 3 → LieIdx N, ∑ r : Fin 3 → LieIdx N, ∑ k : Fin 3 × Fin 3 × Fin 3,
        (if k = (0, 0, 2) then leadP χ (psi1 χ) W0 X (FAof (LfM X)) q r k R else 0) := by
    simp only [sum_ite_eq', mem_univ, if_true]
  rw [e2]
  have e3 : |∑ q : Fin 3 → LieIdx N, ∑ r : Fin 3 → LieIdx N, ∑ k : Fin 3 × Fin 3 × Fin 3,
      leadP χ (psi1 χ) W0 X (FGmain X FG) q r k R -
      ∑ q : Fin 3 → LieIdx N, ∑ r : Fin 3 → LieIdx N, ∑ k : Fin 3 × Fin 3 × Fin 3,
        (if k = (0, 0, 2) then leadP χ (psi1 χ) W0 X (FAof (LfM X)) q r k R else 0)| ≤
      (∑ q, ∑ r, ∑ k, Cf q r k) * R⁻¹ * Real.log R ^ 3 := by
    simp only [← sum_sub_distrib, sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q _ => ?_)
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ => ?_)
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => hCf q r k R hR)
  have := abs_sub_le (∑' p, xSummand W0 X (psi1 χ R) (fun _ _ => G R) 2 p)
    (∑ q : Fin 3 → LieIdx N, ∑ r : Fin 3 → LieIdx N, ∑ k : Fin 3 × Fin 3 × Fin 3,
      leadP χ (psi1 χ) W0 X (FGmain X FG) q r k R) (∑ q : Fin 3 → LieIdx N, ∑ r : Fin 3 → LieIdx N,
        ∑ k : Fin 3 × Fin 3 × Fin 3, (if k = (0, 0, 2) then leadP χ (psi1 χ) W0 X (FAof (LfM X)) q r k R else 0))
  linarith

end YMFlow.M3.Proofs.Annulus
