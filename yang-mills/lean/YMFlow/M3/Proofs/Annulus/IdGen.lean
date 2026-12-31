module

public import YMFlow.M3.Proofs.Annulus.VgraphId
public import YMFlow.M3.Proofs.Annulus.LeadSmall

/-!
# l.annulus, helper: the leading integrals of a cubic graph with continuum lines (B:988-992)

`Σ_{q,r} leadP(k = (0,0,2)) = ∫ -2ψ_R(x) Σ_τ 𝔙_x(L̃ ∘ τ) dx` for line data `FAof Lf`, given at each `x` smooth lines
`L̃` with `gF = ψ_R(x)[t²]gL(FAof L̃)` near `(x, 0, 0)` and the first moments `Mo = 𝔠 m` (`Moments`).
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory
open scoped ContDiff

namespace YMFlow.M3.Proofs.Annulus

variable {N : ℕ} {c₀ : ℝ} {Cj : ℕ → ℝ}

theorem leadP_ident (hLF : M3.LineFrame.Stmt N) {χ : ℝ → ℝ} (hχ : IsCutoff χ) (W : LocalTerms N c₀ Cj) (X : Lie N)
    {ψ : ℝ → (Dir → ℝ) → ℝ} (hψ : BdR (OA (1 / 9) 9) 0 0 ψ) (Lf Lt : ℝ → (Dir → ℝ) → Fin 3 → MatLine N)
    (hFA : ∀ i i' b γ ρ, BdT OL (-2) 1 (fun R w => FAof Lf i i' b R w γ ρ))
    (hMo : ∀ δ α, Mo W X δ α 0 = cComp (α 0) (α 1) (α 2) • mvec δ) {R : ℝ} (hR : 32 ≤ R)
    (hpt : ∀ x : Dir → ℝ, (∀ c i i' α β, ContDiff ℝ ∞ (fun z : ℝ × (Dir → ℝ) => Lt R x c z.1 i i' z.2 α β)) ∧
      ∃ ε > 0, ∀ q r δ (U U' : Fin 3 → Dir → ℝ), ‖U‖ < ε → ‖U'‖ < ε →
        gF χ ψ X (Fd (FAof Lf) δ) q r 2 R (x, U, U') = ψ R x * gL X (Fd (FAof Lt) δ) q r R (x, U, U') 2) :
    ∑ q : Fin 3 → LieIdx N, ∑ r : Fin 3 → LieIdx N, leadP χ ψ W X (FAof Lf) q r (0, 0, 2) R =
      ∫ x, -2 * ψ R x * ∑ τ : Equiv.Perm (Fin 3), Vgraph X x (fun b => Lt R x (τ b)) := by
  have hg := fun (q r : Fin 3 → LieIdx N) (δ : D3 × D3) =>
    gF_global (X := X) (F := Fd (FAof Lf) δ) hχ hψ (fun b γ ρ => hFA _ _ b γ ρ) q r 2
  have hint : ∀ q r δ, Integrable (fun x => cComp (q 0) (q 1) (q 2) * cComp (r 0) (r 1) (r 2) *
      lead (gF χ ψ X (Fd (FAof Lf) δ) q r 2 R) x (mvec δ.1) (mvec δ.2)) := fun q r δ => by
    obtain ⟨C, -, hC⟩ := hg q r δ
    obtain ⟨hcd, hs, -, -⟩ := hC R hR
    refine (integrable_of_supp (cont_lead hcd _ _) (fun x hx => lead_supp hs hx _ _)).const_mul _
  have e1 : ∀ q r, leadP χ ψ W X (FAof Lf) q r (0, 0, 2) R = ∑ δ : D3 × D3, ∫ x,
      cComp (q 0) (q 1) (q 2) * cComp (r 0) (r 1) (r 2) *
        lead (gF χ ψ X (Fd (FAof Lf) δ) q r 2 R) x (mvec δ.1) (mvec δ.2) := fun q r => by
    unfold leadP
    rw [if_pos (by norm_num)]
    refine sum_congr rfl fun δ _ => integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [hMo, lead_smul_smul]
  simp only [e1]
  have i1 : ∀ q r, ∑ δ : D3 × D3, ∫ x, cComp (q 0) (q 1) (q 2) * cComp (r 0) (r 1) (r 2) *
      lead (gF χ ψ X (Fd (FAof Lf) δ) q r 2 R) x (mvec δ.1) (mvec δ.2) =
      ∫ x, ∑ δ : D3 × D3, cComp (q 0) (q 1) (q 2) * cComp (r 0) (r 1) (r 2) *
        lead (gF χ ψ X (Fd (FAof Lf) δ) q r 2 R) x (mvec δ.1) (mvec δ.2) := fun q r =>
    (integral_finsetSum _ fun δ _ => hint q r δ).symm
  simp only [i1]
  have i2 : ∀ q, ∑ r : Fin 3 → LieIdx N, ∫ x, ∑ δ : D3 × D3, cComp (q 0) (q 1) (q 2) * cComp (r 0) (r 1) (r 2) *
      lead (gF χ ψ X (Fd (FAof Lf) δ) q r 2 R) x (mvec δ.1) (mvec δ.2) =
      ∫ x, ∑ r : Fin 3 → LieIdx N, ∑ δ : D3 × D3, cComp (q 0) (q 1) (q 2) * cComp (r 0) (r 1) (r 2) *
        lead (gF χ ψ X (Fd (FAof Lf) δ) q r 2 R) x (mvec δ.1) (mvec δ.2) := fun q =>
    (integral_finsetSum _ fun r _ => integrable_finsetSum _ fun δ _ => hint q r δ).symm
  simp only [i2]
  rw [← integral_finsetSum _ fun q _ => integrable_finsetSum _ fun r _ => integrable_finsetSum _ fun δ _ =>
    hint q r δ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  obtain ⟨hL, ε, hε, hagree⟩ := hpt x
  exact lead_total X Lt R x hLF hL (fun q r δ => gF χ ψ X (Fd (FAof Lf) δ) q r 2 R)
    (fun q r δ => ((hg q r δ).choose_spec.2 R hR).1) (ψ R x) hε hagree

/-- The integrand of `leadP_ident` is integrable. -/
theorem leadP_ident_int (hLF : M3.LineFrame.Stmt N) {χ : ℝ → ℝ} (hχ : IsCutoff χ) (X : Lie N) {ψ : ℝ → (Dir → ℝ) → ℝ} (hψ : BdR (OA (1 / 9) 9) 0 0 ψ) (Lf Lt : ℝ → (Dir → ℝ) → Fin 3 → MatLine N)
    (hFA : ∀ i i' b γ ρ, BdT OL (-2) 1 (fun R w => FAof Lf i i' b R w γ ρ)) {R : ℝ} (hR : 32 ≤ R)
    (hpt : ∀ x : Dir → ℝ, (∀ c i i' α β, ContDiff ℝ ∞ (fun z : ℝ × (Dir → ℝ) => Lt R x c z.1 i i' z.2 α β)) ∧
      ∃ ε > 0, ∀ q r δ (U U' : Fin 3 → Dir → ℝ), ‖U‖ < ε → ‖U'‖ < ε →
        gF χ ψ X (Fd (FAof Lf) δ) q r 2 R (x, U, U') = ψ R x * gL X (Fd (FAof Lt) δ) q r R (x, U, U') 2) :
    Integrable (fun x => -2 * ψ R x * ∑ τ : Equiv.Perm (Fin 3), Vgraph X x (fun b => Lt R x (τ b))) := by
  have hg := fun (q r : Fin 3 → LieIdx N) (δ : D3 × D3) =>
    gF_global (X := X) (F := Fd (FAof Lf) δ) hχ hψ (fun b γ ρ => hFA _ _ b γ ρ) q r 2
  have hint : ∀ q r δ, Integrable (fun x => cComp (q 0) (q 1) (q 2) * cComp (r 0) (r 1) (r 2) *
      lead (gF χ ψ X (Fd (FAof Lf) δ) q r 2 R) x (mvec δ.1) (mvec δ.2)) := fun q r δ => by
    obtain ⟨C, -, hC⟩ := hg q r δ
    obtain ⟨hcd, hs, -, -⟩ := hC R hR
    refine (integrable_of_supp (cont_lead hcd _ _) (fun x hx => lead_supp hs hx _ _)).const_mul _
  have hI : Integrable (fun x => ∑ q : Fin 3 → LieIdx N, ∑ r : Fin 3 → LieIdx N, ∑ δ : D3 × D3,
      cComp (q 0) (q 1) (q 2) * cComp (r 0) (r 1) (r 2) *
        lead (gF χ ψ X (Fd (FAof Lf) δ) q r 2 R) x (mvec δ.1) (mvec δ.2)) :=
    integrable_finsetSum Finset.univ fun q _ => integrable_finsetSum Finset.univ fun r _ =>
      integrable_finsetSum Finset.univ fun δ _ => hint q r δ
  refine hI.congr (Filter.Eventually.of_forall fun x => ?_)
  obtain ⟨hL, ε, hε, hagree⟩ := hpt x
  exact lead_total X Lt R x hLF hL (fun q r δ => gF χ ψ X (Fd (FAof Lf) δ) q r 2 R)
    (fun q r δ => ((hg q r δ).choose_spec.2 R hR).1) (ψ R x) hε hagree

end YMFlow.M3.Proofs.Annulus
