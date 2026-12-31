module

public import YMFlow.M2.Proofs.FixedField.P3.Fell
public import YMFlow.M2.Proofs.FixedField.P3.Dens1
public import YMFlow.M2.Proofs.FixedField.P2.Coef2
public import YMFlow.M2.Proofs.FixedField.P2.Cell
public import YMFlow.M2.Proofs.FixedField.P2.Jac
public import YMFlow.Lib.Misc.Misc19
import YMFlow.Lib.Misc.Misc14
public import YMFlow.Lib.Taylor.Taylor24

/-!
# l.fixedfield (i), helper: the density `𝔣 = 𝔣^ℓ + 𝔣^W` and its coefficient `[t²]𝔣 = ½ Tr log 𝒞⁻¹ [t²]`

`𝔣^ℓ = D²ℓ(0)` (`ℓ = -½ Σ_a (log 𝒞)_{aa}` on the cell `0`) and `𝔣^W = FwF D U_*` (`D = D²W°_{∞,1}`):
both decay (`norm_Fell_le`, `P2.norm_FwF_le`), `Σ 𝔣^ℓ[A¹,A¹] = 2 ins₂ ℓ = Tr log 𝒞⁻¹ [t²]`
(`P1.taylorInsert_ell`), `Σ 𝔣^W[A¹,A¹] = 0` (`P2.tsum_FwF_magA1`).
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter

namespace YMFlow.M2.Proofs.FixedField.P3

open YMFlow YMFlow.M2

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

variable {K : Construction N ε} {W0 : LocalAction N c Cj} {r ρ : ℝ}
  {Ustar : Field ℤ (SU N) → Field ℤ (SU N)} {Cst Lst : Field ℤ (SU N) → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ}

/-- The bound `J` of the Jacobian of `log U_*` from the bound of order one. -/
theorem jBound_of (hρ : 0 < ρ) {c₁ C₁ : ℝ} (hc₁ : 0 < c₁) (hB : CritCoeff.BoundZ K W0 r ρ 1 c₁ C₁)
    (hfam : IsCritFamZ K W0 r ρ Ustar Cst Lst) :
    P2.JBound Ustar K.b (Fintype.card (LieIdx N) * C₁) c₁ := by
  obtain ⟨α⟩ := YMFlow.Lib.Misc.exists_idx K.two_le_N
  have hC₁ := P2.C₁_nonneg hρ hB hfam α
  exact ⟨by positivity, hc₁, fun g e => P2.norm_Jm_le hρ hc₁.le hC₁ hB hfam g e⟩

/-- **`2 [t²]𝔣 = Tr log 𝒞⁻¹ [t²]`.** -/
theorem two_coef_eq (hTA : TaylorRules.PartA N) (hρ : 0 < ρ)
    (hBZ : ∀ n : ℕ, ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ CritCoeff.BoundZ K W0 r ρ n c₁ C₁)
    {c₂ C₂ : ℝ} (hc₂ : 0 < c₂) (hBZ2 : CritCoeff.BoundZ K W0 r ρ 2 c₂ C₂)
    (hfam : IsCritFamZ K W0 r ρ Ustar Cst Lst) (FI : S2.FreeIx K.b N) (X : Lie N) (hX : ‖X‖ = 1)
    (hIIIL : ∀ (p p' : FreeLinkZ K.b N) (y y' : Pt ℤ) (a a' : FreeIdx K.b N),
      p.1 = (a.1.link y, a.1.2.2) → p'.1 = (a'.1.link y', a'.1.2.2) → ∀ n : Fin 3,
        taylorInsert (coarseChart (fun V => Lst V p p') 1) (magA1 X) n = -((CinvOp K W0 X).logT n y y' a a'))
    {D : Form N 2} {cD M CJ c₁ : ℝ} (hD : P1.Dec2 D cD M) (hcD : 0 < cD) (hJ : P2.JBound Ustar K.b CJ c₁)
    (hS : D.IsSymm) (hW : ∀ (φ : Pt ℤ →₀ Lie N) (A : Link ℤ →₀ Lie N), D.evalFin ![gradFin φ, A] = 0)
    (hsm : ∀ g α, SmoothSlicesAt 1 (Lib.Taylor.Gα Ustar g α) 0)
    (hT : ∀ g α, taylorInsert (Lib.Taylor.Gα Ustar g α) (magA1 X) 1 = inner ℝ (lieBasis N α) (magTildeA1 K.b X g))
    (hQ : P1.Qp D (magA1 X) (magA1 X) = 0) :
    2 * densityCoeff X (dens (fadd (P1.ddForm (coarseChart (P1.ellF FI Lst) 1) 2) (P2.FwF D Ustar K.b))) 2 = (CinvOp K W0 X).trLog 2 := by
  have hb := Lib.Misc.K_b_pos K
  rw [densityCoeff_dens_fadd (half_pos hc₂) (half_pos (lt_min hcD hJ.2.1))
    (norm_Fell_le hρ hc₂.le hBZ hBZ2 hfam FI) (P2.norm_FwF_le hD hcD hJ) X,
    P2.tsum_FwF_magA1 hb hD hcD hJ hS hW hsm X hT hQ, add_zero]
  have h := P1.taylorInsert_ell hTA hρ hBZ hfam FI X hX hIIIL
  have hf : ((Nat.factorial 2 : ℕ) : ℝ)⁻¹ = 1 / 2 := by norm_num [Nat.factorial]
  unfold taylorInsert at h
  rw [hf] at h
  have e1 : ∀ es : Fin 2 → Link ℤ, P1.ddForm (coarseChart (P1.ellF FI Lst) 1) 2 es (fun i => magA1 X (es i)) =
      dirDeriv (coarseChart (P1.ellF FI Lst) 1) 0 es (fun i => magA1 X (es i)) := fun es =>
    P1.ddForm_apply (P1.smooth_ellB hρ hBZ hfam FI 2) es _
  rw [tsum_congr e1]
  linarith

end YMFlow.M2.Proofs.FixedField.P3
