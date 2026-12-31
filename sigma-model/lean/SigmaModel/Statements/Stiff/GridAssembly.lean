module

public import SigmaModel.Statements.Stiff.GridParts
public import SigmaModel.Statements.Stiff.Grids
public import SigmaModel.Statements.Compact.Profiles

/-!
# p.grad.grids: assembly of the increment estimate, P2:L2873–2885
-/

@[expose] public section

open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Pred

namespace SigmaModel

private theorem IncrementMatch.absorb {R R' n : ℕ} [NeZero R] [NeZero R'] {same : Bool}
    {τ C r η : ℝ} {s₀ : ℕ} {U : Config (Site R R) n → ℝ} {U' : Config (Site R' R') n → ℝ}
    (hC : 0 < C) (hr : 0 < r) (hη : η ≤ r) (h : IncrementMatch same τ C (2*r) s₀ U U')
    (hs : Real.log C ≤ r * s₀) : IncrementMatch same τ 1 η s₀ U U' := by
  intro A A' s hs₀ m hm q₀ q₁ v₀ v₁ h1 h2 h3 h4 h5 h6 h7 h8
  refine (h A A' s hs₀ m hm q₀ q₁ v₀ v₁ h1 h2 h3 h4 h5 h6 h7 h8).trans ?_
  have hs1 : (s₀ : ℝ) ≤ s := by exact_mod_cast hs₀
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have key : C * Real.exp (-(2*r) * s) ≤ Real.exp (-η * s) := by
    rw [← Real.exp_log hC, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h1 : r * s₀ ≤ r * s := mul_le_mul_of_nonneg_left hs1 hr.le
    have h2 : η * s ≤ r * s := mul_le_mul_of_nonneg_right hη hs0
    linarith
  calc C * A.card * Real.exp (-(2*r) * s) = A.card * (C * Real.exp (-(2*r) * s)) := by ring
    _ ≤ A.card * Real.exp (-η * s) := mul_le_mul_of_nonneg_left key (Nat.cast_nonneg _)
    _ = _ := by ring

/-- The logarithmic threshold for the margin. P2:L2874–2885. -/
private theorem exists_margin {CL r : ℝ} (hCL : 0 < CL) (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L j : ℕ) (τ σ : ℝ), 1 ≤ L → 0 < σ → σ < 1 →
      ∃ smin : ℕ, L^2 ≤ smin ∧ 1000*(j+L+2) ≤ smin ∧
        (smin : ℝ) ≤ C*(1+j+L^2+|Real.log τ|+|Real.log σ|) ∧
        Real.log (CL*(1+j)^2*(1+σ⁻¹)) ≤ r * smin := by
  refine ⟨2001 + (|Real.log CL| + 3)/r, by positivity, fun L j τ σ hL hσ hσ1 => ?_⟩
  set X : ℝ := |Real.log CL| + 2*j + 1 + |Real.log σ|
  have hX : 0 ≤ X := by positivity
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have hlog : Real.log (CL*(1+j)^2*(1+σ⁻¹)) ≤ X := by
    have e1 : Real.log (1+(j : ℝ)) ≤ j := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1+j)
      linarith
    have e2 : Real.log (1+σ⁻¹) ≤ 1 + |Real.log σ| := by
      have e3 : 1+σ⁻¹ = (1+σ)*σ⁻¹ := by field_simp; ring
      rw [e3, Real.log_mul (by positivity) (by positivity), Real.log_inv]
      have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1+σ)
      have h2 := neg_abs_le (Real.log σ)
      linarith
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hCL.ne' (by positivity),
      Real.log_pow]
    have := le_abs_self (Real.log CL)
    push_cast
    linarith
  refine ⟨L^2 + 1000*(j+L+2) + ⌈X/r⌉₊, by omega, by omega, ?_, ?_⟩
  · have h1 : (⌈X/r⌉₊ : ℝ) ≤ X/r + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : (L : ℝ) ≤ (L : ℝ)^2 := by
      have : (1 : ℝ) ≤ L := by exact_mod_cast hL
      nlinarith
    set S : ℝ := 1+j+L^2+|Real.log τ|+|Real.log σ|
    have hτ := abs_nonneg (Real.log τ)
    have hσ' := abs_nonneg (Real.log σ)
    have hc := abs_nonneg (Real.log CL)
    have hL0 : (0 : ℝ) ≤ (L : ℝ)^2 := by positivity
    have hS : 1 ≤ S := by simp only [S]; linarith
    have h3 : X ≤ (|Real.log CL| + 3) * S := by
      have h4 : |Real.log CL| ≤ |Real.log CL| * S := le_mul_of_one_le_right hc hS
      have h5 : 2*(j : ℝ) + 1 + |Real.log σ| ≤ 3 * S := by simp only [S]; linarith
      simp only [X]; linarith
    have h6 : X/r ≤ (|Real.log CL| + 3)/r * S := by
      rw [div_mul_eq_mul_div]; gcongr
    have h7 : (L : ℝ)^2 + 1000*(j+L+2) + 1 ≤ 2001 * S := by simp only [S]; linarith
    push_cast
    linarith
  · have h1 := Nat.le_ceil (X/r)
    have h2 : X ≤ r * ⌈X/r⌉₊ := by rwa [div_le_iff₀' hr] at h1
    refine hlog.trans (h2.trans (mul_le_mul_of_nonneg_left ?_ hr.le))
    push_cast
    have : (0 : ℝ) ≤ (L : ℝ)^2 + 1000*(j+L+2) := by positivity
    linarith

/-- The estimate with its prefactor gives the increments of p.grad.grids. The truncation profile
does not occur in the energies, so it may be replaced by a fixed one. -/
theorem gridIncrement_of (hprofile : CompactPassProfileExists.Stmt) (h : GluedIncrement.Stmt) :
    GridIncrement.Stmt := by
  obtain ⟨trunc⟩ : Nonempty (PassProfile (1/32) (1/16)) :=
    hprofile _ _ (by norm_num)
  intro d hd φ hφ c B a vh hc hB ha hvh
  obtain ⟨rate, hr, h⟩ := h d hd φ hφ c B a vh hc hB ha hvh trunc
  refine ⟨rate, hr, fun η csp hη hηr hcsp => ?_⟩
  obtain ⟨L₀, hL₀, h⟩ := h η csp hη hηr hcsp
  refine ⟨L₀, hL₀, fun L hL hLc M M' p Cc ac hM hM' hp hCc hac => ?_⟩
  obtain ⟨τ₀, σ₀, CL, hτ₀, hσ₀, hσ₁, hCL, h⟩ := h L hL hLc M M' p Cc ac hM hM' hp hCc hac
  obtain ⟨C, hC, hmargin⟩ := exists_margin hCL hr
  refine ⟨τ₀, σ₀, C, hτ₀, hσ₀, hσ₁, hC, fun tests hv hrad j Ader Ch ch hCh hch => ?_⟩
  have hv' := hv
  obtain ⟨-, -, -, -, hτ, hτ1, -, -, -, -, hσ, -⟩ := hv'
  have hσ2 : tests.σ < 1 := by
    have h1 := hrad.2.2.2.1
    have h2 : σ₀ * tests.τ ≤ σ₀ * 1 := mul_le_mul_of_nonneg_left hτ1.le hσ₀.le
    linarith
  obtain ⟨smin, h1, h2, h3, h4⟩ := hmargin L j tests.τ tests.σ (by omega) hσ hσ2
  obtain ⟨b₀, hb₀, h⟩ := h tests hv hrad j Ader Ch ch hCh hch
  refine ⟨smin, h1, h2, h3, b₀, hb₀, ?_⟩
  intro s₀ hs₀ g g' hg hg' hside D D' e1 e2 e3 e4 e5 hb hin hin' same hs hs' hinc hcen hhis θ
    hθ hθ'
  have key := h g g' {D with trunc := trunc} {D' with trunc := trunc} s₀ same hb (h2.trans hs₀)
    ⟨hg, hg', hside, e1, e2, e3, e4, rfl, rfl, e5, hin, hin', hs, hs', hinc, hcen, hhis⟩ θ hθ hθ'
  refine IncrementMatch.absorb (by positivity) hr hηr.le key (h4.trans ?_)
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hs₀) hr.le

end SigmaModel
