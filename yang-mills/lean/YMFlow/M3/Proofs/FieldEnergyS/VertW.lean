module

public import YMFlow.M3.Proofs.FieldEnergyS.HessW
public import YMFlow.Paper.Defs.AppBGraph
public import YMFlow.Lib.Critical.RY2

/-!
# l.fieldenergy, clause 1: the W-vertices of every order at `Ũ^{(t)}`

The coefficients `[tⁿ]` of `t ↦ ∂_{e_1..e_d} W(Ũ^{(t)})` (`actionDerivZ`) are at most
`C Π‖Y_r‖ (1 + |e_0|)ⁿ e^{-c/(2d²) Σ_{r,r'} |e_r - e_r'|}` (`tc_actionDeriv_le`): only the terms `a_S ∘ θ_x` with every
link in `S + x` contribute, and each of them is, near every `t₀`, the derivative `phiT` of the chart along the line
`t ↦ (t - t₀) Ã` (`dterm_eq_phiT`, the order-`d` form of the library's `hterm_eq_phiT`).
-/

@[expose] public section

noncomputable section

open scoped ENNReal Topology
open Filter Set

namespace YMFlow.M3.Proofs.FieldEnergyS

variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

open YMFlow.Lib.Taylor

/-! ## The weights of the terms with all links in `S + x` -/

/-! ## The coefficients of the W-vertices -/

section WVert

variable {ε : ℝ}

/-- The summation of the bounds of the terms. -/
theorem abs_tsum_wtd_le (W : LocalTerms N c Cj) (k m : ℕ) {d : ℕ} (es : Fin d → Link ℤ) (r₀ : Fin d)
    {T : Pt ℤ × Finset (Link ℤ) → ℝ} {B : ℝ} (hB : 0 ≤ B) (hT : ∀ q, |T q| ≤ B * YMFlow.Lib.Critical.wtd W k m es q) :
    |∑' q, T q| ≤ B * (YMFlow.Lib.Critical.MWg W m k * Real.exp (-(c / (2 * (d : ℝ) ^ 2) * YMFlow.Lib.Critical.vlE es))) := by
  obtain ⟨hs, hle⟩ := YMFlow.Lib.Critical.wtd_sum W k m es r₀
  have h := tsum_of_norm_bounded (hs.hasSum.mul_left B) fun q => by rw [Real.norm_eq_abs]; exact hT q
  rw [Real.norm_eq_abs] at h
  exact h.trans (mul_le_mul_of_nonneg_left hle hB)

/-- The coefficients of a W-vertex from the bounds of its terms. -/
theorem tc_actionDeriv_aux (K : Construction N ε) (X : Lie N) (hX : ‖X‖ = 1) (W : LocalTerms N c Cj)
    (d : ℕ) [NeZero d] (n : ℕ) {δ C δ' : ℝ} (hδ : 0 < δ) (hδ' : 0 < δ') (hW : YMFlow.Lib.Critical.WTB W d n δ C) (hJ : YMFlow.Lib.Critical.WJ N d δ')
    (hC : 0 ≤ C) (es : Fin d → Link ℤ) (Ys : Fin d → Lie N) (r₀ : Fin d) :
    |taylorCoeff n (fun t => actionDerivZ W (magTilde K.b X t) es Ys)| ≤
      ((n.factorial : ℝ)⁻¹ * (C * (∏ r, ‖Ys r‖) * (3 * (pdist (es r₀).1 0 : ℝ) + 3) ^ n)) *
        (YMFlow.Lib.Critical.MWg W (4 * (d + n) + n) (d + n) * Real.exp (-(c / (2 * (d : ℝ) ^ 2) * YMFlow.Lib.Critical.vlE es))) := by
  have hPY : 0 ≤ ∏ r, ‖Ys r‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  have hP0 : 0 ≤ (3 * (pdist (es r₀).1 0 : ℝ) + 3) ^ n := by positivity
  have hB : 0 ≤ (n.factorial : ℝ)⁻¹ * (C * (∏ r, ‖Ys r‖) * (3 * (pdist (es r₀).1 0 : ℝ) + 3) ^ n) :=
    mul_nonneg (by positivity) (mul_nonneg (mul_nonneg hC hPY) hP0)
  have hbd := YMFlow.Lib.Critical.dterm_deriv_le K X hX W d n hδ hδ' hW hJ hC es Ys r₀
  have hT := taylorCoeff_tsum (by norm_num : (-1 : ℝ) < 0) one_pos
    (fun q t₀ _ => (YMFlow.Lib.Critical.dterm_contDiff K X W d n hδ hδ' hW hJ es Ys q t₀).contDiffWithinAt) _
    (fun i _ => (YMFlow.Lib.Critical.wtd_sum W (d + n) (4 * (d + n) + i) es r₀).1.mul_left _) fun i hi q t₀ _ => hbd i hi q t₀
  have hA : (fun t => actionDerivZ W (magTilde K.b X t) es Ys) =
      fun t => ∑' q : Pt ℤ × Finset (Link ℤ),
        dirDeriv (fun A => W.a q.2 (translate q.1 (expMul A (magTilde K.b X t)))) 0 es Ys := rfl
  rw [hA, hT]
  refine abs_tsum_wtd_le W (d + n) (4 * (d + n) + n) es r₀ hB fun q => ?_
  have h := YMFlow.Lib.Critical.abs_tc_of_iter (hbd n le_rfl q 0)
  rwa [← mul_assoc] at h

/-- **The coefficients of a W-vertex of order `d`**:
`|[tⁿ] ∂_{e_1..e_d} W(Ũ^{(t)})| ≤ C Π‖Y_r‖ (1 + |e_0|)ⁿ e^{-c/(2d²) Σ |e_r - e_r'|}`. -/
theorem tc_actionDeriv_le (K : Construction N ε) (X : Lie N) (hX : ‖X‖ = 1) (W : LocalTerms N c Cj)
    (d : ℕ) [NeZero d] (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (es : Fin d → Link ℤ) (Ys : Fin d → Lie N) (r₀ : Fin d),
      |taylorCoeff n (fun t => actionDerivZ W (magTilde K.b X t) es Ys)| ≤
        C * (∏ r, ‖Ys r‖) * (1 + (pdist (es r₀).1 0 : ℝ)) ^ n *
          Real.exp (-(c / (2 * (d : ℝ) ^ 2) * YMFlow.Lib.Critical.vlE es)) := by
  obtain ⟨δ, C, hδ, hC, hW⟩ := wterm_bound (N := N) (c := c) (Cj := Cj) d n
  obtain ⟨δ', C', hδ', hC', hJ⟩ := jet_bound (N := N) d
  have hJ' : YMFlow.Lib.Critical.WJ N d δ' := fun S f hd hs U₀ a₀ ha => (hJ S f hd hs U₀ a₀ ha).1
  refine ⟨(n.factorial : ℝ)⁻¹ * C * 3 ^ n * YMFlow.Lib.Critical.MWg W (4 * (d + n) + n) (d + n),
    mul_nonneg (by positivity) (MWg_nonneg _ _ _), fun es Ys r₀ => ?_⟩
  refine (tc_actionDeriv_aux K X hX W d n hδ hδ' (hW W) hJ' hC es Ys r₀).trans (le_of_eq ?_)
  rw [show 3 * (pdist (es r₀).1 0 : ℝ) + 3 = 3 * (1 + (pdist (es r₀).1 0 : ℝ)) by ring, mul_pow]
  ring

end WVert

end YMFlow.M3.Proofs.FieldEnergyS
