module

public import YMFlow.M2.Proofs.Slope.Tr
public import YMFlow.M2.Proofs.Slope.Der
import YMFlow.Lib.SUChart.SUChart03
import YMFlow.Lib.SUChart.SUChart04
import YMFlow.Lib.Torus.PJ2

/-!
# l.slope (Lemma 11.9): `η∂_η𝔈₂(η) = κ + O(η)`

The paper, 11-coefficients.tex:410-452. `𝔈₂(η) = [t²]Tr log(□ + η²) - 2[t²]Tr log(∇*∇ + η²)`, `□ = 𝒦 + ∇∇*`.
The derivative is `η𝔈₂' = 4η²(2π)⁻⁴∫(½ tr 𝒪̂_2 - tr 𝒪̂'_2)` (`SqData.hasDeriv`); the integrand is the one of the
model up to `O(⟨k⟩⁻⁵)` uniformly in `X` and `η` (`SqData.resolvent`, `boxData`, `ghData`), and the model gives `κ`
(`model_trace`, `slope_integral`).
-/

public section

open MeasureTheory

namespace YMFlow.M2.Proofs.Slope

open YMFlow

private theorem regEnergy2_eq {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ} (W0 : LocalAction N c Cj) (X : Lie N) (η : ℝ) :
    regEnergy2 W0 X η = (boxT W0 X + (η ^ 2) • TKernel.one).trLog 2 -
      2 * (ghT X + (η ^ 2) • TKernel.one).trLog 2 := by
  simp only [regEnergy2, regEnergy, boxT, ghT]
  ring

private theorem gh_adj {N : ℕ} (X : Lie N) : (ghT X).adj = ghT X := by
  rw [ghT, Lib.SUChart.adj_mul]; rfl

private theorem box_adj {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ} (W0 : LocalAction N c Cj) (X : Lie N)
    (h : (Kcoarse W0 X).adj = Kcoarse W0 X) : (boxT W0 X).adj = boxT W0 X := by
  rw [boxT, add_adj, h, Lib.SUChart.adj_mul]; rfl

private theorem ne_zero_of_norm {N : ℕ} (X : Lie N) (hX : ‖X‖ = 1) : N ≠ 0 := by
  rintro rfl
  have : X = 0 := Lib.SUChart.lie_ext (Subsingleton.elim _ _)
  rw [this, norm_zero] at hX
  exact zero_ne_one hX

/-- `|½ Re tr E|, |Re tr E| ≤ C⟨k⟩⁻⁵` for an error `E` of order `-5`. -/
private theorem trace_err {ι Λ : Type} [Fintype ι] {e : Λ → ℝ} (he : Lib.Torus.EOk e) {F G : Λ → Lib.Torus.MF ι ι}
    (h : Lib.Torus.Ord0 e (-5) fun l k => F l k - G l k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l, ∀ k ∈ kbox, |(F l k).trace.re - (G l k).trace.re| ≤ C * Lib.Torus.jq (e l) k ^ 5 := by
  obtain ⟨C, hC0, hC⟩ := h.nonneg he
  refine ⟨C, hC0, fun l k hk => ?_⟩
  rw [← Complex.sub_re, ← Matrix.trace_sub]
  refine ((Complex.abs_re_le_norm _).trans (Lib.Torus.norm_trace_le _)).trans ((hC l k hk).trans (le_of_eq ?_))
  rw [Lib.Torus.jq, inv_pow, show (-5 : ℤ) = -((5 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε), (_root_.YMFlow.M2.Covariant.Stmt) →
    (_root_.YMFlow.M2.KmAll.Stmt N ε K) → (_root_.YMFlow.M2.CovOps.Stmt N ε K) →
    _root_.YMFlow.M2.Slope.Stmt N ε K := by
  intro N ε K hC hKm hO q hq Fd
  by_cases hL : Nonempty (Lam N)
  swap
  · exact ⟨0, fun X hX η h0 h1 => absurd ⟨⟨(X, η), hX, h0, h1⟩⟩ hL⟩
  obtain ⟨l₀⟩ := hL
  have hN : N ≠ 0 := ne_zero_of_norm _ l₀.2.1
  obtain ⟨c₀, -, HO⟩ := hO q hq Fd
  obtain ⟨Bz, D, H⟩ := boxData K hC hKm hO hq Fd l₀
  obtain ⟨Bz', D', H'⟩ := ghData (N := N) hC
  obtain ⟨Rz, hR, hE⟩ := H.resolvent hC
  obtain ⟨Rz', hR', hE'⟩ := H'.resolvent hC
  obtain ⟨C, hC0, hCb⟩ := trace_err (eL_ok N) hE
  obtain ⟨C', hC0', hCb'⟩ := trace_err (eL_ok N) hE'
  refine ⟨C / 2 + C' + 14 * (N : ℝ) ^ 2, fun X hX η h0 h1 => ?_⟩
  set l : Lam N := ⟨(X, η), hX, h0, h1⟩ with hl
  have d1 := H.hasDeriv hC l (box_adj _ X (HO X hX).2.2.1.2.1) (hR l)
  have d2 := H'.hasDeriv hC l (gh_adj X) (hR' l)
  have i1 : IntegrableOn (fun k => (tSymbol (Rz l) 2 k).trace.re) kbox :=
    (SqData.integrable_trace hC (hR l) 2).re
  have i2 : IntegrableOn (fun k => (tSymbol (Rz' l) 2 k).trace.re) kbox :=
    (SqData.integrable_trace hC (hR' l) 2).re
  have d : HasDerivAt (regEnergy2 (Fd.Winf 0) X) _ η :=
    (d1.sub (d2.const_mul 2)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => regEnergy2_eq (Fd.Winf 0) X s)
  refine ⟨d.differentiableAt, ?_⟩
  have e1 : η * deriv (regEnergy2 (Fd.Winf 0) X) η = 4 * η ^ 2 * (((2 * Real.pi) ^ 4)⁻¹ *
      ∫ k in kbox, ((1 / 2) * (tSymbol (Rz l) 2 k).trace.re - (tSymbol (Rz' l) 2 k).trace.re)) := by
    rw [d.deriv, integral_sub (i1.const_mul _) i2, integral_const_mul]
    change η * (2 * η * _ - 2 * (2 * η * _)) = _
    ring
  rw [e1]
  refine slope_integral N (by positivity) h0 ((i1.const_mul _).sub i2) fun k hk => ?_
  have b1 := hCb l k hk
  have b2 := hCb' l k hk
  have hm := model_trace hN l k
  change |_ - Md N (eL N l) k| ≤ _ * Lib.Torus.jq (eL N l) k ^ 5
  rw [← hm, add_mul]
  rw [abs_le] at b1 b2 ⊢
  constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]

end YMFlow.M2.Proofs.Slope
