module

public import YMFlow.M2.Proofs.Halving.Prob
public import YMFlow.Lib.Gaussian.Gaussian02
import YMFlow.Lib.LatticeSym.LatticeSym02
import YMFlow.Lib.SUChart.SUChart04

/-!
# x.halving: Steps 3-4 for one sample, with the slot coefficients of l.lift

The coefficients are the columns `a_s = J(·, e_s)` of `J = J_{m',j}` (`pairing3_trip`). The quantities of
`DetHyp` are: `G = C^j`, `α = Cℓ^{-1}`, `λ = 4Cℓ^{-2}`, the column sum `S₁` and the tail `T₁` of `a₁`
outside `Y' = {|f - ℓe₁| ≤ ρ}`, `Y = {|f - ℓe₁| ≤ ρ + (log β')⁴}` (`ℓ = b^j`).
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.Halving

open YMFlow YMFlow.M2

variable {N : ℕ}

/-- `α = C ℓ^{-1}`. -/
@[expose] def alphaOf (C : ℝ) (b j : ℕ) : ℝ := C * ((b : ℝ)⁻¹) ^ j

/-- `λ = 4 C ℓ^{-2}`. -/
@[expose] def lipOf (C : ℝ) (b j : ℕ) : ℝ := 4 * (C * ((b : ℝ)⁻¹) ^ (2 * j))

/-- The bound `C^j + 2α` of the gradients. -/
@[expose] def ggOf (C : ℝ) (b j : ℕ) : ℝ := C ^ j + 2 * alphaOf C b j

/-- The decay rate `c/ℓ`. -/
@[expose] def kapOf (c : ℝ) (b j : ℕ) : ℝ := c / (b : ℝ) ^ j

/-- The column sum bound `C^j · 4(1 + 8/κ)⁴`. -/
@[expose] def colOf (c C : ℝ) (b j : ℕ) : ℝ := C ^ j * (4 * (1 + 8 / kapOf c b j) ^ 4)

/-- The tail bound `C^j e^{-κρ/2} 4(1 + 8/(κ/2))⁴`. -/
@[expose] def tailOf (c C : ℝ) (b j : ℕ) (ρ : ℝ) : ℝ :=
  C ^ j * Real.exp (-(kapOf c b j / 2 * ρ)) * (4 * (1 + 8 / (kapOf c b j / 2)) ^ 4)

/-- The centre `ℓ e.1` of a column. -/
@[expose] def ctr (b j : ℕ) (e : Link ℤ) : Pt ℤ := coarseZ (b ^ j) e.1

/-- The set `Y`. -/
@[expose] def bigY (β' : ℝ) (b j : ℕ) (e : Link ℤ) (ρ : ℝ) : Finset (Link ℤ) :=
  ballY (ctr b j e) (ρ + Real.log β' ^ 4)

/-- The constant part of the deterministic bound. -/
@[expose] def detE0 (β' : ℝ) (c C : ℝ) (b j : ℕ) (e : Link ℤ) (ρ : ℝ) (KR F ag : ℝ≥0∞) : ℝ≥0∞ :=
  (ENNReal.ofReal (colOf c C b j) * ag +
      ENNReal.ofReal (tailOf c C b j ρ) * (ENNReal.ofReal (C ^ j) * ENNReal.ofReal (ggOf C b j) * KR)) +
    (ENNReal.ofReal (colOf c C b j) * (ENNReal.ofReal (C ^ j) * ENNReal.ofReal (alphaOf C b j) * F) +
      ENNReal.ofReal (tailOf c C b j ρ) *
        (ENNReal.ofReal (C ^ j) * ENNReal.ofReal (alphaOf C b j) * KR)) +
    ∑ _f ∈ bigY β' b j e ρ, ENNReal.ofReal (alphaOf C b j) *
      (ag + (ag + ENNReal.ofReal (lipOf C b j ^ 2) * F))

/-- The coefficient of `‖D³𝓡(Y)‖_{f,0}`. -/
@[expose] def detC1 (β' : ℝ) (C : ℝ) (b j : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (alphaOf C b j) * ENNReal.ofReal (lipOf C b j ^ 2 * (Real.log β' ^ 4) ^ 2)

theorem bas_norm (as : Fin 3 → LieIdx N) (s : Fin 3) : ‖Lib.Gaussian.bas as s‖ ≤ 1 := by
  simp only [Lib.Gaussian.bas]; rw [Lib.SUChart.norm_lieBasis]

theorem bas_three (as : Fin 3 → LieIdx N) : ![Lib.Gaussian.bas as 0, Lib.Gaussian.bas as 1, Lib.Gaussian.bas as 2] = Lib.Gaussian.bas as :=
  (Lib.LatticeSym.iter3_fin3 (Lib.Gaussian.bas as)).symm

theorem sum_regroup {s : Finset (Link ℤ)} {a ag X d : ℝ≥0∞} (w : Link ℤ → ℝ≥0∞) :
    ∑ f ∈ s, a * (ag + (ag + (X * w f + d))) = ∑ _f ∈ s, a * (ag + (ag + d)) + ∑ f ∈ s, a * X * w f := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun f _ => by ring

section Sample

variable {β' : ℝ} (R : WeaklyLocal N β') (Y : Field ℤ (Lie N))
variable {p : BlockParams} {c C : ℝ} {Km Kmj J : Kern} {j : ℕ}

/-- The column sum of `a_s = J(·, e)`. -/
theorem col_sum_J (hB : LiftAll.BodyOf p c C Km Kmj J j) (hc : 0 < c) (hb : 0 < p.b) (e : Link ℤ) :
    ∑' f, ENNReal.ofReal |J f e| ≤ ENNReal.ofReal (colOf c C p.b j) := by
  have hκ : 0 < kapOf c p.b j := div_pos hc (by positivity)
  have hG : 0 ≤ C ^ j := (abs_nonneg _).trans (col_le_pow hB hc e e)
  exact col_sum_explicit hκ hG (ctr p.b j e) (col_decay hB e)

/-- **Steps 3-4 for one sample** with the columns of `J` as coefficients. -/
theorem sample_bound (hB : LiftAll.BodyOf p c C Km Kmj J j) (hc : 0 < c) (hC : 0 < C) (hb : 0 < p.b)
    (es : Fin 3 → Link ℤ) (as : Fin 3 → LieIdx N) {ρ : ℝ} {KR F ag : ℝ≥0∞}
    (hKR : ∀ f0, ∑' q : Link ℤ × Link ℤ, tau R Y f0 q.1 q.2 ≤ KR) (hKRf : KR ≠ ⊤)
    (hF : ∀ f0, ∑' q : Link ℤ × Link ℤ, ENNReal.ofReal ((1 + (ldist f0 q.1 : ℝ)) *
      (1 + (ldist f0 q.2 : ℝ))) * tauFar R Y f0 q.1 q.2 ≤ F)
    (hgauge : ∀ f ∈ bigY β' p.b j (es 1) ρ, ∀ Z0 Z1 Z2 : Lie N, ‖Z0‖ ≤ 1 → ‖Z1‖ ≤ 1 → ‖Z2‖ ≤ 1 →
      ∀ (b' : Link ℤ → ℝ) (ψ : Pt ℤ → ℝ), (∀ g, |b' g| ≤ ggOf C p.b j) →
        (∀ g, |grad ψ g| ≤ ggOf C p.b j) →
        ‖∑' q : Link ℤ × Link ℤ, b' q.1 * grad ψ q.2 * R.deriv Y ![f, q.1, q.2] ![Z0, Z1, Z2]‖ₑ ≤ ag) :
    ‖trip R Y (Lib.Gaussian.bas as 0) (Lib.Gaussian.bas as 1) (Lib.Gaussian.bas as 2) (fun f => J f (es 0)) (fun f => J f (es 1))
        (fun f => J f (es 2))‖ₑ ≤
      detE0 β' c C p.b j (es 1) ρ KR F ag +
        ∑ f ∈ bigY β' p.b j (es 1) ρ, detC1 β' C p.b j * wlRowNorm R 2 Y f 0 := by
  obtain ⟨t0, ψ0, d0, t0le, -⟩ := slot_lift hB (es 0)
  obtain ⟨t1, ψ1, d1, t1le, l1⟩ := slot_lift hB (es 1)
  obtain ⟨t2, ψ2, d2, t2le, l2⟩ := slot_lift hB (es 2)
  have hκ : 0 < kapOf c p.b j := div_pos hc (by positivity)
  have hG : 0 ≤ C ^ j := (abs_nonneg _).trans (col_le_pow hB hc (es 0) (es 0))
  have hα : 0 ≤ alphaOf C p.b j := by unfold alphaOf; positivity
  have hlip : 0 ≤ lipOf C p.b j := by unfold lipOf; positivity
  have hl4 : 0 ≤ Real.log β' ^ 4 := by positivity
  have hD : DetHyp R Y (Lib.Gaussian.bas as 0) (Lib.Gaussian.bas as 1) (Lib.Gaussian.bas as 2) (fun f => J f (es 0)) (fun f => J f (es 1))
      (fun f => J f (es 2)) t0 t1 t2 ψ0 ψ1 ψ2 (bigY β' p.b j (es 1) ρ)
      {f | (pdist f.1 (ctr p.b j (es 1)) : ℝ) ≤ ρ} (C ^ j) (alphaOf C p.b j) (lipOf C p.b j)
      (ggOf C p.b j) (ENNReal.ofReal (colOf c C p.b j)) (ENNReal.ofReal (tailOf c C p.b j ρ)) KR F ag :=
    { hX0 := bas_norm as 0
      hX1 := bas_norm as 1
      hX2 := bas_norm as 2
      bas := fun f0 q => by
        rw [bas_three]; exact Lib.Gaussian.le_coordDerivMax (fun Zs => R.deriv Y ![f0, q.1, q.2] Zs) as
      dec0 := d0
      dec1 := d1
      dec2 := d2
      a0le := col_le_pow hB hc (es 0)
      a1le := col_le_pow hB hc (es 1)
      a2le := col_le_pow hB hc (es 2)
      t0le := t0le
      t1le := t1le
      t2le := t2le
      lip1 := fun x y i => (l1 x y i).trans_eq (by unfold lipOf; ring)
      lip2 := fun x y i => (l2 x y i).trans_eq (by unfold lipOf; ring)
      α0 := hα
      Lip0 := hlip
      hGg := le_of_eq (by unfold ggOf; ring)
      sumS1 := col_sum_J hB hc hb (es 1)
      S1fin := ENNReal.ofReal_ne_top
      sumT1 := col_tail_explicit hκ hG (ctr p.b j (es 1)) ρ (col_decay hB (es 1))
      sub := fun f hf => mem_ballY (le_trans hf (le_add_of_nonneg_right hl4))
      sep := fun f hf g hg => sep_ballY hf hg
      rowKR := hKR
      KRfin := hKRf
      rowF := hF
      gauge := hgauge }
  refine hD.det.trans (le_of_eq ?_)
  unfold detE0 detC1
  rw [sum_regroup (fun f => wlRowNorm R 2 Y f 0)]; ring

/-- The bound of the pairing on every sample (l.localisation `Bound`). -/
theorem sample_bnd (hB : LiftAll.BodyOf p c C Km Kmj J j) (hc : 0 < c) (hb : 0 < p.b)
    (es : Fin 3 → Link ℤ) (as : Fin 3 → LieIdx N) {KR : ℝ≥0∞}
    (hKR : ∀ f0, ∑' q : Link ℤ × Link ℤ, tau R Y f0 q.1 q.2 ≤ KR) :
    ‖trip R Y (Lib.Gaussian.bas as 0) (Lib.Gaussian.bas as 1) (Lib.Gaussian.bas as 2) (fun f => J f (es 0)) (fun f => J f (es 1))
        (fun f => J f (es 2))‖ₑ ≤
      ENNReal.ofReal (colOf c C p.b j) * ENNReal.ofReal (C ^ j) * ENNReal.ofReal (C ^ j) * KR :=
  enorm_trip_le R Y (bas_norm as 0) (bas_norm as 1) (bas_norm as 2) (col_sum_J hB hc hb (es 0))
    (fun f => ENNReal.ofReal_le_ofReal (col_le_pow hB hc (es 1) f))
    (fun f => ENNReal.ofReal_le_ofReal (col_le_pow hB hc (es 2) f)) hKR

end Sample

end YMFlow.M2.Proofs.Halving
