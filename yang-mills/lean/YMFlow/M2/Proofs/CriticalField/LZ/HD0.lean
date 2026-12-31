module

public import YMFlow.M2.Proofs.CriticalField.LZ.Res
import YMFlow.Lib.Misc.PD1
public import YMFlow.Lib.Resolvent.Resolvent05
import YMFlow.Lib.SUChart.SUChart06
import YMFlow.Lib.SUChart.SUChart07
import YMFlow.Lib.Taylor.Taylor16
import YMFlow.Lib.Taylor.Taylor23
import YMFlow.Lib.Taylor.Taylor38

/-!
# l.criticalfield, helper: the data of `H₀ = 𝒞⁻¹(1)`, the circle, and the decay of the insertions

`hdata_H0`: `H₀` symmetric (given), with the decay of x.critcoeff at `V = 1` and the lower bound `IsPosHessZ`,
satisfies `HData` (so its resolvents outside a disk decay). `exists_circle`: a circle in the right half plane
around `[lo, hi]` and around the disk of `HData`. `wde_hIns`: the insertions of `A^{(1)}` into `𝒞⁻¹` decay
(`coeff_two_one`, `abs_insert_le`). `cov_zero`: a covariant `t`-kernel is translation invariant at `t = 0`.
-/

@[expose] public section

noncomputable section

open scoped Topology ENNReal
open Filter Metric

namespace YMFlow.M2.Proofs.CriticalField

open YMFlow

variable {N : ℕ} {ε : ℝ} {c : ℝ} {Cj : ℕ → ℝ}

theorem hIns_zero (K : Construction N ε) (W0 : LocalAction N c Cj) (Ustar : Field ℤ (SU N) → Field ℤ (SU N))
    (B : Field ℤ (Lie N)) (p q : FreeLinkZ K.b N) :
    hIns K W0 Ustar B 0 p q = critHessZ K W0 1 (Ustar 1) p q := by
  unfold hIns
  rw [Lib.Taylor.taylorInsert_zero]
  have he : expMul (0 : Field ℤ (Lie N)) (1 : Field ℤ (SU N)) = 1 := by
    funext f; simp [expMul, Lib.SUChart.expSU_zero']
  simp only [M2.coarseChart, he]

theorem covCoeff_zero {ι ι' : Type} [Fintype ι] (adE : Matrix ι ι ℝ) (Oz : Pt ℤ → Fin 3 → Matrix ι ι' ℝ)
    (y z : Pt ℤ) : covCoeff adE Oz y z 0 = Oz z 0 := by
  simp [covCoeff, Fin.sum_univ_three]

theorem cov_zero {ι ι' : Type} [Fintype ι] [Fintype ι'] {adE : Matrix ι ι ℝ} {adE' : Matrix ι' ι' ℝ}
    {O : TKernel ι ι'} {Oz : Pt ℤ → Fin 3 → Matrix ι ι' ℝ} (h : O.IsCovariantWith adE adE' Oz) (y y' : Pt ℤ) :
    O 0 y y' = Oz (y' - y) 0 := by
  have := h.2.2 y (y' - y) 0
  rw [add_sub_cancel] at this
  rw [this, covCoeff_zero]

/-- **`HData` for `H₀`.** -/
theorem hdata_H0 {K : Construction N ε} {W0 : LocalAction N c Cj} {r rb : ℝ} (hrb : 0 < rb)
    {Ustar : Field ℤ (SU N) → Field ℤ (SU N)} {Cst Lst : Field ℤ (SU N) → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ}
    (hfam : M2.IsCritFamZ K W0 r rb Ustar Cst Lst)
    (hBZ0 : ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ M2.CritCoeff.BoundZ K W0 r rb 0 c₁ C₁)
    (hsym : ∀ p q, critHessZ K W0 1 (Ustar 1) p q = critHessZ K W0 1 (Ustar 1) q p) :
    ∃ M ν cH c₁ : ℝ, Lib.Resolvent.HData (dC (N := N) K.b) (SdC K.b N) (critHessZ K W0 1 (Ustar 1)) M ν cH c₁ := by
  have hb : 0 < K.b := lt_of_lt_of_le (by norm_num) K.three_le_b
  have hN : 0 < N := lt_of_lt_of_le (by norm_num) K.two_le_N
  have h1 : ∀ f, absSU ((1 : Field ℤ (SU N)) f) < rb := fun f => by
    rw [Pi.one_apply, Lib.SUChart.absSU_one' hN]; exact hrb
  obtain ⟨cn, Cn, hcn, hBn⟩ := hBZ0
  obtain ⟨c0, hc0, hpos⟩ := (hfam 1 fun f => (h1 f).le).1.2.1
  have hS := erows_dC (N := N) hb
  have hSd : 0 ≤ SdC K.b N (2 * (cn / 2)) := (hS _ (by positivity)).1
  refine ⟨|Cn|, cn / 2, c0, |Cn| * SdC K.b N (2 * (cn / 2)) + c0, ⟨pDist_dC K.b, hS, hsym, abs_nonneg _,
    half_pos hcn, fun p q => ?_, hc0, fun s x => ?_, by linarith [mul_nonneg (abs_nonneg Cn) hSd],
    by linarith [mul_nonneg (abs_nonneg Cn) hSd]⟩⟩
  · have h := coeff0_abs_le hcn.le ((hBn Ustar Cst Lst hfam 1 h1).2 p q).1
    rw [show 2 * (cn / 2) = cn by ring]
    exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
  · classical
    set a : FreeLinkZ K.b N →₀ ℝ := Finsupp.onFinset s (fun p => if p ∈ s then x p else 0)
      (fun p hp => by by_contra h; simp [h] at hp) with ha
    have key : ∀ g : FreeLinkZ K.b N → ℝ → ℝ, (∀ p, g p 0 = 0) → a.sum g = ∑ p ∈ s, g p (x p) := by
      intro g hg
      rw [ha, Finsupp.onFinset_sum _ hg]
      exact Finset.sum_congr rfl fun p hp => by simp [hp]
    have h := hpos a
    have inner : ∀ p, (a.sum fun p' y => x p * critHessZ K W0 1 (Ustar 1) p p' * y) =
        ∑ q ∈ s, x p * critHessZ K W0 1 (Ustar 1) p q * x q := fun p => key _ fun _ => by ring
    rw [key (fun _ x => x ^ 2) (fun _ => by ring),
      key (fun p x => a.sum fun p' y => x * critHessZ K W0 1 (Ustar 1) p p' * y) (fun p => by simp)] at h
    simpa only [inner] using h

/-- **The circle.** -/
theorem exists_circle {lo hi cH c₁ : ℝ} (hlo : 0 < lo) (hcH : 0 < cH) (hcc : cH ≤ c₁) :
    ∃ c' ρ : ℝ, 0 < ρ ∧ ρ < c' ∧ (∀ z : ℂ, ρ ≤ ‖z - c'‖ → c₁ - cH / 2 ≤ ‖z - c₁‖) ∧
      Metric.closedBall (c' : ℂ) ρ ⊆ {z | 0 < z.re} ∧ ∀ x ∈ Set.Icc lo hi, dist (x : ℂ) (c' : ℂ) < ρ := by
  set m := min (cH / 2) lo / 2 with hm
  set Mx := max (2 * c₁) hi + 1 with hMx
  have hm0 : 0 < m := by positivity
  have hm1 : m ≤ cH / 4 := by
    have := min_le_left (cH / 2) lo; rw [hm]; linarith
  have hm2 : m < lo := by
    have := min_le_right (cH / 2) lo; rw [hm]; linarith
  have hM1 : 2 * c₁ + 1 ≤ Mx := by have := le_max_left (2 * c₁) hi; rw [hMx]; linarith
  have hM2 : hi < Mx := by have := le_max_right (2 * c₁) hi; rw [hMx]; linarith
  refine ⟨(m + Mx) / 2, (Mx - m) / 2, by linarith, by linarith, fun z hz => ?_, fun z hz => ?_, fun x hx => ?_⟩
  · by_contra hlt
    push Not at hlt
    have h1 : ‖((c₁ : ℝ) : ℂ) - (((m + Mx) / 2 : ℝ) : ℂ)‖ = |c₁ - (m + Mx) / 2| := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have h2 := norm_sub_le_norm_sub_add_norm_sub z ((c₁ : ℝ) : ℂ) (((m + Mx) / 2 : ℝ) : ℂ)
    rw [h1] at h2
    have h3 : |c₁ - (m + Mx) / 2| ≤ (Mx - m) / 2 - (c₁ - cH / 2) := by
      rw [abs_le]; constructor <;> linarith
    linarith
  · simp only [Set.mem_setOf_eq]
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have h1 := Complex.abs_re_le_norm (z - (((m + Mx) / 2 : ℝ) : ℂ))
    rw [Complex.sub_re, Complex.ofReal_re] at h1
    have h2 := neg_abs_le (z.re - (m + Mx) / 2)
    linarith
  · rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [hx.1, hx.2]

/-- **The insertions into `𝒞⁻¹` decay.** -/
theorem wde_hIns {K : Construction N ε} {W0 : LocalAction N c Cj} {r rb : ℝ} (hrb : 0 < rb)
    {Ustar : Field ℤ (SU N) → Field ℤ (SU N)} {Cst Lst : Field ℤ (SU N) → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ}
    (hfam : M2.IsCritFamZ K W0 r rb Ustar Cst Lst) {j : ℕ}
    (hBZ : ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ M2.CritCoeff.BoundZ K W0 r rb j c₁ C₁) (X : Lie N) (hX : ‖X‖ = 1) :
    WDE (fun p q => (hIns K W0 Ustar (magA1 X) j p q : ℂ)) := by
  have hN : 0 < N := lt_of_lt_of_le (by norm_num) K.two_le_N
  have h1 : ∀ f, absSU ((1 : Field ℤ (SU N)) f) < rb := fun f => by
    rw [Pi.one_apply, Lib.SUChart.absSU_one' hN]; exact hrb
  obtain ⟨cn, Cn, hcn, hBn⟩ := hBZ
  obtain ⟨Mj, -, hMj⟩ := Lib.Taylor.abs_insert_le (N := N) (half_pos hcn) j 1
  refine ⟨1 * j, |Cn| * Mj, cn / 2, half_pos hcn, fun p q => ?_⟩
  have h2 := Lib.Misc.coeff_two_one hcn.le ((hBn Ustar Cst Lst hfam 1 h1).2 p q).1
  have h3 := hMj h2 zero_le_one (Lib.Taylor.norm_magA1_le_CriticalField X hX)
  rw [Complex.norm_real, Real.norm_eq_abs]
  refine h3.trans (le_of_eq ?_)
  rw [abs_mul, abs_of_pos (Real.exp_pos _), one_pow, mul_one]
  simp only [xw, dC]
  ring

end YMFlow.M2.Proofs.CriticalField
