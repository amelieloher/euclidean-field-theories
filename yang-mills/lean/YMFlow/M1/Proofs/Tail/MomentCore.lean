module

public import YMFlow.M1.Proofs.Tail.Wsum
public import YMFlow.M1.Proofs.Tail.Pair
import YMFlow.Lib.Gaussian.Gaussian05
import YMFlow.Lib.SUChart.SUChart03
import YMFlow.Lib.SUChart.SUChart06

/-!
# The exponential moment of all plaquettes (helper of Tail, Step 1, (e.moment))

For an admissible energy `H` with coefficient `α` on a torus `Λ` and the law `μ` with density `e^{-H}`:
`∫ exp((c/2) α Σ_p min{|U(p)|², τ|U(p)|}) dμ ≤ exp(C₁ |Λ| log α)`, where `C₁` depends only on the
constants. Numerator: (e.largetwo). Denominator: the fields with `|U_e| ≤ r = r₀ α^{-1/2}`, paired with
their inverses (`pair_lower`), on which `H - H(1) = S - S(1)` by (iv).
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace YMFlow.M1.Tail

open YMFlow

variable {N : ℕ}

/-- `Σ_p min{|U(p)|², τ|U(p)|}`. -/
def psum {L : ℕ+} (τ : ℝ) (U : Field (Torus L) (SU N)) : ℝ :=
  ∑ p : Plaq (Torus L), min (absSU (hol U p) ^ 2) (τ * absSU (hol U p))

theorem psum_nonneg {L : ℕ+} {τ : ℝ} (hτ : 0 ≤ τ) (U : Field (Torus L) (SU N)) : 0 ≤ psum τ U :=
  Finset.sum_nonneg fun _ _ => le_min (sq_nonneg _) (mul_nonneg hτ (Real.sqrt_nonneg _))

theorem abs4 (hprod : ∀ V W : SU N, absSU (V * W) ≤ absSU V + absSU W)
    (hinvabs : ∀ V : SU N, absSU V⁻¹ = absSU V) (a b c d : SU N) :
    absSU (a * b * c⁻¹ * d⁻¹) ≤ absSU a + absSU b + absSU c + absSU d := by
  have h1 := hprod (a * b * c⁻¹) d⁻¹
  have h2 := hprod (a * b) c⁻¹
  have h3 := hprod a b
  rw [hinvabs] at h1 h2
  linarith

theorem hol_le (hprod : ∀ V W : SU N, absSU (V * W) ≤ absSU V + absSU W)
    (hinvabs : ∀ V : SU N, absSU V⁻¹ = absSU V) {L : ℕ+} {U : Field (Torus L) (SU N)} {r : ℝ}
    (hU : ∀ e, absSU (U e) ≤ r) (p : Plaq (Torus L)) : absSU (hol U p) ≤ 4 * r := by
  have := abs4 hprod hinvabs (U (p.1, p.2.1.1)) (U (p.1 + unit p.2.1.1, p.2.1.2))
    (U (p.1 + unit p.2.1.2, p.2.1.1)) (U (p.1, p.2.1.2))
  have e : hol U p = U (p.1, p.2.1.1) * U (p.1 + unit p.2.1.1, p.2.1.2) *
    (U (p.1 + unit p.2.1.2, p.2.1.1))⁻¹ * (U (p.1, p.2.1.2))⁻¹ := rfl
  rw [e]
  linarith [hU (p.1, p.2.1.1), hU (p.1 + unit p.2.1.1, p.2.1.2), hU (p.1 + unit p.2.1.2, p.2.1.1),
    hU (p.1, p.2.1.2)]

/-- The numerator: `exp((c/2)α Σ_p ψ) e^{-(H - H(1))} ≤ e^{|Λ|}`. -/
theorem numer_le {c C : ℝ} {Cj : ℕ → ℝ} {L : ℕ+} {α : ℝ} {H : Field (Torus L) (SU N) → ℝ}
    (d : AdmissibleData N c C Cj L α H) (U : Field (Torus L) (SU N)) :
    c / 2 * α * psum d.τ U - (H U - H 1) ≤ (Fintype.card (Pt (Torus L)) : ℝ) := by
  have hc : 0 < c := d.W.c_pos
  have hα : 1 ≤ α := by linarith [d.three_le]
  have h2 := d.large_two U
  have hp : 0 ≤ psum d.τ U := psum_nonneg (Lib.Gaussian.tau_lower d).1.le U
  have hαc : α ^ (-c) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hα (by linarith)
  have hcard : (0 : ℝ) ≤ Fintype.card (Pt (Torus L)) := Nat.cast_nonneg _
  have : c * α * psum d.τ U = c * α * ∑ p, min (absSU (hol U p) ^ 2) (d.τ * absSU (hol U p)) := rfl
  have hcαp : 0 ≤ c / 2 * α * psum d.τ U := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hαc hcard]

theorem card_link (L : ℕ+) :
    Fintype.card (Link (Torus L)) = 4 * Fintype.card (Pt (Torus L)) := by
  rw [Fintype.card_prod, Fintype.card_fin, mul_comm]

/-- On the fields with `|U_e| ≤ r₀ α^{-1/2}`: `h(U) + h(U⁻¹) ≤ 2K`, `h = H - H(1)`. -/
theorem pair_bound {c C : ℝ} {Cj : ℕ → ℝ} {L : ℕ+} {α : ℝ} {H : Field (Torus L) (SU N) → ℝ}
    (d : AdmissibleData N c C Cj L α H) (hN : 0 < N)
    (hprod : ∀ V W : SU N, absSU (V * W) ≤ absSU V + absSU W)
    (hinvabs : ∀ V : SU N, absSU V⁻¹ = absSU V) {Clog : ℝ} (hClog : 0 ≤ Clog)
    (hlog : ∀ V : SU N, ∃ A : Lie N, expSU A = V ∧ ‖A‖ ≤ Clog * absSU V)
    (hCj0 : 0 ≤ Cj 0) (hCj2 : 0 ≤ Cj 2) {r₀ : ℝ} (hr₀ : 0 < r₀) (hr₀c : 4 * r₀ ≤ c)
    (U : Field (Torus L) (SU N)) (hU : U ∈ smallSet (N := N) L (r₀ / Real.sqrt α)) :
    (H U - H 1) + (H (invField U) - H 1) ≤
      2 * ((Fintype.card (Pt (Torus L)) : ℝ) * (Cj 2 * Clog ^ 2 * r₀ ^ 2) +
        Fintype.card (Link (Torus L))) := by
  have hα : 0 < α := by linarith [d.three_le]
  have hα1 : 1 ≤ α := by linarith [d.three_le]
  have hs : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  set r := r₀ / Real.sqrt α with hr
  have hr0 : 0 < r := div_pos hr₀ hs
  choose A hA using fun e => hlog (U e)
  have hUA : U = expField A := funext fun e => (hA e).1.symm
  have hιA : invField U = expField (-A) := by
    funext e
    simp only [invField, expField, Pi.neg_apply, Lib.SUChart.expSU_neg, (hA e).1]
  have hAn : ∀ e, ‖A e‖ ≤ Clog * r := fun e => (hA e).2.trans (mul_le_mul_of_nonneg_left (hU e) hClog)
  -- all plaquettes are small
  obtain ⟨hτ0, hτ⟩ := Lib.Gaussian.tau_lower d
  have h4r : 4 * r ≤ d.τ := by
    calc 4 * r = 4 * r₀ / Real.sqrt α := by rw [hr]; ring
      _ ≤ c / Real.sqrt α := by gcongr
      _ ≤ d.τ := hτ
  have hsmall : ∀ V : Field (Torus L) (SU N), (∀ e, absSU (V e) ≤ r) → ∀ p, absSU (hol V p) ≤ d.τ :=
    fun V hV p => (hol_le hprod hinvabs hV p).trans h4r
  obtain ⟨k, hk⟩ := d.HS_const
  have hkU := hk U (hsmall U hU)
  have hkI := hk (invField U) (hsmall _ fun e => by simp only [invField, hinvabs]; exact hU e)
  have hk1 := hk 1 (hsmall 1 fun e => by simp only [Pi.one_apply, Lib.SUChart.absSU_one' hN]; exact hr0.le)
  have hE1 : ∑ X, d.E X 1 = 0 := Finset.sum_eq_zero fun X _ => d.E_flat X
  have hEU := abs_sum_E_le d U
  have hEI := abs_sum_E_le d (invField U)
  have hαc : α ^ (-1 - c) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hα1 (by linarith [d.W.c_pos])
  have hl0 : (0 : ℝ) ≤ Fintype.card (Link (Torus L)) := Nat.cast_nonneg _
  have hW := W_second_diff d.W hCj0 hCj2 A (mul_nonneg hClog hr0.le) hAn
  rw [← hUA, ← hιA] at hW
  have hαρ : α * (Clog * r) ^ 2 = Clog ^ 2 * r₀ ^ 2 := by
    rw [hr, mul_pow, div_pow, Real.sq_sqrt hα.le]; field_simp
  have hcard : (0 : ℝ) ≤ Fintype.card (Pt (Torus L)) := Nat.cast_nonneg _
  have hWα : α * (d.W.onTorus U + d.W.onTorus (invField U) - 2 * d.W.onTorus (1 : Field (Torus L) (SU N))) ≤
      (Fintype.card (Pt (Torus L)) : ℝ) * (2 * (Cj 2 * Clog ^ 2 * r₀ ^ 2)) := by
    have := (le_abs_self _).trans hW
    calc α * (d.W.onTorus U + d.W.onTorus (invField U) - 2 * d.W.onTorus (1 : Field (Torus L) (SU N)))
        ≤ α * ((Fintype.card (Pt (Torus L)) : ℝ) * (2 * (Cj 2 * (Clog * r) ^ 2))) :=
          mul_le_mul_of_nonneg_left this hα.le
      _ = (Fintype.card (Pt (Torus L)) : ℝ) * (2 * (Cj 2 * (α * (Clog * r) ^ 2))) := by ring
      _ = _ := by rw [hαρ]; ring
  have hEU' : ∑ X, d.E X U ≤ Fintype.card (Link (Torus L)) :=
    ((le_abs_self _).trans hEU).trans (by nlinarith)
  have hEI' : ∑ X, d.E X (invField U) ≤ Fintype.card (Link (Torus L)) :=
    ((le_abs_self _).trans hEI).trans (by nlinarith)
  nlinarith

/-- The denominator: `∫ e^{-(H - H(1))} d(Haar) ≥ Haar(B) e^{-K}`. -/
theorem denom_lower {c C : ℝ} {Cj : ℕ → ℝ} {L : ℕ+} {α : ℝ} {H : Field (Torus L) (SU N) → ℝ}
    (d : AdmissibleData N c C Cj L α H) (hN : 0 < N)
    (hprod : ∀ V W : SU N, absSU (V * W) ≤ absSU V + absSU W)
    (hinvabs : ∀ V : SU N, absSU V⁻¹ = absSU V) {Clog : ℝ} (hClog : 0 ≤ Clog)
    (hlog : ∀ V : SU N, ∃ A : Lie N, expSU A = V ∧ ‖A‖ ≤ Clog * absSU V)
    (hinv : (haarSU N).map (·⁻¹) = haarSU N)
    (hCj0 : 0 ≤ Cj 0) (hCj2 : 0 ≤ Cj 2) {r₀ : ℝ} (hr₀ : 0 < r₀) (hr₀c : 4 * r₀ ≤ c) :
    haarField L (smallSet (N := N) L (r₀ / Real.sqrt α)) *
        ENNReal.ofReal (Real.exp (-((Fintype.card (Pt (Torus L)) : ℝ) * (Cj 2 * Clog ^ 2 * r₀ ^ 2) +
          Fintype.card (Link (Torus L))))) ≤
      ∫⁻ U, ENNReal.ofReal (Real.exp (-(H U - H 1))) ∂haarField L := by
  have hB : MeasurableSet (smallSet (N := N) L (r₀ / Real.sqrt α)) := by
    rw [smallSet_eq]
    exact MeasurableSet.univ_pi fun _ => measurableSet_le Lib.Gaussian.measurable_absSU measurable_const
  have hιB : invField ⁻¹' smallSet (N := N) L (r₀ / Real.sqrt α) = smallSet L (r₀ / Real.sqrt α) := by
    ext U; simp [smallSet, invField, hinvabs]
  have hh : Measurable fun U => H U - H 1 := d.continuous.measurable.sub measurable_const
  exact pair_lower (haarField L) (measurable_invField L) (map_invField hinv L) hB hιB hh
    fun U hU => pair_bound d hN hprod hinvabs hClog hlog hCj0 hCj2 hr₀ hr₀c U hU

end YMFlow.M1.Tail
