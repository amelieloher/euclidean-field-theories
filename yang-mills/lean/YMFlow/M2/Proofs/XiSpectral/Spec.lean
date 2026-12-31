module

public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Algebra.QuadraticDiscriminant

/-!
# x.xispectral, step 7: the top of the spectrum of a symmetric operator

For a symmetric bounded operator `S` of a real Hilbert space with `⟨Sx,x⟩ ≤ r‖x‖²` for all `x` and
`a‖x‖² < ⟨Sx,x⟩` for some `x ≠ 0` whenever `a < r`, the number `r` is the greatest element of the
spectrum: `λ - S` is coercive for `λ > r` (Lax–Milgram), and `r - S` is not bounded below.
-/

public section

namespace YMFlow.M2.Proofs.XiSpectral

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

omit [CompleteSpace K] in
/-- Cauchy–Schwarz for the form `⟨P·,·⟩` of a positive symmetric operator. -/
private theorem cs_pos (P : K →L[ℝ] K) (hs : ∀ x y, inner ℝ (P x) y = inner ℝ x (P y))
    (hp : ∀ x, 0 ≤ inner ℝ (P x) x) (x y : K) :
    inner ℝ (P x) y ^ 2 ≤ inner ℝ (P x) x * inner ℝ (P y) y := by
  have e : inner ℝ (P y) x = inner ℝ (P x) y := by rw [hs, real_inner_comm]
  have key : ∀ t : ℝ, 0 ≤ inner ℝ (P y) y * (t * t) + (2 * inner ℝ (P x) y) * t +
      inner ℝ (P x) x := by
    intro t
    have h := hp (t • y + x)
    simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right] at h
    rw [e] at h
    nlinarith
  have := discrim_le_zero key
  rw [discrim] at this
  nlinarith

omit [CompleteSpace K] in
/-- `‖Px‖² ≤ ‖P‖ ⟨Px, x⟩` for a positive symmetric operator `P`. -/
private theorem norm_sq_le (P : K →L[ℝ] K) (hs : ∀ x y, inner ℝ (P x) y = inner ℝ x (P y))
    (hp : ∀ x, 0 ≤ inner ℝ (P x) x) (x : K) :
    ‖P x‖ ^ 2 ≤ ‖P‖ * inner ℝ (P x) x := by
  have h1 := cs_pos P hs hp x (P x)
  have h2 : inner ℝ (P (P x)) (P x) ≤ ‖P‖ * ‖P x‖ ^ 2 := by
    calc inner ℝ (P (P x)) (P x) ≤ ‖P (P x)‖ * ‖P x‖ := real_inner_le_norm _ _
      _ ≤ ‖P‖ * ‖P x‖ * ‖P x‖ := by gcongr; exact P.le_opNorm _
      _ = ‖P‖ * ‖P x‖ ^ 2 := by ring
  rw [real_inner_self_eq_norm_sq] at h1
  have hc := hp x
  have hn : 0 ≤ ‖P‖ := norm_nonneg _
  rcases (sq_nonneg ‖P x‖).lt_or_eq with hpos | h0
  · have h3 : (‖P x‖ ^ 2) * (‖P x‖ ^ 2) ≤ (‖P‖ * inner ℝ (P x) x) * ‖P x‖ ^ 2 := by
      calc (‖P x‖ ^ 2) * (‖P x‖ ^ 2) = (‖P x‖ ^ 2) ^ 2 := by ring
        _ ≤ inner ℝ (P x) x * inner ℝ (P (P x)) (P x) := h1
        _ ≤ inner ℝ (P x) x * (‖P‖ * ‖P x‖ ^ 2) := mul_le_mul_of_nonneg_left h2 hc
        _ = (‖P‖ * inner ℝ (P x) x) * ‖P x‖ ^ 2 := by ring
    exact le_of_mul_le_mul_right h3 hpos
  · rw [← h0]
    positivity

/-- An operator `P` with `c‖x‖² ≤ ⟨Px,x⟩`, `c > 0`, is a unit. -/
private theorem isUnit_of_coercive (P : K →L[ℝ] K) {c : ℝ} (hc : 0 < c)
    (h : ∀ x, c * ‖x‖ ^ 2 ≤ inner ℝ (P x) x) : IsUnit P := by
  let B : K →L[ℝ] K →L[ℝ] ℝ := (innerSL ℝ).comp P
  have hB : ∀ u v, B u v = inner ℝ (P u) v := fun _ _ => rfl
  have hcoer : IsCoercive B := ⟨c, hc, fun u => by rw [hB, mul_assoc, ← sq]; exact h u⟩
  let e := hcoer.continuousLinearEquivOfBilin
  have he : ∀ x, e x = P x := fun x =>
    ext_inner_right ℝ fun w => by rw [IsCoercive.continuousLinearEquivOfBilin_apply, hB]
  refine ⟨(ContinuousLinearEquiv.unitsEquiv ℝ K).symm e, ?_⟩
  ext x
  exact he x

/-- **The top of the spectrum.** -/
theorem isGreatest_spectrum (S : K →L[ℝ] K) (hs : ∀ x y, inner ℝ (S x) y = inner ℝ x (S y))
    (r : ℝ) (ha : ∀ x, inner ℝ (S x) x ≤ r * ‖x‖ ^ 2)
    (hb : ∀ a < r, ∃ x, x ≠ 0 ∧ a * ‖x‖ ^ 2 < inner ℝ (S x) x) :
    IsGreatest (spectrum ℝ S) r := by
  have hP : ∀ (l : ℝ) (x : K), (algebraMap ℝ (K →L[ℝ] K) l - S) x = l • x - S x := by
    intro l x
    simp [Algebra.algebraMap_eq_smul_one]
  have hPs : ∀ (l : ℝ) (x y : K), inner ℝ ((algebraMap ℝ (K →L[ℝ] K) l - S) x) y =
      inner ℝ x ((algebraMap ℝ (K →L[ℝ] K) l - S) y) := by
    intro l x y
    rw [hP, hP, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hs]
  have hPx : ∀ (l : ℝ) (x : K), inner ℝ ((algebraMap ℝ (K →L[ℝ] K) l - S) x) x =
      l * ‖x‖ ^ 2 - inner ℝ (S x) x := by
    intro l x
    rw [hP, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  constructor
  · rw [spectrum.mem_iff]
    intro hu
    set P := algebraMap ℝ (K →L[ℝ] K) r - S with hPdef
    obtain ⟨u, hu⟩ := hu
    have hpos : ∀ x, 0 ≤ inner ℝ (P x) x := fun x => by rw [hPx]; linarith [ha x]
    set C := ‖(↑u⁻¹ : K →L[ℝ] K)‖ ^ 2 * ‖P‖ + 1 with hC
    have hC0 : 0 < C := by positivity
    have hkey : ∀ x, ‖x‖ ^ 2 ≤ C * inner ℝ (P x) x := by
      intro x
      have hx : x = (↑u⁻¹ : K →L[ℝ] K) (P x) := by
        rw [← hu]
        exact (congrArg (fun f : K →L[ℝ] K => f x) u.inv_mul).symm
      have h1 : ‖x‖ ≤ ‖(↑u⁻¹ : K →L[ℝ] K)‖ * ‖P x‖ := by
        conv_lhs => rw [hx]
        exact ContinuousLinearMap.le_opNorm _ _
      have h2 : ‖x‖ ^ 2 ≤ ‖(↑u⁻¹ : K →L[ℝ] K)‖ ^ 2 * ‖P x‖ ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h1 2
      have h3 := norm_sq_le P (hPs r) hpos x
      have h4 := hpos x
      calc ‖x‖ ^ 2 ≤ ‖(↑u⁻¹ : K →L[ℝ] K)‖ ^ 2 * (‖P‖ * inner ℝ (P x) x) :=
            h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
        _ ≤ C * inner ℝ (P x) x := by rw [hC]; nlinarith [sq_nonneg ‖(↑u⁻¹ : K →L[ℝ] K)‖]
    obtain ⟨x, hx0, hx⟩ := hb (r - 1 / (2 * C)) (by have : 0 < 1 / (2 * C) := by positivity
                                                    linarith)
    have h5 := hkey x
    rw [hPx] at h5
    have hn : 0 < ‖x‖ ^ 2 := by positivity
    have h6 : C * (r * ‖x‖ ^ 2 - inner ℝ (S x) x) < C * (1 / (2 * C) * ‖x‖ ^ 2) :=
      mul_lt_mul_of_pos_left (by nlinarith) hC0
    have h7 : C * (1 / (2 * C) * ‖x‖ ^ 2) = ‖x‖ ^ 2 / 2 := by field_simp
    linarith
  · intro l hl
    by_contra hlt'
    have hlt := not_le.mp hlt'
    rw [spectrum.mem_iff] at hl
    refine hl (isUnit_of_coercive _ (sub_pos.mpr hlt) fun x => ?_)
    rw [hPx, sub_mul]
    linarith [ha x]

end YMFlow.M2.Proofs.XiSpectral
