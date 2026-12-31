module

public import Phi44.Proofs.S12.Transfers.Unweighted
public import Phi44.Proofs.S12.Transfers.Posterior
public import Phi44.Statements.S12.TransferMeanSquare

/-!
# Unweighted estimate for the tuned transfer

Lemma 12.2 implies the array bound in Proposition 12.3, paper
lines 4070–4074, including almost-everywhere measurable input arrays.
-/

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal Matrix

namespace Phi44.Proofs.Transfers

/-- The two extended scales at the spin link agree, and all extended scales
are positive. -/
public theorem extEll_pos (Ch : ObservationChain) (e : ℕ) : 0 < Ch.extEll e := by
  cases e with
  | zero => exact zero_lt_one
  | succ e => exact pow_pos (by exact_mod_cast Ch.b_pos) e

private theorem sq_sum_real {I : Type*} [Fintype I] (v : I → ℝ) :
    (∑ i, ‖v i‖ₑ ^ 2) = ENNReal.ofReal (∑ i, v i ^ 2) := by
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
  exact Finset.sum_congr rfl fun i _ => by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]

/-- At fixed terminal field, a uniform upper Hessian bound turns (e.metric)
into a bound by the squared Euclidean norm. -/
public theorem gram_real_bound (Ch : ObservationChain) (J : Ch.LinkFamily)
    (e d : ℕ) (h : e + (d + 1) ≤ Ch.M + 1)
    (φ : TorusField (Ch.extSide (e + (d + 1)))) {B C gi : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hgi : gi ≤ 1)
    (H : Matrix (TorusSite (Ch.extSide (e + (d + 1)))) (TorusSite (Ch.extSide (e + (d + 1)))) ℝ)
    (hH : FormLE H (B • 1))
    (hmetric : ∀ v : TorusField (Ch.extSide (e + (d + 1))),
      ENNReal.ofReal ((Ch.extEll e / Ch.extEll (e + (d + 1))) ^ 2) *
          Ch.transferSq J e (d + 1) h v φ ≤ ENNReal.ofReal ((∑ x, v x ^ 2) +
        C * Real.sqrt (∑ x, v x ^ 2) * Real.sqrt (v ⬝ᵥ (H *ᵥ v) + C * gi * ∑ x, v x ^ 2)))
    (v : TorusField (Ch.extSide (e + (d + 1)))) :
    Ch.transferSq J e (d + 1) h v φ ≤
      ENNReal.ofReal ((1 + C * Real.sqrt (B + C)) * (Ch.extEll (e + (d + 1)) / Ch.extEll e) ^ 2) *
        ∑ x, ‖v x‖ₑ ^ 2 := by
  let n := ∑ x, v x ^ 2
  let r := Ch.extEll e / Ch.extEll (e + (d + 1))
  have hr : 0 < r := div_pos (extEll_pos Ch _) (extEll_pos Ch _)
  have hn : 0 ≤ n := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hform := hH v
  have hn' : v ⬝ᵥ v = n := by simp only [dotProduct, ← sq, n]
  have hform' : v ⬝ᵥ (H *ᵥ v) ≤ B * n := by
    change v ⬝ᵥ (H *ᵥ v) ≤ v ⬝ᵥ ((B • 1) *ᵥ v) at hform
    simpa only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, hn'] using hform
  have hqs : v ⬝ᵥ (H *ᵥ v) + C * gi * n ≤ (B + C) * n := by
    rw [add_mul]
    exact add_le_add hform' (mul_le_mul_of_nonneg_right
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hgi hC) hn)
  have hh : n + C * Real.sqrt n * Real.sqrt (v ⬝ᵥ (H *ᵥ v) + C * gi * n) ≤
      (1 + C * Real.sqrt (B + C)) * n := by
    calc
      _ ≤ n + C * Real.sqrt n * Real.sqrt ((B + C) * n) :=
        add_le_add_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hqs)
          (mul_nonneg hC (Real.sqrt_nonneg _))) n
      _ = n + C * Real.sqrt (B + C) * (Real.sqrt n) ^ 2 := by
        rw [Real.sqrt_mul (add_nonneg hB hC)]
        ring
      _ = _ := by rw [Real.sq_sqrt hn]; ring
  have hmul := (hmetric v).trans (ENNReal.ofReal_le_ofReal hh)
  have hr2 : ENNReal.ofReal (r ^ 2) ≠ 0 := by positivity
  apply (ENNReal.mul_le_mul_iff_right hr2 ENNReal.ofReal_ne_top).mp
  refine hmul.trans_eq ?_
  rw [sq_sum_real, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (sq_nonneg r)]
  congr 1
  dsimp only [r, n]
  field_simp [(extEll_pos Ch e).ne', (extEll_pos Ch (e + (d + 1))).ne']

variable (Ch : ObservationChain)
  (hDom : ∀ e d (h : e + (d + 1) ≤ Ch.M + 1) φ,
      IsProbabilityMeasure (Ch.stepLawUp e (d + 1) h φ) ∧
        ∃ K : ℝ≥0∞, K < ∞ ∧ Ch.stepLawUp e (d + 1) h φ ≤ K • Ch.extLaw e)

include hDom in
/-- Each one-step posterior is absolutely continuous with respect to the
earlier level, which makes the adjoint transfers independent of the input
representative at every positive lag. -/
public theorem stepLaw_ac (i : ℕ) (hi : i ≤ Ch.M) (z : TorusField (Ch.extSide (i + 1))) :
    Ch.stepLaw i hi z ≪ Ch.extLaw i := by
  obtain ⟨K, _, hle⟩ := (hDom i 0 (by omega) z).2
  change (Ch.stepLaw i hi z).bind Measure.dirac ≤ K • Ch.extLaw i at hle
  rw [Measure.bind_dirac] at hle
  exact (Measure.absolutelyContinuous_of_le hle).trans Measure.smul_absolutelyContinuous

include hDom in
public theorem linkUp_congr_ae (J : Ch.LinkFamily) (e : ℕ)
    {κ : Type*} {F G : TorusField (Ch.extSide e) → κ → TorusSite (Ch.extSide e) → ℂ}
    (hFG : F =ᵐ[Ch.extLaw e] G) :
    ∀ d (h : e + d ≤ Ch.M + 1), Ch.linkUp J e d h F =ᵐ[Ch.extLaw (e + d)] Ch.linkUp J e d h G ∧
      (0 < d → Ch.linkUp J e d h F = Ch.linkUp J e d h G) := by
  intro d
  induction d with
  | zero => exact fun _ => ⟨hFG, fun hd => (Nat.lt_irrefl _ hd).elim⟩
  | succ d ih =>
    intro h
    have heq : Ch.linkUp J e (d + 1) h F = Ch.linkUp J e (d + 1) h G := by
      funext φ x y
      simp only [ObservationChain.linkUp, ObservationChain.linkStepExt]
      apply integral_congr_ae
      filter_upwards [(stepLaw_ac Ch hDom (e + d) (by omega) φ).ae_eq (ih (by omega)).1] with ψ hp
      rw [hp]
    exact ⟨heq.eventuallyEq, fun _ => heq⟩

include hDom in
public theorem condSqUp_congr_ae (e : ℕ) {F G : TorusField (Ch.extSide e) → ℝ≥0∞}
    (hFG : F =ᵐ[Ch.extLaw e] G) :
    ∀ d (h : e + d ≤ Ch.M + 1), Ch.condSqUp e d h F =ᵐ[Ch.extLaw (e + d)] Ch.condSqUp e d h G ∧
      (0 < d → Ch.condSqUp e d h F = Ch.condSqUp e d h G) := by
  intro d
  induction d with
  | zero => exact fun _ => ⟨hFG, fun hd => (Nat.lt_irrefl _ hd).elim⟩
  | succ d ih =>
    intro h
    have heq : Ch.condSqUp e (d + 1) h F = Ch.condSqUp e (d + 1) h G := by
      funext φ
      simp only [ObservationChain.condSqUp]
      exact lintegral_congr_ae ((stepLaw_ac Ch hDom (e + d) (by omega) φ).ae_eq (ih (by omega)).1)
    exact ⟨heq.eventuallyEq, fun _ => heq⟩

include hDom in
/-- The unweighted row estimate for input entries in the marginal space
of square-integrable observables. -/
public theorem unweighted_memLp (J : Ch.LinkFamily)
    (hK : ∀ i (hi : i ≤ Ch.M), Measurable (Ch.stepLaw i hi))
    (hp : ∀ i (hi : i ≤ Ch.M) y, IsProbabilityMeasure (Ch.stepLaw i hi y))
    (hJ : ∀ i ≤ Ch.M, ∀ u v,
      Measurable (fun p : TorusField (Ch.extSide (i + 1)) × TorusField (Ch.extSide i) =>
        J i p.1 p.2 u v))
    (e d : ℕ) (h : e + (d + 1) ≤ Ch.M + 1)
    (F : TorusField (Ch.extSide e) → TorusSite (Ch.extSide e) → ℂ)
    (hF : ∀ i, MemLp (fun φ => F φ i) 2 (Ch.extLaw e))
    (hI : ∀ (G : TorusField (Ch.extSide e) → TorusSite (Ch.extSide e) → ℂ),
      (∀ i, MemLp (fun ψ => G ψ i) 2 (Ch.extLaw e)) →
      ∀ d' (h' : e + (d' + 1) ≤ Ch.M + 1) φ y,
        Integrable (fun ψ => ∑ i, (J (e + d') φ ψ i y : ℂ) *
          Ch.linkUp J e d' (by omega) (fun η (_ : Unit) => G η) ψ () i)
          (Ch.stepLaw (e + d') (by omega) φ))
    (φ : TorusField (Ch.extSide (e + (d + 1)))) (K : ℝ≥0∞)
    (hGram : ∀ v, gramC Ch J e (d + 1) h v φ ≤ K * vectorSq v) :
    vectorSq (Ch.linkUp J e (d + 1) h (fun ψ (_ : Unit) => F ψ) φ ()) ≤
      K * Ch.condSqUp e (d + 1) h (fun ψ => vectorSq (F ψ)) φ := by
  let G (ψ : TorusField (Ch.extSide e)) (i : TorusSite (Ch.extSide e)) :=
    (hF i).aestronglyMeasurable.mk (fun ψ => F ψ i) ψ
  have hG (i : TorusSite (Ch.extSide e)) :
      (fun ψ => F ψ i) =ᵐ[Ch.extLaw e] fun ψ => G ψ i :=
    (hF i).aestronglyMeasurable.ae_eq_mk
  have hGG : F =ᵐ[Ch.extLaw e] G := (ae_all_iff.2 hG).mono fun _ hh => funext hh
  have hGm (i : TorusSite (Ch.extSide e)) : Measurable (fun ψ => G ψ i) :=
    (hF i).aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hGp (i : TorusSite (Ch.extSide e)) : MemLp (fun ψ => G ψ i) 2 (Ch.extLaw e) :=
    (hF i).ae_eq (hG i)
  have hS : (fun ψ => vectorSq (F ψ)) =ᵐ[Ch.extLaw e] fun ψ => vectorSq (G ψ) :=
    hGG.mono fun _ hx => congrArg vectorSq hx
  have hA : (fun ψ (_ : Unit) => F ψ) =ᵐ[Ch.extLaw e] (fun ψ (_ : Unit) => G ψ) :=
    hGG.mono fun _ hx => funext fun _ => hx
  rw [(linkUp_congr_ae Ch hDom J e hA (d + 1) h).2 (by omega),
    (condSqUp_congr_ae Ch hDom e hS (d + 1) h).2 (by omega)]
  exact unweighted_row Ch J hK hp hJ e (d + 1) h _ hGm (hI G hGp) φ K hGram

end Phi44.Proofs.Transfers
