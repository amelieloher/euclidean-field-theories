module

public import Phi44.Proofs.S9.Moment.Calculus
public import Phi44.Proofs.S9.Moment.Energy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The second-moment recurrence and its finite-volume maximum principle. -/

public section

open MeasureTheory

namespace Phi44.Proofs.Moment

variable {X : Type} [DecidableEq X]

/-- The constant in the recurrence at paper line 2735 for absolute mass and field bounds (L). -/
noncomputable def recurrenceConstant (g L : ℝ) : ℝ :=
  (1 + L ^ 2 + (11 + L) ^ 2 / (4 * g)) / 2

theorem recurrenceConstant_nonneg {g L : ℝ} (hg : 0 < g) :
    0 ≤ recurrenceConstant g L := by
  unfold recurrenceConstant
  positivity

private theorem abs_mul_le_sq (a b : ℝ) : |a * b| ≤ a ^ 2 + b ^ 2 := by
  rw [abs_mul]
  nlinarith only [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b, sq_nonneg a, sq_nonneg b]

private theorem integrable_mul_of_sq {α : Type} [MeasurableSpace α] {μ : Measure α}
    {f k : α → ℝ} (hf : Measurable f) (hk : Measurable k)
    (hf2 : Integrable (fun z => f z ^ 2) μ) (hk2 : Integrable (fun z => k z ^ 2) μ) :
    Integrable (fun z => f z * k z) μ :=
  (hf2.add hk2).mono' (hf.mul hk).aestronglyMeasurable
    (ae_of_all _ fun z => by simpa only [Real.norm_eq_abs, Pi.add_apply] using abs_mul_le_sq (f z) (k z))

private theorem bond_le (s a b : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    s * a * b ≤ 2 * a ^ 2 + b ^ 2 / 8 := by
  have hh : s * a * b ≤ |a| * |b| := by
    calc
      s * a * b = s * (a * b) := mul_assoc _ _ _
      _ ≤ s * |a * b| := mul_le_mul_of_nonneg_left (le_abs_self _) hs.1
      _ ≤ |a * b| := mul_le_of_le_one_left (abs_nonneg _) hs.2
      _ = _ := abs_mul _ _
  have hh' : |a| * |b| ≤ 2 * a ^ 2 + b ^ 2 / 8 := by
    nlinarith only [sq_nonneg (4 * |a| - |b|), sq_abs a, sq_abs b]
  exact hh.trans hh'

private theorem single_site_le {g L : ℝ} (hg : 0 < g) (_hL : 0 ≤ L)
    (lam h a : ℝ) (hlam : |lam| ≤ L) (hh : |h| ≤ L) :
    19 * a ^ 2 - (11 + L) ^ 2 / (4 * g) ≤ g * a ^ 4 + (8 + lam) * a ^ 2 ∧
      h * a ≤ a ^ 2 + L ^ 2 := by
  constructor
  · have hb := mul_le_mul_of_nonneg_right ((abs_le.mp hlam).1) (sq_nonneg a)
    have hs : 0 ≤ g * (a ^ 2 - (11 + L) / (2 * g)) ^ 2 := by positivity
    have he : g * (a ^ 2 - (11 + L) / (2 * g)) ^ 2 =
        g * a ^ 4 - (11 + L) * a ^ 2 + (11 + L) ^ 2 / (4 * g) := by
      field_simp
      ring
    rw [he] at hs
    linarith only [hb, hs]
  · have hs : h ^ 2 ≤ L ^ 2 := by
      rw [← sq_abs h]
      exact pow_le_pow_left₀ (abs_nonneg _) hh 2
    nlinarith only [hs, sq_nonneg (a - h), sq_nonneg a, sq_nonneg L]

theorem second_moment_recurrence (e : Fin 4 → X ≃ X) (U : Finset X) {g L : ℝ}
    (hg : 0 < g) (hL : 0 ≤ L) (D : SiteData X) (η : X → ℝ)
    (hD : ∀ x, |D.mass x| ≤ L ∧ |D.field x| ≤ L)
    (hb : ∀ x k, D.bond x k ∈ Set.Icc (0 : ℝ) 1)
    (μ : Measure (U → ℝ)) (hμ : μ = volume.tilted fun z => -energy e U g D (extendSpins U η z))
    (hprob : IsProbabilityMeasure μ)
    (hi : ∀ x : X, ∀ n : ℕ, Integrable (fun z => extendSpins U η z x ^ n) μ)
    (x : U) :
    (∫ z, extendSpins U η z x ^ 2 ∂μ) ≤ recurrenceConstant g L + 1 / 16 *
      ∑ k, ((∫ z, extendSpins U η z (e k x) ^ 2 ∂μ) +
        ∫ z, extendSpins U η z ((e k).symm x) ^ 2 ∂μ) := by
  let a (y : X) (z : U → ℝ) := extendSpins U η z y
  let P (k : Fin 4) (z : U → ℝ) := D.bond x k * (a x z * a (e k x) z) +
    D.bond ((e k).symm x) k * (a x z * a ((e k).symm x) z)
  let R (k : Fin 4) (z : U → ℝ) := a (e k x) z ^ 2 + a ((e k).symm x) z ^ 2
  let Q (z : U → ℝ) := g * a x z ^ 4 + (8 + D.mass x) * a x z ^ 2 -
    D.field x * a x z - ∑ k, P k z
  let c := L ^ 2 + (11 + L) ^ 2 / (4 * g)
  have ha (z : U → ℝ) : a x z = z x := by simp only [a, extendSpins, x.property, dite_true, Subtype.eta]
  have hi₁ : Integrable (a x) μ := by simpa only [pow_one] using hi x 1
  have hp (k : Fin 4) : Integrable (P k) μ := by
    have hp' (y : X) := integrable_mul_of_sq (continuous_extendSpins U η x).measurable
      (continuous_extendSpins U η y).measurable (hi x 2) (hi y 2)
    exact ((hp' _).const_mul _).add ((hp' _).const_mul _)
  have hq : Integrable Q μ :=
    (((hi x 4).const_mul _).add ((hi x 2).const_mul _)).sub (hi₁.const_mul _) |>.sub
      (integrable_finsetSum _ fun k _ => hp k)
  have hqmean : ∫ z, Q z ∂μ = 1 := by
    rw [hμ] at hprob hi₁ hq ⊢
    refine integral_coordinate_force x (continuous_energy e U g D η).measurable
      hprob (by convert hi₁ using 1; funext z; exact (ha z).symm) hq fun z => ?_
    refine ⟨_, ?_, hasDerivAt_energy e U g D η z x⟩
    simp only [Q, P, ha, mul_sub, mul_add, Finset.mul_sum]
    simp only [a]
    ring_nf
  have hpoint (z : U → ℝ) : 2 * a x z ^ 2 - c - (1 / 8) * ∑ k, R k z ≤ Q z := by
    have hb' (k : Fin 4) : P k z ≤ 4 * a x z ^ 2 + (1 / 8) * R k z := by
      have h₁ := bond_le _ (a x z) (a (e k x) z) (hb x k)
      have h₂ := bond_le _ (a x z) (a ((e k).symm x) z) (hb ((e k).symm x) k)
      dsimp only [P, R]
      simp only [mul_assoc] at h₁ h₂
      linarith only [h₁, h₂]
    have hs := Finset.sum_le_sum (s := Finset.univ) fun k _ => hb' k
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum] at hs
    obtain ⟨hm, hh⟩ := single_site_le hg hL (D.mass x) (D.field x) (a x z)
      (hD x).1 (hD x).2
    dsimp only [Q, c]
    linarith only [hm, hh, hs]
  have hR (k : Fin 4) : Integrable (R k) μ := (hi _ 2).add (hi _ 2)
  have hRs := integrable_finsetSum (μ := μ) Finset.univ fun k _ => hR k
  have h2 : Integrable (fun z => 2 * a x z ^ 2) μ := (hi x 2).const_mul 2
  let : IsProbabilityMeasure μ := hprob
  have hint := integral_mono ((h2.sub (integrable_const c)).sub (hRs.const_mul (1 / 8))) hq hpoint
  have he := integral_sub (h2.sub (integrable_const c)) (hRs.const_mul (1 / 8))
  have he' := integral_sub h2 (integrable_const c)
  simp only [Pi.sub_apply] at he he'
  change (∫ z, 2 * a x z ^ 2 - c - (1 / 8) * (∑ k, R k z) ∂μ) ≤
    (∫ z, Q z ∂μ) at hint
  rw [he, he', integral_const_mul, integral_const_mul,
    integral_const, probReal_univ, one_smul, integral_finsetSum _ (fun k _ => hR k),
    hqmean] at hint
  have hRi (k : Fin 4) : (∫ z, R k z ∂μ) =
      (∫ z, a (e k x) z ^ 2 ∂μ) + ∫ z, a ((e k).symm x) z ^ 2 ∂μ :=
    integral_add (hi _ 2) (hi _ 2)
  simp_rw [hRi] at hint
  unfold recurrenceConstant
  dsimp only [c] at hint
  linarith only [hint]

theorem le_supersolution (e : Fin 4 → X ≃ X) (U : Finset X) (C : ℝ) (m u : X → ℝ)
    (hm : ∀ x ∈ U, m x ≤ C + 1 / 16 * ∑ k, (m (e k x) + m ((e k).symm x)))
    (hu : ∀ x ∈ U, C + 1 / 16 * ∑ k, (u (e k x) + u ((e k).symm x)) ≤ u x)
    (hExt : ∀ x ∈ U, ∀ k, (e k x ∉ U → m (e k x) ≤ u (e k x)) ∧
      ((e k).symm x ∉ U → m ((e k).symm x) ≤ u ((e k).symm x))) :
    ∀ x ∈ U, m x ≤ u x := by
  intro x hx
  by_contra hn
  obtain ⟨y, hy, hmax⟩ := Finset.exists_max_image U (fun x => m x - u x) ⟨x, hx⟩
  have hpos : 0 < m y - u y := (sub_pos.mpr (lt_of_not_ge hn)).trans_le (hmax x hx)
  have hop (k : Fin 4) :
      m (e k y) - u (e k y) ≤ m y - u y ∧
      m ((e k).symm y) - u ((e k).symm y) ≤ m y - u y := by
    constructor
    · by_cases hk : e k y ∈ U
      · exact hmax _ hk
      · exact (sub_nonpos.mpr ((hExt y hy k).1 hk)).trans hpos.le
    · by_cases hk : (e k).symm y ∈ U
      · exact hmax _ hk
      · exact (sub_nonpos.mpr ((hExt y hy k).2 hk)).trans hpos.le
  have hs (k : Fin 4) : m (e k y) + m ((e k).symm y) -
      (u (e k y) + u ((e k).symm y)) ≤ 2 * (m y - u y) := by
    have h := hop k
    linarith only [h.1, h.2]
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun k _ => hs k
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  norm_num at hsum
  linarith only [hpos, hm y hy, hu y hy, hsum]

end Phi44.Proofs.Moment
