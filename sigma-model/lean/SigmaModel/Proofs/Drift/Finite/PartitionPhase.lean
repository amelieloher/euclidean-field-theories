module

public import SigmaModel.Proofs.Drift.Finite.PartitionEnergy
public import SigmaModel.Proofs.Drift.Finite.PartitionKinetic
public import SigmaModel.Proofs.Drift.TorusIntegrals.Integral
import all SigmaModel.Proofs.Drift.TorusIntegrals.Phase
import all SigmaModel.Proofs.Drift.TorusIntegrals.Energy

/-! # Uniform bounds for the pinned torus phase, L2463–L2470 -/

public section

open Finset
open scoped Matrix

namespace SigmaModel.DriftFinite

open DriftTorus

noncomputable section

private theorem tangent_gram_eq {n : ℕ} {V : Type} (v : V → Amb n) (o : V) (t : ℝ) :
    scaledTangentGram o t (fun x y => scaledChord (v x) (v y) t) =
      fun x y => scaledTangent (v o) (v x) (v y) t := by
  funext x y
  unfold scaledTangentGram scaledTangent
  ring

private theorem anchor_eq {V : Type} [Fintype V] [AddCommGroup V] {n : ℕ}
    (T : Periods V) (a : PolyCoef) (p : ℕ × ℕ) (o : V) (v : V → Amb n) (t : ℝ) :
    t ^ p.1 * anchorPoly T univ a p o (fun x y => scaledTangent (v o) (v x) (v y) t) =
      chartAnchor T a p o v t := by
  let G (x y : V) := scaledTangent (v o) (v x) (v y) t
  let m (x : Site 0 0) := shiftedSite T o x
  have he : anchorPoly T univ a p o G =
      (∑ g : Bool × Bool × Bool, ∑ l, pairWeights T a p o g l *
        ∏ i, G (l i).1 (l i).2) / ((univ : Finset (Bool × Bool × Bool)).card : ℝ) -
      affineWeight a p * ((∑ i : Fin 2, (G (m (step 0 0 i)) (m (step 0 0 i)) +
        G (m (-step 0 0 i)) (m (-step 0 0 i)))) / 4) := rfl
  change t ^ p.1 * anchorPoly T univ a p o G = _
  rw [he, show (univ : Finset (Bool × Bool × Bool)).card = 8 by decide]
  unfold chartAnchor chartAnchorAverage chartUnit chartPairPower tangentProduct
  change _ = (∑ g : Bool × Bool × Bool, ∑ l, pairWeights T a p o g l *
      (t ^ p.1 * ∏ i, G (l i).1 (l i).2)) / 8 -
    affineWeight a p * ((∑ i : Fin 2, (t ^ p.1 * (∏ _ : Fin 1, G (m (step 0 0 i))
      (m (step 0 0 i))) + t ^ p.1 * ∏ _ : Fin 1, G (m (-step 0 0 i))
      (m (-step 0 0 i)))) / 4)
  simp only [Fin.prod_univ_one, ← mul_add, mul_left_comm (pairWeights T a p o _ _),
    ← mul_sum, mul_sub, mul_div_assoc]
  ring

theorem phase_eq_chartPhase {s : ℕ} [NeZero s] {n : ℕ} (o : Site s s) (e : Sph n)
    (κ : Lattice → ℝ) (a : PolyCoef) (u : PinnedField o e) (b t : ℝ) :
    phase o e κ a ((u,b),t) =
      chartPhase (Periods.square s s) (kinetic s κ) a
        (fun x => (extendTangent o e u x : Amb n)) (fun x => (u x : Amb n)) b t := by
  let v (x : Site s s) := (extendTangent o e u x : Amb n)
  let M (x y : Site s s) := scaledChord (v x) (v y) t
  change -chartKinetic (kinetic s κ) v t -
      (∑ p ∈ polyOrders, t ^ p.1 * b ^ (1 + p.1 - p.2) *
        ∑ x : Site s s, anchorPoly (Periods.square s s) univ a p x
          (scaledTangentGram x t M)) + b * chartArea (fun x => (u x : Amb n)) t = _
  unfold chartPhase chartPolynomial
  congr 2
  refine sum_congr rfl fun p _ => ?_
  rw [mul_comm (t ^ p.1), mul_assoc, mul_sum]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [show M = _ from rfl, tangent_gram_eq, anchor_eq]

theorem torus_phase_jets (n : ℕ) (F : FormClass) (K : ℝ) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (s : ℕ) [NeZero s] (κ : Lattice → ℝ), IsForm F κ →
      ∀ (a : PolyCoef) (σ : ℕ → ℕ → ℝ), CoefBound a σ K →
      ∀ (o : Site s s) (e : Sph n) (u : PinnedField o e), ‖u‖ ≤ 1 →
      ∀ (b : ℝ), |b| ≤ 1 → ∀ (k : ℕ), k ≤ 2 →
        |iteratedDeriv k (fun t => phase o e κ a ((u,b),t)) 0| ≤ C * (s : ℝ) ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := chartPhase_jets n (max F.upper 0) K (le_max_right _ _) hK
  refine ⟨C, hC, ?_⟩
  intro s _ κ hκ a σ ha o e u hu b hb k hk
  have hc := Fintype.card_subtype_le (fun x : Site s s => x ≠ o)
  have hrow (x : Site s s) : ∑ y, |kinetic s κ x y| ≤ max F.upper 0 :=
    (folded_kinetic_row_norm hκ (Periods.square s s) x).trans (le_max_left _ _)
  have he := hbound hc (Periods.square s s) (kinetic s κ) hrow
    (fun x => (extendTangent o e u x : Amb n)) (fun x => (u x : Amb n))
    (fun x => (extendTangent_norm o e u x).trans hu) (fun x => (norm_le_pi_norm u x).trans hu)
    b hb a σ ha k hk
  simpa only [phase_eq_chartPhase, Site, Fintype.card_prod, ZMod.card, Nat.cast_mul, pow_two]
    using he

private theorem energy_phase_zero {s : ℕ} [NeZero s] {n : ℕ} (o : Site s s) (e : Sph n)
    (κ : Lattice → ℝ) (a : PolyCoef) (u : PinnedField o e) (b : ℝ) :
    phase o e κ a ((u,b),0) =
      -chartKinetic (kinetic s κ) (fun x => (extendTangent o e u x : Amb n)) 0 := by
  rw [phase_eq_chartPhase]
  have hp (p : ℕ × ℕ) (h : p ∈ polyOrders) : p.1 ≠ 0 := by
    rcases p with ⟨j,l⟩
    simp [polyOrders, Prod.mk.injEq] at h
    omega
  have hP : chartPolynomial (Periods.square s s) a
      (fun x => (extendTangent o e u x : Amb n)) b 0 = 0 := by
    unfold chartPolynomial
    refine sum_eq_zero fun p h => ?_
    simp [chartAnchor, chartAnchorAverage, chartUnit, chartPairPower, zero_pow (hp _ h)]
  have hA : chartArea (fun x => (u x : Amb n)) 0 = 0 := by
    simp [chartArea, areaLog, clipped]
  simp only [chartPhase, hP, hA, mul_zero, add_zero, sub_zero]

private theorem chord_zero {n : ℕ} (u v : Amb n) :
    scaledChord u v 0 = inner ℝ u v - ‖u‖ ^ 2 / 2 - ‖v‖ ^ 2 / 2 := by
  simp [scaledChord, height, clipped]
  ring

private theorem kinetic_origin {s : ℕ} [NeZero s] {n : ℕ}
    {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ) (v : Site s s → Amb n) :
    chartKinetic (kinetic s κ) v 0 =
      (∑ x, ∑ y, kinetic s κ x y * inner ℝ (v x) (v y)) / 2 := by
  unfold chartKinetic
  simp only [chord_zero, mul_sub, sum_sub_distrib]
  have hrow := kinetic_row_zero (s := s) hκ
  have hcol := kinetic_col_zero (s := s) hκ
  have h₁ : (∑ x : Site s s, ∑ y, kinetic s κ x y * (‖v x‖ ^ 2 / 2)) = 0 := by
    simp only [← sum_mul, hrow, zero_mul, sum_const_zero]
  have h₂ : (∑ x : Site s s, ∑ y, kinetic s κ x y * (‖v y‖ ^ 2 / 2)) = 0 := by
    rw [sum_comm]
    simp only [← sum_mul, hcol, zero_mul, sum_const_zero]
  rw [h₁, h₂, sub_zero, sub_zero]

private theorem kinetic_origin_smul {s : ℕ} [NeZero s] {n : ℕ}
    {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ)
    (v : Site s s → Amb n) (r : ℝ) :
    chartKinetic (kinetic s κ) (r • v) 0 = r ^ 2 * chartKinetic (kinetic s κ) v 0 := by
  rw [kinetic_origin hκ, kinetic_origin hκ]
  simp only [Pi.smul_apply, real_inner_smul_left, real_inner_smul_right]
  simp_rw [show ∀ (a b : ℝ), a * (r * (r * b)) = r ^ 2 * (a * b) by intro a b; ring,
    ← mul_sum, mul_div_assoc]

theorem scaled_phase_zero_eq_quadratic {s : ℕ} [NeZero s] {n : ℕ}
    (e : Sph n) {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ)
    (a : PolyCoef) (u : PinnedField (0 : Site s s) e) :
    -scaledExponent (phase 0 e κ a) 0 u =
      (∑ x, ∑ y, Bg.pinnedMatrix (kinetic s κ) 0 x y * inner ℝ (u x) (u y)) / 2 := by
  let L := laplaceScale u
  let v (x : Site s s) := (extendTangent 0 e u x : Amb n)
  have hL : 0 < L := laplaceScale_pos u
  have hv (x : Site s s) :
      (extendTangent 0 e ((laplaceBase u).1) x : Amb n) = (L⁻¹ • v) x := by
    change (extendTangent 0 e (L⁻¹ • u) x : Amb n) = _
    rw [extendTangent_smul]
    rfl
  have hval : -scaledExponent (phase 0 e κ a) 0 u = chartKinetic (kinetic s κ) v 0 := by
    simp only [scaledExponent, zero_mul]
    change -(L ^ 2 * phase 0 e κ a (((laplaceBase u).1, (laplaceBase u).2), 0)) = _
    rw [energy_phase_zero, mul_neg, neg_neg]
    simp_rw [hv]
    rw [kinetic_origin_smul hκ, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hL.ne', one_pow, one_mul]
  rw [hval, kinetic_origin hκ]
  have hz : v 0 = 0 := by simp [v]
  have hs (f : Site s s → ℝ) (hf : f 0 = 0) :
      (∑ x, f x) = ∑ x : FreeSites (0 : Site s s), f x := by
    rw [← sum_erase_add _ f (mem_univ (0 : Site s s)), hf, add_zero]
    exact sum_subtype (univ.erase 0) (by simp) f
  congr 1
  rw [hs (fun x => ∑ y, kinetic s κ x y * inner ℝ (v x) (v y))
    (by simp [hz])]
  refine sum_congr rfl fun x _ => ?_
  rw [hs (fun y => kinetic s κ x y * inner ℝ (v x) (v y)) (by simp [hz])]
  refine sum_congr rfl fun y _ => ?_
  have he (x : FreeSites (0 : Site s s)) : v x = (u x : Amb n) := by
    simp [v, extendTangent, x.property]
  simp only [Bg.pinnedMatrix, Matrix.submatrix_apply, he, Submodule.coe_inner]

@[expose] def phaseFirst {s : ℕ} [NeZero s] {n : ℕ} {o : Site s s} {e : Sph n}
    (κ : Lattice → ℝ) (a : PolyCoef) (u : PinnedField o e) : ℝ :=
  laplaceScale u ^ 4 * iteratedDeriv 1 (fun w => phase o e κ a (laplaceBase u, w)) 0

@[expose] def phaseSecond {s : ℕ} [NeZero s] {n : ℕ} {o : Site s s} {e : Sph n}
    (κ : Lattice → ℝ) (a : PolyCoef) (u : PinnedField o e) : ℝ :=
  laplaceScale u ^ 6 * (iteratedDeriv 2 (fun w => phase o e κ a (laplaceBase u, w)) 0 / 2)

private theorem norm_laplaceBase {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (u : E) :
    ‖(laplaceBase u).1‖ ≤ 1 := by
  change ‖(laplaceScale u)⁻¹ • u‖ ≤ 1
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (laplaceScale_pos u).le),
    ← div_eq_inv_mul, div_le_one (laplaceScale_pos u)]
  exact le_add_of_nonneg_left (by norm_num)

private theorem scalar_laplaceBase {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (u : E) :
    |(laplaceBase u).2| ≤ 1 := by
  change |(laplaceScale u ^ 2)⁻¹| ≤ 1
  rw [abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (laplaceScale_one_le u))

theorem phase_growth (n : ℕ) (F : FormClass) (K : ℝ) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : ℕ) [NeZero s] (κ : Lattice → ℝ), IsForm F κ →
      ∀ (a : PolyCoef) (σ : ℕ → ℕ → ℝ), CoefBound a σ K →
      ∀ (e : Sph n) (u : PinnedField (0 : Site s s) e),
      |phaseFirst κ a u| ≤ C * (s : ℝ) ^ 2 * (1 + ‖u‖) ^ 6 ∧
      |phaseSecond κ a u| ≤ C * (s : ℝ) ^ 2 * (1 + ‖u‖) ^ 6 := by
  obtain ⟨C, hC, hj⟩ := torus_phase_jets n F K hK
  refine ⟨C, hC, ?_⟩
  intro s _ κ hκ a σ ha e u
  have h := hj s κ hκ a σ ha 0 e (laplaceBase u).1 (norm_laplaceBase u)
    (laplaceBase u).2 (scalar_laplaceBase u)
  have h₁ := h 1 (by decide)
  have h₂ := h 2 (by decide)
  have hp : laplaceScale u ^ 4 ≤ laplaceScale u ^ 6 :=
    pow_le_pow_right₀ (laplaceScale_one_le u) (by decide)
  have h₂' : |iteratedDeriv 2 (fun w => phase 0 e κ a (laplaceBase u, w)) 0 / 2| ≤
      C * (s : ℝ) ^ 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact (div_le_self (abs_nonneg _) (by norm_num)).trans h₂
  constructor
  · rw [phaseFirst, abs_mul, abs_of_pos (pow_pos (laplaceScale_pos u) _)]
    exact (mul_le_mul hp h₁ (abs_nonneg _) (by positivity)).trans_eq (mul_comm ..)
  · rw [phaseSecond, abs_mul, abs_of_pos (pow_pos (laplaceScale_pos u) _)]
    exact (mul_le_mul_of_nonneg_left h₂' (by positivity)).trans_eq (mul_comm ..)

theorem phase_coefficients_continuous {s : ℕ} [NeZero s] {n : ℕ}
    (e : Sph n) (κ : Lattice → ℝ) (a : PolyCoef) :
    Continuous (phaseFirst (o := (0 : Site s s)) (e := e) κ a) ∧
    Continuous (phaseSecond (o := (0 : Site s s)) (e := e) κ a) := by
  have hL : Continuous (laplaceScale (E := PinnedField (0 : Site s s) e)) :=
    continuous_const.add continuous_norm
  have hb : Continuous (laplaceBase (E := PinnedField (0 : Site s s) e)) :=
    ((hL.inv₀ fun u => (laplaceScale_pos u).ne').smul continuous_id).prodMk
      ((hL.pow 2).inv₀ fun u => pow_ne_zero 2 (laplaceScale_pos u).ne')
  have h := phase_smooth (0 : Site s s) e κ a
  have h₁ := continuous_parameter_jet _ 1 (h.of_le (by decide : (1 : WithTop ℕ∞) ≤ 3))
  have h₂ := continuous_parameter_jet _ 2 (h.of_le (by decide : (2 : WithTop ℕ∞) ≤ 3))
  exact ⟨(hL.pow 4).mul (h₁.comp hb), (hL.pow 6).mul ((h₂.comp hb).div_const 2)⟩

end
end SigmaModel.DriftFinite