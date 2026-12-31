module

public import SigmaModel.Statements.Drift.FiniteParts
public import SigmaModel.Proofs.Drift.TorusIntegrals.Energy
import SigmaModel.Proofs.Drift.Ward.Chart
public import SigmaModel.Proofs.Drift.TorusIntegrals.Kinetic
public import SigmaModel.Proofs.Drift.Finite.PartitionJets
import all SigmaModel.Proofs.Drift.Finite.PartitionJets

/-!
# Regular scaled phases for DriftFiniteJointLaplace, L2190–2199 and L2217

The Gram perturbation is divided by the scale before taking time derivatives.
-/

public section

namespace SigmaModel.DriftFiniteJoint

open DriftFinite DriftTorus

noncomputable section

@[expose] def scaledGram {X : Type} {d : ℕ} (u : X → Amb d) (w : ℝ) : X → X → ℝ :=
  fun x y => scaledChord (u x) (u y) w

@[expose] def scaledEnergy {X : Type} [Fintype X] [AddCommGroup X] {d : ℕ}
    (P : Periods X) (κ : Lattice → ℝ) (a : PolyCoef) (u : X → Amb d) (b w : ℝ) : ℝ :=
  kineticGram (foldKernel P.lift P.proj (convKer κ)) (scaledGram u w) +
    ∑ p ∈ polyOrders, w ^ p.1 * b ^ (1 + p.1 - p.2) *
      ∑ o, anchorPoly P Finset.univ a p o (scaledTangentGram o w (scaledGram u w))

theorem scaledEnergy_smooth {X : Type} [Fintype X] [AddCommGroup X] {d : ℕ}
    (P : Periods X) (κ : Lattice → ℝ) (a : PolyCoef) {k : ℕ∞} :
    ContDiff ℝ k (fun z : ((X → Amb d) × ℝ) × ℝ =>
      scaledEnergy P κ a z.1.1 z.1.2 z.2) := by
  have hg (x y : X) : ContDiff ℝ k (fun z : ((X → Amb d) × ℝ) × ℝ =>
      scaledGram z.1.1 z.2 x y) :=
    scaledChord_smooth.comp (show ContDiff ℝ k
      (fun z : ((X → Amb d) × ℝ) × ℝ => ((z.1.1 x, z.1.1 y), z.2)) by fun_prop)
  have hgram : ContDiff ℝ k (fun z : ((X → Amb d) × ℝ) × ℝ => scaledGram z.1.1 z.2) :=
    contDiff_pi.mpr fun x => contDiff_pi.mpr fun y => hg x y
  unfold scaledEnergy
  apply ContDiff.add ((kineticGram_smooth _).comp hgram)
  apply ContDiff.sum
  intro p _
  apply ContDiff.mul (contDiff_snd.pow _ |>.mul (contDiff_fst.snd.pow _))
  apply ContDiff.sum
  intro o _
  apply (anchorPoly_smooth P Finset.univ a p o).comp
  refine contDiff_pi.mpr fun x => contDiff_pi.mpr fun y => ?_
  unfold scaledTangentGram
  exact (((hg x y).sub (hg o x)).sub (hg o y)).sub
    ((contDiff_snd.mul (hg o x)).mul (hg o y))

@[expose] def scaledObservation {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ}
    (Q : Matrix Y X ℝ) (u : X → Amb d) (v : Y → Amb d) (w : ℝ) : ℝ :=
  ∑ y, let A := ∑ x, ∑ x', (Q y x * Q y x') * scaledChord (u x) (u x') w
    let B := ∑ x, Q y x * scaledChord (v y) (u x) w
    let S := height (-w * A)
    (A / (S + 1) - B) / S

theorem scaledObservation_smooth {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ}
    (Q : Matrix Y X ℝ) {k : ℕ∞} :
    ContDiff ℝ k (fun z : ((X → Amb d) × (Y → Amb d)) × ℝ =>
      scaledObservation Q z.1.1 z.1.2 z.2) := by
  unfold scaledObservation
  apply ContDiff.sum
  intro y _
  let E := ((X → Amb d) × (Y → Amb d)) × ℝ
  let A (z : E) := ∑ x, ∑ x', (Q y x * Q y x') * scaledChord (z.1.1 x) (z.1.1 x') z.2
  let B (z : E) := ∑ x, Q y x * scaledChord (z.1.2 y) (z.1.1 x) z.2
  let S (z : E) := height (-z.2 * A z)
  have hA : ContDiff ℝ k A := by
    apply ContDiff.sum
    intro x _
    apply ContDiff.sum
    intro x' _
    exact contDiff_const.mul (scaledChord_smooth.comp (show ContDiff ℝ k
      (fun z : E => ((z.1.1 x, z.1.1 x'), z.2)) by fun_prop))
  have hB : ContDiff ℝ k B := by
    apply ContDiff.sum
    intro x _
    exact contDiff_const.mul (scaledChord_smooth.comp (show ContDiff ℝ k
      (fun z : E => ((z.1.2 y, z.1.1 x), z.2)) by fun_prop))
  have hS : ContDiff ℝ k S := height_smooth.comp (contDiff_snd.neg.mul hA)
  have hSpos (z : E) : 0 < S z := Real.sqrt_pos_of_pos
    (sub_pos.mpr (clipped_lt _))
  exact ((hA.div (hS.add contDiff_const) (fun z => (by linarith [hSpos z] :
    S z + 1 ≠ 0))).sub hB).div hS (fun z => (hSpos z).ne')

@[expose] def radialEnergy {X : Type} [Fintype X] [AddCommGroup X] {d : ℕ}
    (P : Periods X) (κ : Lattice → ℝ) (a : PolyCoef)
    (u : X → Amb d) (t w : ℝ) : ℝ :=
  kineticGram (foldKernel P.lift P.proj (convKer κ)) (scaledGram u w) +
    ∑ p ∈ polyOrders, t ^ (1 + p.1 - p.2) * w ^ (p.2 - 1) *
      ∑ o, anchorPoly P Finset.univ a p o (scaledTangentGram o w (scaledGram u w))

theorem radialEnergy_eq_scaled {X : Type} [Fintype X] [AddCommGroup X] {d : ℕ}
    (P : Periods X) (κ : Lattice → ℝ) (a : PolyCoef) (u : X → Amb d) (b w : ℝ) :
    radialEnergy P κ a u (b * w) w = scaledEnergy P κ a u b w := by
  unfold radialEnergy scaledEnergy
  congr 1
  refine Finset.sum_congr rfl fun p hp => ?_
  have he : 1 + p.1 - p.2 + (p.2 - 1) = p.1 := by
    rcases p with ⟨j, l⟩
    simp [polyOrders, Prod.mk.injEq] at hp ⊢
    omega
  have he' : w ^ (1 + p.1 - p.2) * w ^ (p.2 - 1) = w ^ p.1 := by
    rw [← pow_add, he]
  rw [mul_pow, ← he']
  ring

theorem scaledChord_chart {d : ℕ} (u v : Amb d) (g : ℝ)
    (hu : g ^ 2 * ‖u‖ ^ 2 ≤ 1 / 4) (hv : g ^ 2 * ‖v‖ ^ 2 ≤ 1 / 4) :
    inner ℝ (driftChart (g • u)) (driftChart (g • v)) =
      1 + g ^ 2 * scaledChord u v (g ^ 2) := by
  have hclip (x : ℝ) (hx : x ≤ 1 / 4) : clipped x = x := by
    unfold clipped
    rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one]
  have hnorm (a : Amb d) : ‖g • a‖ ^ 2 = g ^ 2 * ‖a‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hheight (x : ℝ) (hx : x ≤ 1 / 4) :
      height x - 1 = -x / (1 + height x) := by
    have hd : 1 + height x ≠ 0 := by unfold height; positivity
    have hs : height x ^ 2 = 1 - x := by
      unfold height
      rw [hclip x hx, Real.sq_sqrt (by linarith)]
    apply (eq_div_iff hd).mpr
    nlinarith only [hs]
  rw [DriftWard.ambient_inner_chart]
  simp only [DriftWard.chartHeight, hnorm, real_inner_smul_left, real_inner_smul_right]
  have hu' : √(1 - g ^ 2 * ‖u‖ ^ 2) = height (g ^ 2 * ‖u‖ ^ 2) := by
    rw [height, hclip _ hu]
  have hv' : √(1 - g ^ 2 * ‖v‖ ^ 2) = height (g ^ 2 * ‖v‖ ^ 2) := by
    rw [height, hclip _ hv]
  rw [hu', hv']
  unfold scaledChord
  have hs (a b : ℝ) : a * b = 1 + (a - 1) * b + (b - 1) := by ring
  rw [hs (height _) (height _), hheight _ hu, hheight _ hv]
  ring

theorem radialEnergy_chart {d s : ℕ} [NeZero s]
    {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ)
    {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {C : ℝ} (ha : CoefBound a σ C)
    (u : Site s s → Amb d) (t g : ℝ) (hu : ∀ x, g ^ 2 * ‖u x‖ ^ 2 ≤ 1 / 4) :
    driftFormalEnergy (Periods.square s s) Finset.univ κ a
      (fun x => driftChartSpin (g • u x)) t =
        g ^ 2 * radialEnergy (Periods.square s s) κ a u t (g ^ 2) := by
  let P := Periods.square s s
  let q := fun x => driftChartSpin (g • u x)
  have hs (x : Site s s) : ‖g • u x‖ < 1 := by
    have he : ‖g • u x‖ ^ 2 = g ^ 2 * ‖u x‖ ^ 2 := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    nlinarith [hu x, norm_nonneg (g • u x)]
  have hg (x y : Site s s) : spinGram q x y = 1 + g ^ 2 * scaledGram u (g ^ 2) x y := by
    change inner ℝ (driftChartSpin (g • u x) : Amb (d + 1))
      (driftChartSpin (g • u y) : Amb (d + 1)) = _
    rw [DriftWard.chartSpin_val (hs x), DriftWard.chartSpin_val (hs y)]
    exact scaledChord_chart (u x) (u y) g (hu x) (hu y)
  rw [energy_eq_scaled P Finset.univ κ a ha q t (g ^ 2) (scaledGram u (g ^ 2)) hg]
  have hr : ∀ x, ∑ y, foldKernel P.lift P.proj (convKer κ) x y = 0 :=
    DriftTorus.kinetic_row_zero hκ
  have hgram : spinGram q = fun x y => 1 + g ^ 2 * scaledGram u (g ^ 2) x y :=
    funext fun x => funext (hg x)
  rw [hgram, kineticGram_scaled _ hr]
  unfold radialEnergy
  rw [mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp' : 1 ≤ p.2 := by
    rcases p with ⟨j,l⟩
    simp [polyOrders, Prod.mk.injEq] at hp ⊢
    omega
  have he : (g ^ 2) ^ p.2 = g ^ 2 * (g ^ 2) ^ (p.2 - 1) := by
    nth_rw 1 [show p.2 = 1 + (p.2 - 1) by omega]
    rw [pow_add, pow_one]
  rw [he]
  ring

theorem radialEnergy_smooth {X : Type} [Fintype X] [AddCommGroup X] {d : ℕ}
    (P : Periods X) (κ : Lattice → ℝ) (a : PolyCoef) (u : X → Amb d) (t : ℝ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (radialEnergy P κ a u t) := by
  have hg (x y : X) : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun w : ℝ => scaledGram u w x y) :=
    scaledChord_smooth.comp (show ContDiff ℝ (↑(⊤ : ℕ∞)) (fun w : ℝ => ((u x, u y), w)) by fun_prop)
  have hgram : ContDiff ℝ (↑(⊤ : ℕ∞)) (scaledGram u) :=
    contDiff_pi.mpr fun x => contDiff_pi.mpr fun y => hg x y
  unfold radialEnergy
  apply ContDiff.add ((kineticGram_smooth _).comp hgram)
  apply ContDiff.sum
  intro p _
  apply ContDiff.mul (contDiff_const.mul (contDiff_id.pow _))
  apply ContDiff.sum
  intro o _
  apply (anchorPoly_smooth P Finset.univ a p o).comp
  refine contDiff_pi.mpr fun x => contDiff_pi.mpr fun y => ?_
  unfold scaledTangentGram
  exact (((hg x y).sub (hg o x)).sub (hg o y)).sub
    ((contDiff_id.mul (hg o x)).mul (hg o y))

theorem radialEnergy_origin {d s : ℕ} [NeZero s] {F : FormClass}
    {κ : Lattice → ℝ} (hκ : IsForm F κ) (a : PolyCoef) (u : Site s s → Amb d) :
    radialEnergy (Periods.square s s) κ a u 0 0 =
      driftFiniteQuadratic (DriftTorus.kinetic s κ) u := by
  let K := DriftTorus.kinetic s κ
  have hrow := DriftTorus.kinetic_row_zero (s := s) hκ
  have hcol := DriftTorus.kinetic_col_zero (s := s) hκ
  have hpoly : (∑ p ∈ polyOrders, (0 : ℝ) ^ (1 + p.1 - p.2) * 0 ^ (p.2 - 1) *
      ∑ o : Site s s, anchorPoly (Periods.square s s) Finset.univ a p o
        (scaledTangentGram o 0 (scaledGram u 0))) = 0 := by
    simp [polyOrders]
  unfold radialEnergy
  rw [hpoly, add_zero]
  change kineticGram K (scaledGram u 0) = driftFiniteQuadratic K u
  have hs (x y : Site s s) : scaledGram u 0 x y =
      inner ℝ (u x) (u y) - ‖u x‖ ^ 2 / 2 - ‖u y‖ ^ 2 / 2 := by
    simp [scaledGram, scaledChord, height, clipped]
    ring
  unfold kineticGram driftFiniteQuadratic
  simp only [hs, mul_sub, Finset.sum_sub_distrib]
  have h₁ : (∑ x : Site s s, ∑ y, K x y * (‖u x‖ ^ 2 / 2)) = 0 := by
    simp only [← Finset.sum_mul, K, hrow, zero_mul, Finset.sum_const_zero]
  have h₂ : (∑ x : Site s s, ∑ y, K x y * (‖u y‖ ^ 2 / 2)) = 0 := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, K, hcol, zero_mul, Finset.sum_const_zero]
  rw [h₁, h₂, sub_zero, sub_zero]

end

end SigmaModel.DriftFiniteJoint
