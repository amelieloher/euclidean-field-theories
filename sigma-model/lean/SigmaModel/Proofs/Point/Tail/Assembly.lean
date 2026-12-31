module

public import SigmaModel.Proofs.Point.Tail.Geometry
public import SigmaModel.Proofs.Point.Tail.Average
public import SigmaModel.Proofs.Point.Axial.Monotone
public import SigmaModel.Proofs.Point.Limit.Closed.PointCorrelationLimit
public import SigmaModel.Proofs.Point.Limit.Geometry

/-! # PointTail (L7806–L7848)

The shortened-rectangle correlation is bounded by the second moment of a line
average. Square symmetries and the static correlation limit complete the estimate.
-/

public section

open MeasureTheory Filter
open scoped Topology InnerProductSpace

namespace SigmaModel

namespace PointTail

private theorem line_moment_eq {n t w : ℕ} [NeZero t] [NeZero w]
    (hn : 2 ≤ n) (β : ℝ) (l d : ℕ) :
    let μ := torusLaw β t w n
    (∫ q, ‖(d : ℝ)⁻¹ • ∑ u ∈ Finset.range d,
        harmonic l (q ((u : ZMod t), 0) : Amb n)‖ ^ 2 ∂μ) =
      ((d : ℝ)⁻¹) ^ 2 * ∑ u ∈ Finset.range d, ∑ v ∈ Finset.range d,
        corrHarmonic μ l 0 ((u : ZMod t), 0) ((v : ZMod t), 0) := by
  intro μ
  let F (u : ℕ) (q : Config (Site t w) n) :=
    harmonic l (q ((u : ZMod t), 0) : Amb n)
  have hF (u : ℕ) : Continuous (F u) :=
    (PointAxial.harmonic_sphere (l := l) hn).1.comp (continuous_apply _)
  have hI (u v : ℕ) : Integrable (fun q => inner ℝ (F u q) (F v q)) μ :=
    ((hF u).inner (hF v)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ q, ‖(d : ℝ)⁻¹ • ∑ u ∈ Finset.range d, F u q‖ ^ 2 ∂μ) = _
  rw [integral_norm_smul_sum_sq μ (Finset.range d) F _ (fun u _ v _ => hI u v)]
  simp only [PointAxial.corrHarmonic_zero_integral, F]

private theorem line_pair_ordered {n t w : ℕ} [NeZero t] [NeZero w]
    (hn : 3 ≤ n) (β : ℝ) (hβ : 0 < β) (l : ℕ) (hl : 1 ≤ l)
    (ht : 3 ≤ t) (hw : 3 ≤ w) {u v k : ℕ} (huv : u ≤ v)
    (hk : v - u ≤ k) (hkt : 2 * k ≤ t) :
    let μ := torusLaw β t w n
    corrHarmonic μ l 0 0 ((k : ZMod t), 0) ≤
      corrHarmonic μ l 0 ((u : ZMod t), 0) ((v : ZMod t), 0) := by
  intro μ
  have h := PointAxialMonotone.proof n hn l hl β hβ t w ht hw (v - u) k hk hkt
  have he := corr_zero_translate (by omega : 2 ≤ n) β l
    (0 : Site t w) (((v - u : ℕ) : ZMod t), 0) ((u : ZMod t), 0)
  have hv : ((u : ZMod t), (0 : ZMod w)) + (((v - u : ℕ) : ZMod t), 0) =
      ((v : ZMod t), 0) := by
    apply Prod.ext
    · change (u : ZMod t) + ((v - u : ℕ) : ZMod t) = (v : ZMod t)
      rw [Nat.cast_sub huv]
      ring
    · simp
  rw [add_zero, hv] at he
  exact h.trans_eq he.symm

private theorem line_pair_lower {n t w : ℕ} [NeZero t] [NeZero w]
    (hn : 3 ≤ n) (β : ℝ) (hβ : 0 < β) (l : ℕ) (hl : 1 ≤ l)
    (ht : 3 ≤ t) (hw : 3 ≤ w) {d k u v : ℕ}
    (hd : d ≤ k) (hkt : 2 * k ≤ t) (hu : u < d) (hv : v < d) :
    let μ := torusLaw β t w n
    corrHarmonic μ l 0 0 ((k : ZMod t), 0) ≤
      corrHarmonic μ l 0 ((u : ZMod t), 0) ((v : ZMod t), 0) := by
  intro μ
  by_cases huv : u ≤ v
  · exact line_pair_ordered hn β hβ l hl ht hw huv (by omega) hkt
  · rw [corr_zero_symm μ l ((u : ZMod t), 0)]
    exact line_pair_ordered hn β hβ l hl ht hw (by omega) (by omega) hkt

private theorem line_moment_lower {n t w : ℕ} [NeZero t] [NeZero w]
    (hn : 3 ≤ n) (β : ℝ) (hβ : 0 < β) (l : ℕ) (hl : 1 ≤ l)
    (ht : 3 ≤ t) (hw : 3 ≤ w) {d k : ℕ}
    (hd : 1 ≤ d) (hdk : d ≤ k) (hkt : 2 * k ≤ t) :
    let μ := torusLaw β t w n
    corrHarmonic μ l 0 0 ((k : ZMod t), 0) ≤
      ∫ q, ‖(d : ℝ)⁻¹ • ∑ u ∈ Finset.range d,
        harmonic l (q ((u : ZMod t), 0) : Amb n)‖ ^ 2 ∂μ := by
  intro μ
  rw [line_moment_eq (by omega : 2 ≤ n)]
  let G := corrHarmonic μ l 0 0 ((k : ZMod t), 0)
  have hsum : (∑ _u ∈ Finset.range d, ∑ _v ∈ Finset.range d, G) ≤
      ∑ u ∈ Finset.range d, ∑ v ∈ Finset.range d,
        corrHarmonic μ l 0 ((u : ZMod t), 0) ((v : ZMod t), 0) := by
    apply Finset.sum_le_sum
    intro u hu
    apply Finset.sum_le_sum
    intro v hv
    exact line_pair_lower hn β hβ l hl ht hw hdk hkt
      (Finset.mem_range.mp hu) (Finset.mem_range.mp hv)
  have h := mul_le_mul_of_nonneg_left hsum (sq_nonneg ((d : ℝ)⁻¹))
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have he : ((d : ℝ)⁻¹) ^ 2 * (∑ _u ∈ Finset.range d, ∑ _v ∈ Finset.range d, G) = G := by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  rw [he] at h
  exact h

private theorem line_length_le {R : ℕ} (x y : Site R R) {d : ℕ} {r : ℝ}
    (hd : (d : ℝ) ≤ r / 16) (hr : r ≤ siteDist x y)
    (hxy : (y.2 - x.2).valMinAbs.natAbs ≤ (y.1 - x.1).valMinAbs.natAbs) :
    d ≤ (y.1 - x.1).valMinAbs.natAbs - (y.1 - x.1).valMinAbs.natAbs / 4 := by
  have hdist : siteDist x y ≤ 2 * (y.1 - x.1).valMinAbs.natAbs := by
    rw [Bg.PathGeometry.dist_comm]
    unfold siteDist
    omega
  have hdist' : (siteDist x y : ℝ) ≤ 2 * ((y.1 - x.1).valMinAbs.natAbs : ℝ) := by
    exact_mod_cast hdist
  have hdk : 8 * (d : ℝ) ≤ ((y.1 - x.1).valMinAbs.natAbs : ℝ) := by linarith
  have hdk' : 8 * d ≤ (y.1 - x.1).valMinAbs.natAbs := by exact_mod_cast hdk
  omega

private theorem square_tail_of (hShort : PointTailShorten.Stmt) (hLine : PointTailLine.Stmt)
    (n : ℕ) (hn : 3 ≤ n) (a ε : ℝ) (ha : 0 < a) (hε : 0 < ε)
    (hεa : ε ≤ min 1 (a / 8)) (l : ℕ) (hl : 1 ≤ l) :
    ∃ c C β₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < β₀ ∧
      ∀ β : ℝ, β₀ ≤ β → ∀ (R : ℕ) [NeZero R], 3 ≤ R → a * rBeta n β ≤ R →
      ∀ x y : Site R R, ε * rBeta n β ≤ siteDist x y →
        corrHarmonic (torusLaw β R R n) l 0 x y ≤
          C * β ^ (-harmonicExponent n l) * Real.exp (-(c * siteDist x y / rBeta n β)) := by
  obtain ⟨c, C₁, β₁, hc, hC₁, hβ₁, hs⟩ := hShort n hn a ha l hl
  obtain ⟨C₂, β₂, hC₂, hβ₂, hline⟩ := hLine n hn a ε ha hε hεa l hl
  refine ⟨c, C₁ * C₂, max β₁ β₂, hc, mul_pos hC₁ hC₂, hβ₁.trans_le (le_max_left ..), ?_⟩
  intro β hβ R _ hR hside
  have hβs := (le_max_left β₁ β₂).trans hβ
  have hβl := (le_max_right β₁ β₂).trans hβ
  obtain ⟨d, hd, hdr, hmoment⟩ := hline β hβl
  have hfirst (x y : Site R R) (hxy : ε * rBeta n β ≤ siteDist x y)
      (haxis : (y.2 - x.2).valMinAbs.natAbs ≤ (y.1 - x.1).valMinAbs.natAbs) :
      corrHarmonic (torusLaw β R R n) l 0 x y ≤
        (C₁ * C₂) * β ^ (-harmonicExponent n l) *
          Real.exp (-(c * siteDist x y / rBeta n β)) := by
    let k := (y.1 - x.1).valMinAbs.natAbs
    let m := k / 4
    let t := R - 2 * m
    obtain ⟨htNZ, ht, htr, hkt, hbound⟩ := hs β hβs R hR hside x y haxis
    let _ : NeZero t := htNZ
    have hdk : d ≤ k - m := line_length_le x y hdr hxy haxis
    have hlow := line_moment_lower hn β (hβ₁.trans_le hβs) l hl ht hR hd hdk hkt
    have hup := hmoment t R ht hR hside htr (by dsimp [t]; omega)
    have hG := hlow.trans hup
    calc
      _ ≤ C₁ * Real.exp (-(c * siteDist x y / rBeta n β)) *
          corrHarmonic (torusLaw β t R n) l 0 0 ((↑(k - m) : ZMod t), 0) := hbound
      _ ≤ C₁ * Real.exp (-(c * siteDist x y / rBeta n β)) *
          (C₂ * β ^ (-harmonicExponent n l)) :=
        mul_le_mul_of_nonneg_left hG (by positivity)
      _ = _ := by ring
  intro x y hxy
  by_cases haxis : (y.2 - x.2).valMinAbs.natAbs ≤ (y.1 - x.1).valMinAbs.natAbs
  · exact hfirst x y hxy haxis
  have hdist : siteDist (x.2, x.1) (y.2, y.1) = siteDist x y := by
    simp [siteDist, add_comm]
  rw [← corr_zero_swap (by omega : 2 ≤ n) β l x y, ← hdist]
  exact hfirst (x.2, x.1) (y.2, y.1) (hdist.symm ▸ hxy) (by simpa using le_of_not_ge haxis)

end PointTail

theorem PointTail.proof_of (hShort : PointTailShorten.Stmt) (hLine : PointTailLine.Stmt) :
    PointTail.Stmt := by
  intro n hn a ε ha hε hεa l hl
  obtain ⟨c, C, β₀, hc, hC, hβ₀, htor⟩ :=
    PointTail.square_tail_of hShort hLine n hn a ε ha hε hεa l hl
  refine ⟨c, C, β₀, hc, hC, hβ₀, ?_⟩
  intro β hβ R μ _ hμ x y hxy
  cases hμ with
  | torus R h3 hR => exact htor β hβ R h3 hR x y hxy
  | plane μ hμ =>
    have hlim := PointCorrelationLimit.proof n hn β (hβ₀.trans_le hβ) μ hμ l x y 0 le_rfl
    apply le_of_tendsto hlim
    obtain ⟨N, hN⟩ := exists_nat_ge (a * rBeta n β)
    filter_upwards [eventually_ge_atTop N, PointLimit.eventually_dist_eq x y] with R hR he
    have hside : a * rBeta n β ≤ (R + 3 : ℕ) :=
      hN.trans (by exact_mod_cast (show N ≤ R + 3 by omega))
    have ht := htor β hβ (R + 3) (by omega) hside (toTorus (R + 3) x)
      (toTorus (R + 3) y) (he.symm ▸ hxy)
    rwa [he] at ht

end SigmaModel
