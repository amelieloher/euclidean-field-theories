module

public import SigmaModel.Proofs.FieldLimit.ShortRefinement.Value
public import SigmaModel.Proofs.FieldLimit.ShortRefinement.Gradient

/-! FieldShortRefinement, L8120–L8136. The weighted ambient approximant
and its approximation and energy estimates at the selected level. -/

public section

namespace SigmaModel.FieldShortRefinementAux

open MeasureTheory
open scoped ENNReal Matrix

noncomputable section

/-- The compact support of a test leaves a finite set of nonzero cell weights. -/
def weightSupport {f : E2 → ℝ} {A V h : ℝ}
    (hf : IsFieldBV f A V) (hh : 0 < h) : Finset Lattice :=
  (Bg.Cell.cellMass_finite_support hf.2.2.2.2.1 0 hh :
    (Function.support (fieldWeight h f)).Finite).toFinset

theorem mem_weightSupport {f : E2 → ℝ} {A V h : ℝ}
    (hf : IsFieldBV f A V) (hh : 0 < h) (z : Lattice) :
    z ∈ weightSupport hf hh ↔ fieldWeight h f z ≠ 0 := by
  simp [weightSupport, Function.mem_support, fieldWeight]

/-- Weighted smooth cell reads in the original microscopic coordinates. -/
def smoothApprox {f : E2 → ℝ} {A V r : ℝ} {R s n : ℕ} [NeZero R]
    (hf : IsFieldBV f A V) (hr : 0 < r) (hs : 0 < s)
    (c α : ℝ) (y : (MobOffset s → Amb n) → Amb n) :
    (Site R R → Amb n) → Amb n :=
  fun q => ∑ z ∈ weightSupport hf (show 0 < (s : ℝ) / r by positivity),
    (c * α⁻¹ * fieldWeight (s / r) f z) • y (readCLM (mobSite (fieldCorner R R s z)) q)

theorem smoothApprox_smooth {f : E2 → ℝ} {A V r : ℝ} {R s n : ℕ} [NeZero R]
    (hf : IsFieldBV f A V) (hr : 0 < r) (hs : 0 < s) (c α : ℝ)
    {y : (MobOffset s → Amb n) → Amb n} (hy : ContDiff ℝ (⊤ : ℕ∞) y) :
    ContDiff ℝ (⊤ : ℕ∞) (smoothApprox (R := R) hf hr hs c α y) := by
  unfold smoothApprox
  apply ContDiff.sum
  intro z _
  have hread : ContDiff ℝ (⊤ : ℕ∞)
      (readCLM (n := n) (mobSite (s := s) (fieldCorner R R s z))) :=
    (readCLM (n := n) (mobSite (s := s) (fieldCorner R R s z))).contDiff
  exact (hy.comp hread).const_smul _

/-- Express the error of the smooth test as the sum of the local radial errors. -/
theorem approx_error_eq {f : E2 → ℝ} {A V r : ℝ} {R s n : ℕ} [NeZero R]
    (hf : IsFieldBV f A V) (hr : 0 < r) (hs : 0 < s) (hR : s ≤ R)
    (c α Z : ℝ) (y : (MobOffset s → Amb n) → Amb n) (q : Config (Site R R) n) :
    c • (∑' z : Lattice, fieldWeight (s / r) f z •
        mobMean Z (square (fieldCorner R R s z) s) q) -
      smoothApprox hf hr hs c α y (ambient q) =
    c • (∑' z : Lattice, fieldWeight (s / r) f z •
        errorTest Z α y (mobCellSpins (fieldCorner R R s z) q)) := by
  let D := weightSupport hf (show 0 < (s : ℝ) / r by positivity)
  have hzero (z : Lattice) (hz : z ∉ D) : fieldWeight (s / r) f z = 0 := by
    simpa only [D, mem_weightSupport, not_not] using hz
  rw [tsum_eq_sum (s := D) (fun z hz => by rw [hzero z hz, zero_smul]),
    tsum_eq_sum (s := D) (fun z hz => by rw [hzero z hz, zero_smul])]
  unfold smoothApprox
  change c • (∑ z ∈ D, _) - (∑ z ∈ D, _) = c • (∑ z ∈ D, _)
  rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro z _
  unfold errorTest
  rw [← mean_on_offsets _ hR, smul_sub, smul_sub]
  simp only [smul_smul]
  have he : readCLM (mobSite (s := s) (fieldCorner R R s z)) (ambient q) =
      ambient (mobCellSpins (s := s) (fieldCorner R R s z) q) := rfl
  rw [he, show c * α⁻¹ * fieldWeight (s/r) f z =
    c * (fieldWeight (s/r) f z * α⁻¹) by ring]

/-- Weighted energy bound in the same normalization as L8134. -/
theorem approx_energy {f : E2 → ℝ} {A V r β b B α c J p : ℝ} {R s n : ℕ}
    [NeZero R] (hf : IsFieldBV f A V) (hr : 0 < r) (hs : 0 < s)
    (hR : 2 * (A * r + s) < R) (hβ : 0 < β) (hb : 0 < b) (hB : 0 < B)
    (hα : 1 / 2 ≤ α) (hJ : 0 ≤ J) (hp : 1 ≤ p)
    (hc : c = Real.sqrt b * (b/B) ^ (((n : ℝ)-2)⁻¹ / 2))
    {y : (MobOffset s → Amb n) → Amb n} (hy : ContDiff ℝ (⊤ : ℕ∞) y)
    (hm : ∀ a : Site R R, eLpNorm (fun q =>
      MassLocalDirection.jacobianSize y (mobCellSpins a q))
      (ENNReal.ofReal (2*p)) (torusLaw β R R n) ≤
      ENNReal.ofReal (J / ((s : ℝ) * Real.sqrt (b / β)))) :
    eLpNorm (fun q => (fieldGamma (pointTime β r)
        (smoothApprox hf hr hs c α y) (smoothApprox hf hr hs c α y) q).trace)
      (ENNReal.ofReal p) (torusLaw β R R n) ≤
      ENNReal.ofReal (4 * J ^ 2 * (b/B) ^ (((n : ℝ)-2)⁻¹)) *
        (eLpNorm f 2 volume) ^ 2 := by
  let D := weightSupport hf (show 0 < (s : ℝ)/r by positivity)
  let e (z : Lattice) := mobSite (s := s) (fieldCorner R R s z)
  let v (z : Lattice) := c * α⁻¹ * fieldWeight (s/r) f z
  have he (z : Lattice) (hz : z ∈ D) : Function.Injective (e z) := by
    intro x y h
    have hz' := (mem_weightSupport hf (by positivity) z).mp hz
    exact (read_injective_on_weights hf hr hs hR hz' hz' h).2
  have hd (z : Lattice) (hz : z ∈ D) (w : Lattice) (hw : w ∈ D) (hzw : z ≠ w) :
      Disjoint (Set.range (e z)) (Set.range (e w)) := by
    apply Set.disjoint_left.mpr
    rintro a ⟨x, rfl⟩ ⟨u, hu⟩
    exact hzw (read_injective_on_weights hf hr hs hR
      ((mem_weightSupport hf (by positivity) z).mp hz)
      ((mem_weightSupport hf (by positivity) w).mp hw) hu.symm).1
  have h := trace_disjoint_moment D e he hd y hy v
    (T := pointTime β r) (C := J / ((s : ℝ) * Real.sqrt (b / β)))
    (by unfold pointTime; positivity) (by positivity) (torusLaw β R R n) hp
    (fun z _ => hm _)
  refine h.trans ?_
  have hαpos : 0 < α := by linarith
  have hαinv : α⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ hαpos).mpr (by linarith)
  have hweight := square_weight_sum hf (show 0 < (s : ℝ)/r by positivity) D
  have hsum : (∑ z ∈ D, v z ^ 2) =
      (c * α⁻¹)^2 * ∑ z ∈ D, fieldWeight (s/r) f z ^ 2 := by
    simp only [v, mul_pow, Finset.mul_sum]
  have hcoef : pointTime β r * (J / ((s : ℝ) * Real.sqrt (b / β))) ^ 2 *
      ((c * α⁻¹)^2 * ((s : ℝ)/r)^2) =
      J^2 * (α⁻¹)^2 * (b/B)^(((n : ℝ)-2)⁻¹) := by
    rw [hc, pointTime, div_pow, mul_pow, Real.sq_sqrt (div_nonneg hb.le hβ.le),
      mul_pow, mul_pow, Real.sq_sqrt hb.le, ← Real.rpow_mul_natCast (by positivity : 0 ≤ b/B)]
    have hexp : (((n : ℝ)-2)⁻¹ / 2) * (2 : ℝ) = ((n : ℝ)-2)⁻¹ := by ring
    simp only [Nat.cast_ofNat, hexp]
    field_simp
  have hbound : pointTime β r * (J / ((s : ℝ) * Real.sqrt (b / β)))^2 *
      ∑ z ∈ D, v z ^ 2 ≤
      (4 * J^2 * (b/B)^(((n : ℝ)-2)⁻¹)) * (eLpNorm f 2 volume).toReal^2 := by
    rw [hsum]
    calc
      _ ≤ pointTime β r * (J / ((s : ℝ) * Real.sqrt (b / β)))^2 *
          ((c * α⁻¹)^2 * ((s : ℝ)/r)^2 * (eLpNorm f 2 volume).toReal^2) := by
        rw [mul_assoc ((c * α⁻¹)^2)]
        gcongr
        unfold pointTime
        positivity
      _ = J^2 * (α⁻¹)^2 * (b/B)^(((n : ℝ)-2)⁻¹) *
          (eLpNorm f 2 volume).toReal^2 := by rw [← mul_assoc, hcoef]
      _ ≤ _ := by
        rw [mul_comm 4]
        gcongr
        exact (pow_le_pow_left₀ (by positivity) hαinv 2).trans_eq (by norm_num)
  apply (ENNReal.ofReal_le_ofReal hbound).trans
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hf.2.2.1.eLpNorm_ne_top]

/-- Apply the parent-weight estimate to offset errors. The constant in the
weight estimate is chosen before all remaining parameters. -/
theorem approx_value (hw : FieldRefinedWeights.Stmt) :
    ∃ K : ℝ, 0 < K ∧ ∀ {R s d n : ℕ} [NeZero R] {β p : ℝ}
      {f : E2 → ℝ} {A V r c α Z D E : ℝ}
      (hf : IsFieldBV f A V) (hr : 0 < r) (hs : 0 < s),
      0 < d → s ≤ R → 1 ≤ p → 0 ≤ c → 0 ≤ D → 0 ≤ E →
      ∀ (y : (MobOffset s → Amb n) → Amb n), Continuous y →
      (∀ a : Site R R, eLpNorm (fun q => errorTest Z α y (mobCellSpins a q))
        (ENNReal.ofReal p) (torusLaw β R R n) ≤ ENNReal.ofReal D) →
      (∀ a : Site R R, eLpNorm (fun q =>
        mobAverage a s d (fun a' => errorTest Z α y (mobCellSpins a' q)))
        (ENNReal.ofReal p) (torusLaw β R R n) ≤ ENNReal.ofReal E) →
      eLpNorm (fun q => c • (∑' z : Lattice, fieldWeight (s/r) f z •
        mobMean Z (square (fieldCorner R R s z) s) q) -
        smoothApprox hf hr hs c α y (ambient q)) (ENNReal.ofReal p) (torusLaw β R R n) ≤
        ENNReal.ofReal (c * E) * eLpNorm f 1 volume +
          ENNReal.ofReal (K * c * ((s*d : ℕ) / r) * V * D) := by
  obtain ⟨K, hK, hweights⟩ := hw
  refine ⟨K, hK, ?_⟩
  intro R s d n _ β p f A V r c α Z D E hf hr hs hd hR hp hc hD hE y hy hcell hav
  let ℓ := (s*d : ℝ) / r
  have hℓ : 0 < ℓ := by dsimp [ℓ]; positivity
  have hmesh : ℓ / d = (s : ℝ)/r := by dsimp [ℓ]; field_simp
  let F := errorTest Z α y
  let H (z : Lattice × (Fin 2 → Fin d)) (q : Config (Site R R) n) :=
    F (mobCellSpins (fieldCorner R R s (fun i => (d : ℤ)*z.1 i + (z.2 i : ℕ))) q)
  let μ := torusLaw β R R n
  have hm (z : Lattice) (u : Fin 2 → Fin d) : MemLp (H (z,u)) (ENNReal.ofReal p) μ ∧
      eLpNorm (H (z,u)) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal D := by
    have h := hcell (fieldCorner R R s (fun i => (d : ℤ)*z i + (u i : ℕ)))
    exact ⟨h.trans_lt ENNReal.ofReal_lt_top, h⟩
  have hpar (z : Lattice) : eLpNorm (fun q => ((d : ℝ)^2)⁻¹ • ∑ u, H (z,u) q)
      (ENNReal.ofReal p) μ ≤ ENNReal.ofReal E := by
    simp only [H, parent_average_eq]
    exact hav _
  have hw := hweights n _ μ p ℓ d hp hℓ hd f A V hf H D E hD hE hm hpar
  simp only [approx_error_eq hf hr hs hR c α Z y]
  change eLpNorm (c • (fun q => ∑' z : Lattice, fieldWeight (s/r) f z •
      F (mobCellSpins (fieldCorner R R s z) q))) _ _ ≤ _
  rw [eLpNorm_const_smul, Real.enorm_of_nonneg hc, ← hmesh]
  simp_rw [grouped_error hf hℓ hd F]
  refine (mul_le_mul' le_rfl hw).trans_eq ?_
  rw [mul_add, ← mul_assoc, ← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_mul hc]
  congr 1
  push_cast
  dsimp [ℓ]
  ring_nf

end
end SigmaModel.FieldShortRefinementAux
