module

public import SigmaModel.Proofs.Compact.Margins.Distance
public import SigmaModel.Defs.Stiff.Input
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# ConditionalWallDerivatives: elementary estimates

P2:L2552–2562. The centres in the tangent frame are small, and the norm inequalities used in
the assembly of the moments.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.ConditionalWallDerivatives

open SigmaModel.Compact SigmaModel.Stiff

/-- The coordinates in an isometric tangent frame are bounded by the distance to the base. -/
theorem centreCoord_le {g : Grid} {d : ℕ} (D : ConditionalData g d)
    (V : Config g.Y (d+1)) (E : Frame d g.X) (hE : Stiff.IsFrame (D.pred V) E) (x : g.X) :
    ‖D.centreCoord V E x‖ ≤ ‖(D.centres V x : Amb (d+1)) - D.pred V x‖ := by
  obtain ⟨_, ⟨e, he⟩, horth⟩ := hE x
  set L : Amb d →L[ℝ] Amb (d+1) := e.toContinuousLinearMap with hL
  have h : D.centreCoord V E x =
      ContinuousLinearMap.adjoint L ((D.centres V x : Amb (d+1)) - D.pred V x) := by
    ext k
    have hk : (ContinuousLinearMap.adjoint L ((D.centres V x : Amb (d+1)) - D.pred V x)) k =
        inner ℝ (EuclideanSpace.single k (1 : ℝ))
          (ContinuousLinearMap.adjoint L ((D.centres V x : Amb (d+1)) - D.pred V x)) := by
      rw [EuclideanSpace.inner_single_left]
      simp
    rw [hk, ContinuousLinearMap.adjoint_inner_right, inner_sub_right]
    have h0 : inner ℝ (L (EuclideanSpace.single k (1 : ℝ))) (D.pred V x) = 0 := by
      rw [real_inner_comm]
      change inner ℝ (D.pred V x) (e _) = 0
      rw [← congrFun he]
      exact horth _
    rw [h0, sub_zero]
    change inner ℝ (E x (EuclideanSpace.single k (1 : ℝ))) (D.centres V x : Amb (d+1)) = _
    rw [he]
    rfl
  rw [h]
  refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
  rw [LinearIsometryEquiv.norm_map]
  exact e.norm_toContinuousLinearMap_le

theorem majorant_le {g : Grid} {n : ℕ} {η u : ℝ} (hη : 0 < η) (hu : 0 ≤ u)
    (V : Config g.Y n) (hV : V ∈ chart u) (x : g.X) :
    g.majorant η V x ≤ 4 * CompactMargins.expMass η * u := by
  calc
    _ ≤ ∑ e : Bond g.coarse, Real.exp (-η * bondDistance (g.index x) e) * u := by
      unfold Grid.majorant
      exact Finset.sum_le_sum fun e _ =>
        mul_le_mul_of_nonneg_left (hV e).le (Real.exp_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (CompactMargins.bond_exp_sum hη _) hu

section Norms

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞}

theorem norm_le_add {f g : Ω → ℝ} (hp : 1 ≤ p) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h1 : eLpNorm f p μ ≤ ENNReal.ofReal A) (h2 : eLpNorm g p μ ≤ ENNReal.ofReal B) :
    eLpNorm (fun z => f z + g z) p μ ≤ ENNReal.ofReal (A + B) := by
  rw [ENNReal.ofReal_add hA hB]
  exact (eLpNorm_add_le hp).trans (add_le_add h1 h2)

theorem norm_le_const [IsProbabilityMeasure μ] (hp : p ≠ 0) {c : ℝ} (hc : 0 ≤ c) :
    eLpNorm (fun _ : Ω => c) p μ ≤ ENNReal.ofReal c := by
  rw [eLpNorm_const c hp (IsProbabilityMeasure.ne_zero μ), measure_univ, ENNReal.one_rpow,
    mul_one, Real.enorm_of_nonneg hc]

theorem norm_le_smul {f : Ω → ℝ} {c A : ℝ} (hc : 0 ≤ c)
    (h : eLpNorm f p μ ≤ ENNReal.ofReal A) :
    eLpNorm (fun z => c * f z) p μ ≤ ENNReal.ofReal (c * A) := by
  have he : (fun z => c * f z) = c • f := rfl
  rw [he, eLpNorm_const_smul, Real.enorm_of_nonneg hc, ENNReal.ofReal_mul hc]
  exact mul_le_mul' le_rfl h

theorem norm_le_sum {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ} (hp : 1 ≤ p) {c : ι → ℝ}
    (hc : ∀ i ∈ s, 0 ≤ c i) (h : ∀ i ∈ s, eLpNorm (f i) p μ ≤ ENNReal.ofReal (c i)) :
    eLpNorm (fun z => ∑ i ∈ s, f i z) p μ ≤ ENNReal.ofReal (∑ i ∈ s, c i) := by
  have he : (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, f i := by
    funext z
    rw [Finset.sum_apply]
  rw [he, ENNReal.ofReal_sum_of_nonneg hc]
  exact (eLpNorm_sum_le hp).trans (Finset.sum_le_sum h)

/-- Hölder for a product of three factors. -/
theorem norm_le_triple {f g h : Ω → ℝ} (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) (hh : AEStronglyMeasurable h μ) (p : ℕ) :
    eLpNorm (fun z => f z * (g z * h z)) (p : ℝ≥0∞) μ ≤
      eLpNorm f ((3*p : ℕ) : ℝ≥0∞) μ *
        (eLpNorm g ((3*p : ℕ) : ℝ≥0∞) μ * eLpNorm h ((3*p : ℕ) : ℝ≥0∞) μ) := by
  set q : ℝ≥0∞ := ((3*p : ℕ) : ℝ≥0∞) / 2 with hq
  have h3 : ((3*p : ℕ) : ℝ≥0∞)⁻¹ + ((3*p : ℕ) : ℝ≥0∞)⁻¹ = q⁻¹ := by
    rw [hq, ENNReal.inv_div (Or.inl ENNReal.ofNat_ne_top) (Or.inl two_ne_zero), ← two_mul,
      div_eq_mul_inv]
  have h4 : ((3*p : ℕ) : ℝ≥0∞)⁻¹ + q⁻¹ = (p : ℝ≥0∞)⁻¹ := by
    rw [← h3, ← add_assoc, Nat.cast_mul, Nat.cast_ofNat,
      ENNReal.mul_inv (Or.inl three_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
    have h : (3 : ℝ≥0∞)⁻¹ * (p : ℝ≥0∞)⁻¹ + 3⁻¹ * (p : ℝ≥0∞)⁻¹ + 3⁻¹ * (p : ℝ≥0∞)⁻¹ =
        (3 * 3⁻¹) * (p : ℝ≥0∞)⁻¹ := by ring
    rw [h, ENNReal.mul_inv_cancel three_ne_zero ENNReal.ofNat_ne_top, one_mul]
  have i1 : ENNReal.HolderTriple ((3*p : ℕ) : ℝ≥0∞) ((3*p : ℕ) : ℝ≥0∞) q := ⟨h3⟩
  have i2 : ENNReal.HolderTriple ((3*p : ℕ) : ℝ≥0∞) q (p : ℝ≥0∞) := ⟨h4⟩
  have hgh : eLpNorm (fun z => g z * h z) q μ ≤
      eLpNorm g ((3*p : ℕ) : ℝ≥0∞) μ * eLpNorm h ((3*p : ℕ) : ℝ≥0∞) μ := by
    have := eLpNorm_le_eLpNorm_mul_eLpNorm_of_nnnorm (μ := μ) (f := g) (g := h)
      (p := ((3*p : ℕ) : ℝ≥0∞)) (q := ((3*p : ℕ) : ℝ≥0∞)) (r := q) (· * ·) 1 continuous_mul hg
      hh (Filter.Eventually.of_forall fun z => by rw [one_mul]; exact nnnorm_mul_le _ _)
    simpa using this
  have := eLpNorm_le_eLpNorm_mul_eLpNorm_of_nnnorm (μ := μ) (f := f)
    (g := fun z => g z * h z) (p := ((3*p : ℕ) : ℝ≥0∞)) (q := q) (r := (p : ℝ≥0∞)) (· * ·) 1
    continuous_mul hf (hg.mul hh)
    (Filter.Eventually.of_forall fun z => by rw [one_mul]; exact nnnorm_mul_le _ _)
  rw [ENNReal.coe_one, one_mul] at this
  exact this.trans (mul_le_mul' le_rfl hgh)

/-- The norm of a natural power is a power of the norm at a higher exponent. -/
theorem norm_pow_eq {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ) (hf0 : ∀ z, 0 ≤ f z) (p : ℝ≥0∞)
    {k : ℕ} (hk : k ≠ 0) :
    eLpNorm (fun z => f z ^ k) p μ = eLpNorm f (p * (k : ℝ≥0∞)) μ ^ k := by
  have h := eLpNorm_norm_rpow (μ := μ) (p := p) (q := (k : ℝ)) f hf
    (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk))
  rw [ENNReal.ofReal_natCast, ENNReal.rpow_natCast] at h
  rw [← h]
  refine eLpNorm_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  change f z ^ k = ‖f z‖ ^ (k : ℝ)
  rw [Real.rpow_natCast, Real.norm_of_nonneg (hf0 z)]

end Norms

/-- A power of the strength is absorbed by half of the exponential. -/
theorem pow_le_exp {c b : ℝ} (hc : 0 < c) (hb : 0 ≤ b) (n : ℕ) (hn : n ≠ 0) :
    (1 + b)^n ≤ (n / c)^n * Real.exp c * Real.exp (c * b) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have h1 : 1 + b ≤ n / c * Real.exp (c * (1 + b) / n) := by
    have h := Real.add_one_le_exp (c * (1 + b) / n)
    have h2 : c * (1 + b) / n ≤ Real.exp (c * (1 + b) / n) := by linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    rw [div_le_iff₀ hn'] at h2
    linarith
  refine (pow_le_pow_left₀ (by linarith) h1 n).trans_eq ?_
  rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
  congr 2
  field_simp

end SigmaModel.ConditionalWallDerivatives
