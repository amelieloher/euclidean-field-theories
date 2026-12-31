module

public import SigmaModel.Proofs.FieldLimit.ValueGamma.LocalGram
public import SigmaModel.Proofs.FieldLimit.ValueGamma.Weights
public import SigmaModel.Proofs.FieldLimit.ValueGamma.AnchorChord
public import SigmaModel.Proofs.Mob.ProjectionGram.Matrix

/-! FieldValueGamma (L7959–L7964): the Gram of the weighted sum and its error
in the operator norm. -/

public section

open MeasureTheory
open scoped ENNReal Matrix.Norms.L2Operator

namespace SigmaModel.FieldValueGamma

noncomputable section

/-- Finite real weighted sums obey the Lp triangle inequality with absolute weights. -/
theorem weighted_moment {Ω Z E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (μ : Measure Ω) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (D : Finset Z) (v : Z → ℝ) (F : Z → Ω → E) {A : ℝ} (hA : 0 ≤ A)
    (hf : ∀ z ∈ D, eLpNorm (F z) p μ ≤ ENNReal.ofReal A) :
    eLpNorm (fun q => ∑ z ∈ D, v z • F z q) p μ ≤
      ENNReal.ofReal (A * ∑ z ∈ D, |v z|) := by
  have h := eLpNorm_sum_le (μ := μ) (f := fun z => v z • F z) (s := D) hp
  rw [show (∑ z ∈ D, v z • F z) = (fun q => ∑ z ∈ D, v z • F z q) by
    funext q; simp] at h
  refine h.trans (Finset.sum_le_sum (g := fun z => ENNReal.ofReal |v z| *
    ENNReal.ofReal A) (fun z hz => ?_)) |>.trans ?_
  · rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_eq_abs]
    exact mul_le_mul' le_rfl (hf z hz)
  · simp_rw [← ENNReal.ofReal_mul (abs_nonneg _)]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), Finset.mul_sum]
    apply ENNReal.ofReal_le_ofReal
    exact Finset.sum_le_sum fun _ _ => by rw [mul_comm]

/-- Compare the projection of every local direction with the projection of
the weighted anchor. -/
theorem anchor_moment {Ω Z : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (D : Finset Z) (v : Z → ℝ) (y : Z → Ω → Amb n) (y₀ : Ω → Amb n)
    (hv : ∀ z ∈ D, 0 ≤ v z) (hm : ∑ z ∈ D, v z = 1)
    (hy : ∀ z, Measurable (y z)) (hyn : ∀ z q, ‖y z q‖ ≤ 1)
    {A : ℝ} (hA : 0 ≤ A) (hch : ∀ z ∈ D, eLpNorm (y z - y₀) p μ ≤ ENNReal.ofReal A)
    (z : Z) (hz : z ∈ D) :
    let e := fun q => ∑ u ∈ D, v u • y u q
    eLpNorm (fun q => mobProjection (y z q) - mobProjection (e q)) p μ ≤
      ENNReal.ofReal (4 * A) := by
  dsimp only
  let e := fun q => ∑ u ∈ D, v u • y u q
  have hen (q : Ω) : ‖e q‖ ≤ 1 := by
    calc
      _ ≤ ∑ u ∈ D, ‖v u • y u q‖ := norm_sum_le _ _
      _ ≤ ∑ u ∈ D, v u := by
        apply Finset.sum_le_sum
        intro u hu
        rw [norm_smul, Real.norm_of_nonneg (hv u hu)]
        exact mul_le_of_le_one_right (hv u hu) (hyn u q)
      _ = _ := hm
  have he : Measurable e := Finset.measurable_sum _ fun u _ => (hy u).const_smul (v u)
  have hdist : eLpNorm (e - y₀) p μ ≤ ENNReal.ofReal A := by
    have heq : e - y₀ = fun q => ∑ u ∈ D, v u • (y u - y₀) q := by
      funext q
      simp only [Pi.sub_apply, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hm,
        one_smul, e]
    rw [heq]
    refine (weighted_moment μ hp D v (fun z => y z - y₀) hA hch).trans ?_
    have habs : ∑ z ∈ D, |v z| = 1 :=
      (Finset.sum_congr rfl fun z hz => abs_of_nonneg (hv z hz)).trans hm
    rw [habs, mul_one]
  have hdist' : eLpNorm (y z - e) p μ ≤ ENNReal.ofReal (2 * A) := by
    rw [show y z - e = y z - y₀ - (e - y₀) by abel]
    refine (eLpNorm_sub_le hp).trans (add_le_add (hch z hz) hdist |>.trans ?_)
    rw [← ENNReal.ofReal_add hA hA]
    apply ENNReal.ofReal_le_ofReal
    linarith
  refine (projection_moment μ p (y z) e (hy z) he (hyn z) hen).trans ?_
  refine (mul_le_mul' le_rfl hdist').trans ?_
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  linarith

/-- The weighted Gram identity for localized profiles. The microscopic
time factor cancels the counting normalization in each cell's Gram. -/
theorem gamma_identity {n R L : ℕ} [NeZero L] [NeZero R] {β r : ℝ} (hβ : 0 < β)
    (ρ : ℝ → ℝ) (c : ℝ) (S : ℕ → ℝ) (k : ℕ)
    (hb : 0 < S k) {m : ℝ} (hm : 1 ≤ m) (hmr : m = r / (L : ℝ) ^ k)
    (ζ h f g : E2 → ℝ) (D : Finset Lattice)
    (hf : ∀ z ∉ D, fieldWeight m⁻¹ (fieldLocalize ζ h m f) z = 0)
    (hg : ∀ z ∉ D, fieldWeight m⁻¹ (fieldLocalize ζ h m g) z = 0)
    (hD : ∀ z ∈ D, ∀ i, |(z i : ℝ)| ≤ 3 * m ^ 2)
    (hR : 8 * m ^ 2 * (L : ℝ) ^ k < R)
    (hy : Differentiable ℝ (mobDirection (n := n) (L := L) ρ c S k))
    (q : Config (Site R R) n) :
    fieldGamma (pointTime β r) (fieldSmoothAmbient (L := L) ρ c S k m ζ h f)
      (fieldSmoothAmbient (L := L) ρ c S k m ζ h g) q =
      m ^ 2 • ∑ z ∈ D, (fieldWeight m⁻¹ (fieldLocalize ζ h m f) z *
        fieldWeight m⁻¹ (fieldLocalize ζ h m g) z) •
        mobGram (S k / β) (mobDirection (L := L) ρ c S k)
          (mobCellSpins (fieldCorner R R (L ^ k) z) q) := by
  classical
  let w := fieldWeight m⁻¹ (fieldLocalize ζ h m f)
  let v := fieldWeight m⁻¹ (fieldLocalize ζ h m g)
  let e (z : Lattice) := mobSite (s := L ^ k) (fieldCorner R R (L ^ k) z)
  let y := mobDirection (n := n) (L := L) ρ c S k
  have he (z : Lattice) (hz : z ∈ D) : Function.Injective (e z) := by
    intro x y hxy
    exact (read_injective hm (pow_pos (NeZero.pos L) k) (by exact_mod_cast hR)
      (hD z hz) (hD z hz) hxy).2
  have hd (z : Lattice) (hz : z ∈ D) (u : Lattice) (hu : u ∈ D) (hzu : z ≠ u) :
      Disjoint (Set.range (e z)) (Set.range (e u)) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x, rfl⟩ ⟨y, hy'⟩
    exact hzu (read_injective hm (pow_pos (NeZero.pos L) k) (by exact_mod_cast hR)
      (hD z hz) (hD u hu) hy'.symm).1
  have hfun (F : E2 → ℝ) (hF : ∀ z ∉ D,
      fieldWeight m⁻¹ (fieldLocalize ζ h m F) z = 0) :
      fieldSmoothAmbient (t := R) (w := R) (n := n) (L := L) ρ c S k m ζ h F =
      fun a => ∑ z ∈ D, (Real.sqrt (S k) *
        fieldWeight m⁻¹ (fieldLocalize ζ h m F) z) • y (fun j => a (e z j)) := by
    funext a
    unfold fieldSmoothAmbient
    rw [tsum_eq_sum (s := D) (fun z hz => by rw [hF z hz, zero_smul]),
      Finset.smul_sum]
    simp only [smul_smul]
    rfl
  rw [hfun f hf, hfun g hg, gradient_disjoint_reads D e he hd y hy]
  have hcard : (Fintype.card (MobOffset (L ^ k)) : ℝ) = (L : ℝ) ^ (2 * k) := by
    simp [Fintype.card_prod, ← pow_add, two_mul]
  have hscale : pointTime β r * (Real.sqrt (S k) * Real.sqrt (S k)) =
      m ^ 2 * (Real.sqrt (S k / β * Fintype.card (MobOffset (L ^ k))) *
        Real.sqrt (S k / β * Fintype.card (MobOffset (L ^ k)))) := by
    rw [← sq, ← sq, Real.sq_sqrt hb.le, Real.sq_sqrt (by positivity), hcard,
      pointTime, hmr, two_mul, pow_add]
    have hL : (L : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne L
    field_simp [hL]
  rw [Finset.smul_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [smul_smul, smul_smul, mobGram, mobDirectionAdjoint,
    Matrix.transpose_smul, Matrix.transpose_transpose, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, smul_smul]
  congr 1
  · change pointTime β r * ((Real.sqrt (S k) * w z) * (Real.sqrt (S k) * v z)) =
      m ^ 2 * (w z * v z) * Real.sqrt (S k / β * Fintype.card (MobOffset (L ^ k))) *
        Real.sqrt (S k / β * Fintype.card (MobOffset (L ^ k)))
    linear_combination w z * v z * hscale

/-- Replacing the local Grams by the common projection and their scalar
covariance by the planar integral. -/
theorem weighted_covariance {Ω Z : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] {p : ℝ≥0∞} (hp : 1 ≤ p)
    (D : Finset Z) (v : Z → ℝ) (G : Z → Ω → Matrix (Fin n) (Fin n) ℝ)
    (P : Ω → Matrix (Fin n) (Fin n) ℝ) (hP : Measurable P) (hPn : ∀ q, ‖P q‖ ≤ 1)
    {A B C I : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hG : ∀ z ∈ D, eLpNorm (G z - P) p μ ≤ ENNReal.ofReal A)
    (hv : ∑ z ∈ D, |v z| ≤ B) (hc : |(∑ z ∈ D, v z) - I| ≤ C) :
    eLpNorm (fun q => (∑ z ∈ D, v z • G z q) - I • P q) p μ ≤
      ENNReal.ofReal (A * B + C) := by
  let F := fun q => ∑ z ∈ D, v z • (G z - P) q
  let H := ((∑ z ∈ D, v z) - I) • P
  have he : (fun q => (∑ z ∈ D, v z • G z q) - I • P q) = F + H := by
    funext q
    simp only [F, H, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_sub,
      Finset.sum_sub_distrib, ← Finset.sum_smul, sub_smul]
    abel
  have hF := (weighted_moment μ hp D v (fun z => G z - P) hA hG).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hv hA))
  have hP' : eLpNorm P p μ ≤ 1 := by
    simpa using eLpNorm_le_of_ae_bound (p := p) hP.aestronglyMeasurable (ae_of_all μ hPn)
  have hH : eLpNorm H p μ ≤ ENNReal.ofReal C := by
    dsimp [H]
    rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_eq_abs]
    exact (mul_le_mul' (ENNReal.ofReal_le_ofReal hc) hP').trans_eq (mul_one _)
  rw [he]
  refine (eLpNorm_add_le hp).trans (add_le_add hF hH |>.trans_eq ?_)
  rw [← ENNReal.ofReal_add (mul_nonneg hA hB) hC]

end

end SigmaModel.FieldValueGamma
