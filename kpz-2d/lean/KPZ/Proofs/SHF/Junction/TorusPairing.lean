module

public import KPZ.Statements.Window
public import KPZ.Defs.Semigroup
public import KPZ.Defs.Sec08
import KPZ.Proofs.SHF.Junction.TorusAverage
import KPZ.Proofs.Strong.Semigroup
import KPZ.Proofs.Foundations.Flow.Killing.Kernel
import KPZ.Proofs.Foundations.FeynmanKac.Measurability
import KPZ.Proofs.Sec08.MomentKernels.Potential
import KPZ.Proofs.Common.Cell

/-!
# Corollary 3.5 of the SHF paper on a torus: the three-particle semigroup on the torus

`paper-shf/sections/03-junction.tex:243` uses the bound `e^{Ct}` of the three-particle semigroup on
`L²` of the torus. With the plane bound `Strong.semigroupAllTimes` (the periodised potential), the
lattice invariance of the Feynman–Kac kernel (`Foundations.Killing.kernel_shift`) and the lattice
averaging `avg_pairing_sq_le`: for `F ≥ 0` vanishing off `cell³` and `G ≥ 0` periodic in each
point,
`(∫ F (k_T G))² ≤ e^{2CT} ∫ F² ∫_{cell³} G²` (`torus_semigroup_pairing`).

The fundamental domain is the half-open cell `[-l/2, l/2)⁶`; it contains `cell³` and is contained
in `cell³` up to the null set where a coordinate equals `-l/2`.
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace KPZ.SHF

/-- The lattice of translations of three points, `τ k = (l k_{i,·})_i`. -/
@[expose] public noncomputable def torusTau (l : ℝ≥0∞) :
    (Fin 3 × Fin 2 → ℤ) →+ (Fin 3 → Plane) where
  toFun k i := l.toReal • WithLp.toLp 2 (fun j => (k (i, j) : ℝ))
  map_zero' := by
    funext i
    ext j
    simp
  map_add' k k' := by
    funext i
    ext j
    simp [mul_add]

/-- The half-open cell `[-l/2, l/2)⁶`. -/
@[expose] public def torusBox (l : ℝ≥0∞) : Set (Fin 3 → Plane) :=
  {x | ∀ i j, -(l.toReal / 2) ≤ x i j ∧ x i j < l.toReal / 2}

private theorem torusTau_apply (l : ℝ≥0∞) (k : Fin 3 × Fin 2 → ℤ) (x : Fin 3 → Plane) (i : Fin 3)
    (j : Fin 2) : (x - torusTau l k) i j = x i j - l.toReal * k (i, j) := by
  simp [torusTau]

private theorem torusTau_mem (l : ℝ≥0∞) (k : Fin 3 × Fin 2 → ℤ) (i : Fin 3) :
    torusTau l k i ∈ lattice l :=
  ⟨fun j => k (i, j), rfl⟩

private theorem torusBox_measurable (l : ℝ≥0∞) : MeasurableSet (torusBox l) := by
  have : torusBox l = ⋂ i, ⋂ j, ({x : Fin 3 → Plane | -(l.toReal / 2) ≤ x i j} ∩
      {x | x i j < l.toReal / 2}) := by
    ext x
    simp [torusBox]
  rw [this]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
  have hm : Measurable fun x : Fin 3 → Plane => x i j := by fun_prop
  exact (measurableSet_le measurable_const hm).inter (measurableSet_lt hm measurable_const)

private theorem torusBox_disj {l : ℝ≥0∞} (hL : 0 < l.toReal) (k k' : Fin 3 × Fin 2 → ℤ)
    (x : Fin 3 → Plane) (h : x - torusTau l k ∈ torusBox l) (h' : x - torusTau l k' ∈ torusBox l) :
    k = k' := by
  funext ⟨i, j⟩
  have h₁ := h i j
  have h₂ := h' i j
  rw [torusTau_apply] at h₁ h₂
  have hlt : ((k (i, j) - k' (i, j) : ℤ) : ℝ) < 1 := by
    push_cast
    by_contra hc
    have := not_lt.1 hc
    nlinarith
  have hgt : (-1 : ℝ) < ((k (i, j) - k' (i, j) : ℤ) : ℝ) := by
    push_cast
    by_contra hc
    have := not_lt.1 hc
    nlinarith
  have h1 : k (i, j) - k' (i, j) < 1 := by exact_mod_cast hlt
  have h2 : -1 < k (i, j) - k' (i, j) := by exact_mod_cast hgt
  omega

private theorem torusBox_cov {l : ℝ≥0∞} (hL : 0 < l.toReal) (x : Fin 3 → Plane) :
    ∃ k, x - torusTau l k ∈ torusBox l := by
  refine ⟨fun p => ⌊x p.1 p.2 / l.toReal + 1 / 2⌋, fun i j => ?_⟩
  rw [torusTau_apply]
  have h₁ := Int.floor_le (x i j / l.toReal + 1 / 2)
  have h₂ := Int.lt_floor_add_one (x i j / l.toReal + 1 / 2)
  set m : ℝ := (⌊x i j / l.toReal + 1 / 2⌋ : ℝ)
  have he : x i j = l.toReal * (x i j / l.toReal) := by field_simp
  constructor
  · have : l.toReal * m ≤ l.toReal * (x i j / l.toReal) + l.toReal / 2 := by nlinarith
    linarith
  · have : l.toReal * (x i j / l.toReal) + l.toReal / 2 < l.toReal * m + l.toReal := by nlinarith
    linarith

/-- `torusBox` is contained in `cell³` up to a null set. -/
private theorem torusBox_ae_subset {l : ℝ≥0∞} (hl : l ≠ ⊤) (hL : 0 < l.toReal) :
    ∀ᵐ x : Fin 3 → Plane, x ∈ torusBox l → x ∈ univ.pi fun _ => cell l := by
  have hcoord (i : Fin 3) (j : Fin 2) : ∀ᵐ x : Fin 3 → Plane, x i j ≠ -(l.toReal / 2) :=
    Measure.tendsto_eval_ae_ae (μ := fun _ : Fin 3 => (volume : Measure Plane))
      (KPZ.ae_coord_ne j (-(l.toReal / 2)))
  filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 (hcoord i)] with x hx hD
  intro i _
  rw [KPZ.cell_mem_iff hl hL]
  intro j
  rw [abs_lt]
  exact ⟨lt_of_le_of_ne (hD i j).1 (Ne.symm (hx i j)), (hD i j).2⟩

/-- `cell³` is contained in `torusBox`. -/
private theorem cell_subset_torusBox {l : ℝ≥0∞} (hl : l ≠ ⊤) (hL : 0 < l.toReal) :
    (univ.pi fun _ : Fin 3 => cell l) ⊆ torusBox l := by
  intro x hx i j
  have h := (KPZ.cell_mem_iff hl hL (x i)).1 (hx i (mem_univ _)) j
  rw [abs_lt] at h
  exact ⟨h.1.le, h.2⟩

/-- **The three-particle semigroup on the torus**: for `F ≥ 0` vanishing off `cell³` and `G ≥ 0`
periodic in each point, `(∫ F (k_T G))² ≤ e^{2CT} ∫ F² ∫_{cell³} G²`. -/
public theorem torus_semigroup_pairing (η : Mollifier) (C₀ : ℝ) (hC₀ : 1 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d v : ℝ), Window C₀ d v → ∀ l : ℝ≥0∞, 8 ≤ l → l < ⊤ →
    ENNReal.ofReal d ≤ l → ∀ T : ℝ, 0 < T →
    ∀ F G : (Fin 3 → Plane) → ℝ≥0∞, Measurable F → Measurable G →
      (∀ a, a ∉ (univ.pi fun _ : Fin 3 => cell l) → F a = 0) →
      (∀ b β, (∀ i, β i ∈ lattice l) → G (b + β) = G b) →
      (∫⁻ a, F a * ∫⁻ b, feynmanKacKernel (pairSumPotential η d v l) 0 T a b * G b) ^ 2 ≤
        ENNReal.ofReal (Real.exp (C * T) ^ 2) * (∫⁻ a, F a ^ 2) *
          ∫⁻ b in univ.pi (fun _ : Fin 3 => cell l), G b ^ 2 := by
  obtain ⟨C, hC, hsg⟩ := Strong.semigroupAllTimes η C₀ hC₀
  refine ⟨C, hC, ?_⟩
  intro d v hw l hl8 hlt hdl T hT F G hF hG hFD hGper
  have hl : 0 < l := (by norm_num : (0 : ℝ≥0∞) < 8).trans_le hl8
  have hL : 0 < l.toReal := ENNReal.toReal_pos hl.ne' hlt.ne
  have hV := (moments_continuous_pairSumPotential η (v := v) hw.d_pos hl 3).measurable
  have hK0 := Foundations.feynmanKacMeasurability 3 _ hV
  have hK₁ : Measurable fun p : (Fin 3 → Plane) × (Fin 3 → Plane) =>
      feynmanKacKernel (pairSumPotential η d v l) (0 : Fin 3 → Plane) T p.1 p.2 :=
    hK0.comp (f := fun p : (Fin 3 → Plane) × (Fin 3 → Plane) => ((T, (0 : Fin 3 → Plane)), p))
      (measurable_const.prodMk measurable_id)
  set K := feynmanKacKernel (pairSumPotential η d v l) (0 : Fin 3 → Plane) T with hKdef
  have hK : Measurable (Function.uncurry K) := hK₁
  have hKinv : ∀ k a b, K (a + torusTau l k) (b + torusTau l k) = K a b := fun k a b =>
    Foundations.Killing.kernel_shift η hw.d_pos hl T a b (torusTau l k) (torusTau_mem l k)
  have hop : ∀ f : (Fin 3 → Plane) → ℝ≥0∞, Measurable f →
      ∫⁻ x, (∫⁻ y, K x y * f y) ^ 2 ≤ ENNReal.ofReal (Real.exp (C * T)) ^ 2 * ∫⁻ y, f y ^ 2 := by
    intro f hf
    rw [← ENNReal.ofReal_pow (Real.exp_pos _).le]
    exact hsg d v hw l hl8 hdl T hT 3 (Or.inr rfl) 0 f hf
  have h := avg_pairing_sq_le (μ := (volume : Measure (Fin 3 → Plane))) (torusTau l)
    (torusBox_measurable l) (torusBox_disj hL) (torusBox_cov hL) hK hKinv hop hF hG
    (fun x hx => hFD x fun hc => hx (cell_subset_torusBox hlt.ne hL hc))
    (fun k x => hGper x _ (torusTau_mem l k))
  rw [← ENNReal.ofReal_pow (Real.exp_pos _).le] at h
  refine h.trans (mul_le_mul' le_rfl ?_)
  exact lintegral_mono' (Measure.restrict_mono_ae (torusBox_ae_subset hlt.ne hL)) le_rfl

end KPZ.SHF
