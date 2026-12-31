module

public import Phi44.Proofs.S1314.Cubic.FormIntegration

/-!
# Scalar and gradient L² estimates

The norm and pairing calculations are made in the true L² spaces
with explicit membership, as required for the energy comparison.
-/

open Matrix MeasureTheory
open scoped ENNReal ComplexConjugate

namespace Phi44.Proofs

variable {X Y : Type} [Fintype Y] {μ : Measure (X → ℝ)}

@[expose] public noncomputable def cubicNorm (μ : Measure (X → ℝ)) (F : (X → ℝ) → ℂ) : ℝ :=
  Real.sqrt (sqNorm μ F).toReal

@[expose] public noncomputable def cubicFieldNorm (μ : Measure (X → ℝ)) (F : (X → ℝ) → Y → ℂ) : ℝ :=
  Real.sqrt (sqNormField μ F).toReal

public theorem cubic_norm_of_memLp {F : (X → ℝ) → ℂ} (hF : MemLp F 2 μ) :
    cubicNorm μ F = ‖hF.toLp F‖ := by
  unfold cubicNorm sqNorm
  rw [← cubic_Lp_norm_sq hF, Real.sqrt_sq (norm_nonneg _)]

public theorem cubic_fieldNorm_of_memLp {G : (X → ℝ) → Y → ℂ} (hG : ∀ i, MemLp (fun φ => G φ i) 2 μ) :
    cubicFieldNorm μ G = ‖(cubic_vector_memLp hG).toLp (fun φ => WithLp.toLp 2 (G φ))‖ := by
  unfold cubicFieldNorm
  rw [← cubic_vector_norm_sq hG, Real.sqrt_sq (norm_nonneg _)]

public theorem cubic_norm_add {F G : (X → ℝ) → ℂ} (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) :
    cubicNorm μ (F + G) ≤ cubicNorm μ F + cubicNorm μ G := by
  rw [cubic_norm_of_memLp (hF.add hG), cubic_norm_of_memLp hF, cubic_norm_of_memLp hG, MemLp.toLp_add]
  exact norm_add_le ..

public theorem cubic_norm_smul {F : (X → ℝ) → ℂ} (hF : MemLp F 2 μ) (a : ℂ) :
    cubicNorm μ (a • F) = ‖a‖ * cubicNorm μ F := by
  rw [cubic_norm_of_memLp (hF.const_smul a), cubic_norm_of_memLp hF, MemLp.toLp_const_smul, norm_smul]

public theorem cubic_fieldNorm_add {F G : (X → ℝ) → Y → ℂ}
    (hF : ∀ i, MemLp (fun φ => F φ i) 2 μ) (hG : ∀ i, MemLp (fun φ => G φ i) 2 μ) :
    cubicFieldNorm μ (F + G) ≤ cubicFieldNorm μ F + cubicFieldNorm μ G := by
  have h : ∀ i, MemLp (fun φ => (F + G) φ i) 2 μ := fun i => (hF i).add (hG i)
  rw [cubic_fieldNorm_of_memLp h, cubic_fieldNorm_of_memLp hF, cubic_fieldNorm_of_memLp hG]
  have he : (cubic_vector_memLp h).toLp (fun φ => WithLp.toLp 2 ((F + G) φ)) =
      (cubic_vector_memLp hF).toLp (fun φ => WithLp.toLp 2 (F φ)) +
        (cubic_vector_memLp hG).toLp (fun φ => WithLp.toLp 2 (G φ)) := by
    rw [← MemLp.toLp_add]
    rfl
  rw [he]
  exact norm_add_le ..

public theorem cubic_fieldNorm_smul {G : (X → ℝ) → Y → ℂ}
    (hG : ∀ i, MemLp (fun φ => G φ i) 2 μ) (a : ℂ) :
    cubicFieldNorm μ (a • G) = ‖a‖ * cubicFieldNorm μ G := by
  have h : ∀ i, MemLp (fun φ => (a • G) φ i) 2 μ := fun i => (hG i).const_smul a
  rw [cubic_fieldNorm_of_memLp h, cubic_fieldNorm_of_memLp hG, ← norm_smul,
    ← MemLp.toLp_const_smul]
  rfl

public theorem cubic_fieldNorm_mul_real {G : (X → ℝ) → Y → ℂ}
    (hG : ∀ i, MemLp (fun φ => G φ i) 2 μ) {a : ℝ} (ha : 0 ≤ a) :
    cubicFieldNorm μ (a • G) = a * cubicFieldNorm μ G := by
  have he : a • G = (a : ℂ) • G := by
    funext φ i
    exact Complex.real_smul
  rw [he, cubic_fieldNorm_smul hG, Complex.norm_real, Real.norm_of_nonneg ha]

public theorem cubic_fieldNorm_self_pairing {G : (X → ℝ) → Y → ℂ}
    (hG : ∀ i, MemLp (fun φ => G φ i) 2 μ) :
    l2InnerField μ G G = ((sqNormField μ G).toReal : ℂ) := by
  rw [← cubic_vector_inner hG hG, inner_self_eq_norm_sq_to_K]
  have h := cubic_vector_norm_sq hG
  exact (Complex.ofReal_pow _ 2).symm.trans (congrArg Complex.ofReal h)

public theorem cubic_norm_le_of_sq_le {F : (X → ℝ) → ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : sqNorm μ F ≤ ENNReal.ofReal (c ^ 2)) : cubicNorm μ F ≤ c := by
  unfold cubicNorm
  have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal (sq_nonneg _)] at he
  exact (Real.sqrt_le_sqrt he).trans_eq (Real.sqrt_sq hc)

public theorem cubic_fieldNorm_sq (G : (X → ℝ) → Y → ℂ) :
    cubicFieldNorm μ G ^ 2 = (sqNormField μ G).toReal :=
  Real.sq_sqrt ENNReal.toReal_nonneg

public theorem cubic_norm_finset_sum {I : Type} (s : Finset I) (F : I → (X → ℝ) → ℂ)
    (hF : ∀ i ∈ s, MemLp (F i) 2 μ) :
    cubicNorm μ (fun φ => ∑ i ∈ s, F i φ) ≤ ∑ i ∈ s, cubicNorm μ (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cubicNorm, sqNorm]
  | insert x s hx ih =>
    have hfx := hF x (Finset.mem_insert_self _ _)
    have hfs (i : I) (hi : i ∈ s) := hF i (Finset.mem_insert_of_mem hi)
    have hsum : MemLp (fun φ => ∑ i ∈ s, F i φ) 2 μ := memLp_finsetSum _ hfs
    simp only [Finset.sum_insert hx]
    exact (cubic_norm_add hfx hsum).trans (add_le_add le_rfl (ih hfs))

public theorem cubic_fieldNorm_sq_sum {G : (X → ℝ) → Y → ℂ}
    (hG : ∀ i, MemLp (fun φ => G φ i) 2 μ) :
    cubicFieldNorm μ G ^ 2 = ∑ i, cubicNorm μ (fun φ => G φ i) ^ 2 := by
  have hh (i : Y) : AEMeasurable (fun φ => ‖G φ i‖ₑ ^ 2) μ :=
    ((hG i).aestronglyMeasurable.enorm).pow_const _
  have hn (i : Y) : sqNorm μ (fun φ => G φ i) < ∞ := by
    unfold sqNorm
    have h := (hG i).eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) (hG i).aestronglyMeasurable] at h
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat] at h
    by_contra! htop
    rw [top_le_iff.mp htop, ENNReal.top_rpow_of_pos (by norm_num)] at h
    exact (lt_irrefl ∞) h
  simp only [cubicFieldNorm, cubicNorm, Real.sq_sqrt ENNReal.toReal_nonneg, sqNormField]
  rw [lintegral_finsetSum' _ (fun i _ => hh i)]
  exact ENNReal.toReal_sum (fun i _ => (hn i).ne)


end Phi44.Proofs
