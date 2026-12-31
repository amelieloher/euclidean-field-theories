module

public import Phi44.Defs.S12.Tuned
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Phi44.Proofs.S1314.Cubic.RateIntegration
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# The rate identity for the weak Dirichlet form

Embed scalar fields and their vector gradients into Hilbert (L^2).
The graph of admissible weak gradients is a real submodule, so the
rate-integration identity applies to the actual form resolvent.
-/

open Filter MeasureTheory Set
open scoped ENNReal Interval InnerProductSpace ComplexConjugate

namespace Phi44.Proofs

variable {X Y : Type} [Fintype Y]

public theorem cubic_scalar_inner {μ : Measure (X → ℝ)} {f g : (X → ℝ) → ℂ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪hf.toLp f, hg.toLp g⟫_ℂ = l2Inner μ f g := by
  rw [L2.inner_def, l2Inner]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  rw [hx, hy, RCLike.inner_apply, mul_comm]

public theorem cubic_vector_memLp {μ : Measure (X → ℝ)} {v : (X → ℝ) → Y → ℂ}
    (hv : ∀ i, MemLp (fun φ => v φ i) 2 μ) :
    MemLp (fun φ => (WithLp.toLp 2 (v φ) : EuclideanSpace ℂ Y)) 2 μ :=
  MemLp.of_eval_piLp hv

public theorem cubic_vector_inner {μ : Measure (X → ℝ)}
    {v w : (X → ℝ) → Y → ℂ}
    (hv : ∀ i, MemLp (fun φ => v φ i) 2 μ) (hw : ∀ i, MemLp (fun φ => w φ i) 2 μ) :
    ⟪(cubic_vector_memLp hv).toLp (fun φ => WithLp.toLp 2 (v φ)),
      (cubic_vector_memLp hw).toLp (fun φ => WithLp.toLp 2 (w φ))⟫_ℂ = l2InnerField μ v w := by
  rw [L2.inner_def, l2InnerField]
  apply integral_congr_ae
  filter_upwards [(cubic_vector_memLp hv).coeFn_toLp, (cubic_vector_memLp hw).coeFn_toLp] with φ hvφ hwφ
  rw [hvφ, hwφ, PiLp.inner_apply]
  simp only [RCLike.inner_apply, mul_comm]

public theorem cubic_Lp_norm_sq {E : Type} [NormedAddCommGroup E]
    {μ : Measure (X → ℝ)} {f : (X → ℝ) → E} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = (∫⁻ φ, ‖f φ‖ₑ ^ 2 ∂μ).toReal := by
  rw [Lp.norm_def, eLpNorm_congr_ae hf.coeFn_toLp, ← ENNReal.toReal_pow,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
  rw [← ENNReal.rpow_ofNat, ← ENNReal.rpow_mul]
  norm_num

/-- Scalar Cauchy–Schwarz for the complex pairing of Section 12. -/
public theorem cubic_l2Inner_bound {μ : Measure (X → ℝ)} {f g : (X → ℝ) → ℂ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ‖l2Inner μ f g‖ ≤ Real.sqrt (sqNorm μ f).toReal * Real.sqrt (sqNorm μ g).toReal := by
  unfold sqNorm
  rw [← cubic_scalar_inner hf hg,
    ← cubic_Lp_norm_sq hf, ← cubic_Lp_norm_sq hg, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  exact norm_inner_le_norm _ _

public theorem cubic_vector_norm_sq {μ : Measure (X → ℝ)} {v : (X → ℝ) → Y → ℂ}
    (hv : ∀ i, MemLp (fun φ => v φ i) 2 μ) :
    ‖(cubic_vector_memLp hv).toLp (fun φ => WithLp.toLp 2 (v φ))‖ ^ 2 = (sqNormField μ v).toReal := by
  rw [cubic_Lp_norm_sq, sqNormField]
  congr 1
  apply lintegral_congr
  intro φ
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- Cauchy–Schwarz for vector fields in (e.tested) and (e.testedR). -/
public theorem cubic_l2InnerField_bound {μ : Measure (X → ℝ)} {v w : (X → ℝ) → Y → ℂ}
    (hv : ∀ i, MemLp (fun φ => v φ i) 2 μ) (hw : ∀ i, MemLp (fun φ => w φ i) 2 μ) :
    ‖l2InnerField μ v w‖ ≤ Real.sqrt (sqNormField μ v).toReal * Real.sqrt (sqNormField μ w).toReal := by
  rw [← cubic_vector_inner hv hw, ← cubic_vector_norm_sq hv, ← cubic_vector_norm_sq hw,
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  exact norm_inner_le_norm _ _

variable [Fintype X] [DecidableEq X]

private theorem cubic_weakGrad_zero (μ : Measure (X → ℝ)) : IsWeakGrad μ 0 0 := by
  refine ⟨MemLp.zero, fun _ => MemLp.zero, fun ψ _ _ x => ?_⟩
  simp

private theorem cubic_weakGrad_add {μ : Measure (X → ℝ)} {f g : (X → ℝ) → ℂ}
    {v w : (X → ℝ) → X → ℂ} (hf : IsWeakGrad μ f v) (hg : IsWeakGrad μ g w) :
    IsWeakGrad μ (f + g) (v + w) := by
  refine ⟨hf.1.add hg.1, fun i => (hf.2.1 i).add (hg.2.1 i), fun ψ hs hc i => ?_⟩
  obtain ⟨hfi, hvi, hfe⟩ := hf.2.2 ψ hs hc i
  obtain ⟨hgi, hwi, hge⟩ := hg.2.2 ψ hs hc i
  simp only [Pi.add_apply, add_mul]
  exact ⟨hfi.add hgi, hvi.add hwi, by
    rw [integral_add hfi hgi, integral_add hvi hwi, hfe, hge, neg_add]⟩

private theorem cubic_weakGrad_smul {μ : Measure (X → ℝ)} {f : (X → ℝ) → ℂ}
    {v : (X → ℝ) → X → ℂ} (hf : IsWeakGrad μ f v) (a : ℝ) :
    IsWeakGrad μ (a • f) (a • v) := by
  refine ⟨hf.1.const_smul a, fun i => (hf.2.1 i).const_smul a, fun ψ hs hc i => ?_⟩
  obtain ⟨hfi, hvi, hfe⟩ := hf.2.2 ψ hs hc i
  simp only [Pi.smul_apply, smul_mul_assoc]
  exact ⟨hfi.smul a, hvi.smul a, by rw [integral_smul, integral_smul, hfe, smul_neg]⟩

@[expose] public noncomputable def cubic_form_graph (μ : Measure (X → ℝ)) (S : Submodule ℝ ((X → ℝ) → ℂ)) :
    Submodule ℝ (Lp ℂ 2 μ × Lp (EuclideanSpace ℂ X) 2 μ) where
  carrier := {u | ∃ f v, ∃ h : IsWeakGrad μ f v, f ∈ S ∧
    u = (h.1.toLp f, (cubic_vector_memLp h.2.1).toLp (fun φ => WithLp.toLp 2 (v φ)))}
  zero_mem' := by
    refine ⟨0, 0, cubic_weakGrad_zero μ, S.zero_mem, ?_⟩
    rw [MemLp.toLp_zero]
    have he : (fun φ : X → ℝ => (WithLp.toLp 2 ((0 : (X → ℝ) → X → ℂ) φ) : EuclideanSpace ℂ X)) = 0 := rfl
    simp_rw [he, MemLp.toLp_zero]
    rfl
  add_mem' := by
    rintro u u' ⟨f, v, hf, hfS, rfl⟩ ⟨g, w, hg, hgS, rfl⟩
    refine ⟨f + g, v + w, cubic_weakGrad_add hf hg, S.add_mem hfS hgS, ?_⟩
    rw [Prod.mk_add_mk, ← MemLp.toLp_add, ← MemLp.toLp_add]
    rfl
  smul_mem' := by
    rintro a u ⟨f, v, hf, hfS, rfl⟩
    refine ⟨a • f, a • v, cubic_weakGrad_smul hf a, S.smul_mem a hfS, ?_⟩
    rw [Prod.smul_mk, ← MemLp.toLp_const_smul, ← MemLp.toLp_const_smul]
    rfl

/-- The rate identity (e.energy) applies to `IsFormResolvent` with its
actual weak gradients and squared norms. The energy in the interval
integral is continuous at positive rates. -/
public theorem cubic_weak_form_rate_integration (μ : Measure (X → ℝ))
    (S : Submodule ℝ ((X → ℝ) → ℂ)) (z : (X → ℝ) → ℂ) (hz : MemLp z 2 μ)
    (f : ℝ → (X → ℝ) → ℂ) (v : ℝ → (X → ℝ) → X → ℂ)
    (h : ∀ s > 0, IsFormResolvent μ S s z (f s) (v s))
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    b ^ 2 * (sqNorm μ (f b)).toReal =
      a ^ 2 * (sqNorm μ (f a)).toReal + a * (sqNormField μ (v a)).toReal -
      b * (sqNormField μ (v b)).toReal + ∫ s in a..b, (sqNormField μ (v s)).toReal := by
  classical
  let E : InnerProductSpace ℝ (Lp ℂ 2 μ) := InnerProductSpace.rclikeToReal ℂ _
  let V : InnerProductSpace ℝ (Lp (EuclideanSpace ℂ X) 2 μ) := InnerProductSpace.rclikeToReal ℂ _
  let : Inner ℝ (Lp ℂ 2 μ) := E.toInner
  let : Inner ℝ (Lp (EuclideanSpace ℂ X) 2 μ) := V.toInner
  let F (s : ℝ) := if hs : 0 < s then (h s hs).2.2.1.1.toLp (f s) else 0
  let G (s : ℝ) := if hs : 0 < s then
    (cubic_vector_memLp (h s hs).2.2.1.2.1).toLp (fun φ => WithLp.toLp 2 (v s φ)) else 0
  have hgraph : ∀ s > 0, (F s, G s) ∈ cubic_form_graph μ S ∧
      ∀ w ∈ cubic_form_graph μ S,
        ⟪w.2, G s⟫_ℝ + s * ⟪w.1, F s⟫_ℝ = ⟪w.1, hz.toLp z⟫_ℝ := by
    intro s hs
    dsimp only [F, G]
    rw [dite_eq_left hs, dite_eq_left hs]
    refine ⟨⟨f s, v s, (h s hs).2.2.1, (h s hs).2.1, rfl⟩, ?_⟩
    rintro w ⟨k, w₀, hw, hk, rfl⟩
    change (⟪_, _⟫_ℂ).re + s * (⟪_, _⟫_ℂ).re = (⟪_, _⟫_ℂ).re
    rw [cubic_vector_inner hw.2.1 (h s hs).2.2.1.2.1,
      cubic_scalar_inner hw.1 (h s hs).2.2.1.1, cubic_scalar_inner hw.1 hz]
    simpa only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      using congrArg Complex.re ((h s hs).2.2.2 k w₀ hk hw)
  have he := form_resolvent_rate_integration (E := Lp ℂ 2 μ) (F := Lp (EuclideanSpace ℂ X) 2 μ) (cubic_form_graph μ S) (hz.toLp z) F G hgraph ha hab
  have hfn s (hs : 0 < s) : ‖F s‖ ^ 2 = (sqNorm μ (f s)).toReal := by
    simp only [F, dite_eq_left hs]
    exact cubic_Lp_norm_sq _
  have hgn s (hs : 0 < s) : ‖G s‖ ^ 2 = (sqNormField μ (v s)).toReal := by
    simp only [G, dite_eq_left hs]
    exact cubic_vector_norm_sq (h s hs).2.2.1.2.1
  have hi : (∫ s in a..b, ‖G s‖ ^ 2) = ∫ s in a..b, (sqNormField μ (v s)).toReal := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hab]
    exact fun s hs => hgn s (ha.trans_le hs.1)
  rwa [hfn a ha, hfn b (ha.trans_le hab), hgn a ha, hgn b (ha.trans_le hab), hi] at he

omit [Fintype X] [DecidableEq X] in
private theorem cubic_l2Inner_smul {μ : Measure (X → ℝ)} (f g : (X → ℝ) → ℂ) (a : ℝ) :
    l2Inner μ f (a • g) = (a : ℂ) * l2Inner μ f g := by
  unfold l2Inner
  simp only [Pi.smul_apply, Complex.real_smul, mul_left_comm (conj (_ : ℂ)) (a : ℂ), integral_const_mul]

omit [Fintype X] [DecidableEq X] in
private theorem cubic_l2Inner_symm {μ : Measure (X → ℝ)} {f g : (X → ℝ) → ℂ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    conj (l2Inner μ g f) = l2Inner μ f g := by
  rw [← cubic_scalar_inner hf hg, ← cubic_scalar_inner hg hf, inner_conj_symm]

omit [Fintype X] [DecidableEq X] in
private theorem cubic_l2InnerField_symm {μ : Measure (X → ℝ)} {v w : (X → ℝ) → Y → ℂ}
    (hv : ∀ i, MemLp (fun φ => v φ i) 2 μ) (hw : ∀ i, MemLp (fun φ => w φ i) 2 μ) :
    conj (l2InnerField μ w v) = l2InnerField μ v w := by
  rw [← cubic_vector_inner hv hw, ← cubic_vector_inner hw hv, inner_conj_symm]

/-- The normalized datum in Step 4 recovers the source-resolvent norm
by testing each of the two variational equations with the other solution. -/
public theorem cubic_test_normalized_source {μ : Measure (X → ℝ)} {S : Set ((X → ℝ) → ℂ)}
    {s : ℝ} {z f b : (X → ℝ) → ℂ} {v w : (X → ℝ) → X → ℂ}
    (hf : IsFormResolvent μ S s z f v) (hn : 0 < (sqNorm μ f).toReal)
    (hb : IsFormResolvent μ S s ((Real.sqrt (sqNorm μ f).toReal)⁻¹ • f) b w) :
    l2Inner μ b z = (Real.sqrt (sqNorm μ f).toReal : ℂ) := by
  have he := hf.2.2.2 b w hb.2.1 hb.2.2.1
  have he' := congrArg conj (hb.2.2.2 f v hf.2.1 hf.2.2.1)
  simp only [map_add, map_mul, Complex.conj_ofReal, cubic_l2InnerField_symm hb.2.2.1.2.1 hf.2.2.1.2.1,
    cubic_l2Inner_symm hb.2.2.1.1 hf.2.2.1.1] at he'
  rw [← he, he', cubic_l2Inner_smul, map_mul, Complex.conj_ofReal]
  have hfm : MemLp f 2 μ := hf.2.2.1.1
  have hff : l2Inner μ f f = ((sqNorm μ f).toReal : ℂ) := by
    rw [← cubic_scalar_inner hfm hfm, inner_self_eq_norm_sq_to_K]
    have heq : ‖hfm.toLp f‖ ^ 2 = (sqNorm μ f).toReal := cubic_Lp_norm_sq hfm
    exact (Complex.ofReal_pow ‖hfm.toLp f‖ 2).symm.trans (congrArg Complex.ofReal heq)
  rw [hff, Complex.conj_ofReal, ← Complex.ofReal_mul]
  have ht := Real.sqrt_pos.2 hn
  congr 1
  calc
    _ = (Real.sqrt (sqNorm μ f).toReal)⁻¹ * (Real.sqrt (sqNorm μ f).toReal) ^ 2 :=
      congrArg ((Real.sqrt (sqNorm μ f).toReal)⁻¹ * ·) (Real.sq_sqrt hn.le).symm
    _ = _ := by rw [pow_two, ← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]

/-- The orthogonal sector is a submodule when the wave lies in `L²`. -/
@[expose] public def cubicSectorSubmodule {N : ℕ} [NeZero N] (μ : Measure (TorusField N))
    (k : TorusSite N) (hY : MemLp (wave k) 2 μ) : Submodule ℝ (TorusField N → ℂ) where
  carrier := sectorPerp μ k
  zero_mem' := by
    exact ⟨hY, MemLp.zero, fun _ => ae_of_all _ fun _ => (mul_zero _).symm,
      by simp [l2Inner]⟩
  add_mem' := by
    intro f g hf hg
    change f ∈ sectorPerp μ k at hf
    change g ∈ sectorPerp μ k at hg
    refine ⟨hY, hf.2.1.add hg.2.1, ?_, ?_⟩
    · intro a
      filter_upwards [hf.2.2.1 a, hg.2.2.1 a] with φ h₁ h₂
      simp only [Pi.add_apply, h₁, h₂, mul_add]
    · rw [← cubic_scalar_inner hY (hf.2.1.add hg.2.1), MemLp.toLp_add hf.2.1 hg.2.1, inner_add_right,
        cubic_scalar_inner hY hf.2.1, cubic_scalar_inner hY hg.2.1, hf.2.2.2, hg.2.2.2, add_zero]
  smul_mem' := by
    intro a f hf
    change f ∈ sectorPerp μ k at hf
    refine ⟨hY, hf.2.1.const_smul a, ?_, ?_⟩
    · intro u
      filter_upwards [hf.2.2.1 u] with φ hφ
      simp only [Pi.smul_apply, hφ, Complex.real_smul]
      ring
    · rw [cubic_l2Inner_smul, hf.2.2.2, mul_zero]

/-- The energy norm of a form resolvent is at most `1 / (2√s)`
times the norm of its datum (line 4814). -/
public theorem cubic_form_resolvent_gradient_bound {X : Type} [Fintype X] [DecidableEq X]
    {μ : Measure (X → ℝ)} {S : Set ((X → ℝ) → ℂ)} {s : ℝ} (hs : 0 < s)
    {z f : (X → ℝ) → ℂ} {v : (X → ℝ) → X → ℂ} (h : IsFormResolvent μ S s z f v) :
    Real.sqrt (sqNormField μ v).toReal ≤ Real.sqrt (sqNorm μ z).toReal / (2 * Real.sqrt s) := by
  let f₂ := h.2.2.1.1.toLp f
  let v₂ := (cubic_vector_memLp h.2.2.1.2.1).toLp (fun φ => WithLp.toLp 2 (v φ))
  let z₂ := h.1.toLp z
  have he := h.2.2.2 f v h.2.1 h.2.2.1
  rw [← cubic_vector_inner h.2.2.1.2.1 h.2.2.1.2.1,
    ← cubic_scalar_inner h.2.2.1.1 h.2.2.1.1, ← cubic_scalar_inner h.2.2.1.1 h.1] at he
  change ⟪v₂, v₂⟫_ℂ + (s : ℂ) * ⟪f₂, f₂⟫_ℂ = ⟪f₂, z₂⟫_ℂ at he
  have he' : ‖v₂‖ ^ 2 + s * ‖f₂‖ ^ 2 = (⟪f₂, z₂⟫_ℂ).re := by
    have hh := congrArg Complex.re he
    have hvre : Complex.re ⟪v₂, v₂⟫_ℂ = ‖v₂‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) v₂
    have hfre : Complex.re ⟪f₂, f₂⟫_ℂ = ‖f₂‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) f₂
    rwa [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, hvre, hfre] at hh
  have hi : (⟪f₂, z₂⟫_ℂ).re ≤ ‖f₂‖ * ‖z₂‖ :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  rw [← he'] at hi
  have hsq : 0 ≤ (2 * s * ‖f₂‖ - ‖z₂‖) ^ 2 := sq_nonneg _
  have hh : (2 * Real.sqrt s * ‖v₂‖) ^ 2 ≤ ‖z₂‖ ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hs.le]
    nlinarith only [hsq, mul_le_mul_of_nonneg_left hi (show 0 ≤ 4 * s by positivity)]
  have hsqrt := (pow_le_pow_iff_left₀ (show 0 ≤ 2 * Real.sqrt s * ‖v₂‖ by positivity)
    (norm_nonneg z₂) (by decide : 2 ≠ 0)).mp hh
  have hv : Real.sqrt (sqNormField μ v).toReal = ‖v₂‖ := by
    rw [← cubic_vector_norm_sq h.2.2.1.2.1, Real.sqrt_sq (norm_nonneg v₂)]
  have hz : Real.sqrt (sqNorm μ z).toReal = ‖z₂‖ := by
    unfold sqNorm
    rw [← cubic_Lp_norm_sq h.1, Real.sqrt_sq (norm_nonneg z₂)]
  rw [hv, hz]
  apply (le_div_iff₀ (show 0 < 2 * Real.sqrt s by positivity)).mpr
  rw [mul_comm]
  exact hsqrt

/-- The squared-energy difference of two fields is controlled by the
energy norm of their difference times the sum of the two norms. -/
public theorem cubic_energy_sq_difference {X Y : Type} [Fintype Y]
    {μ : Measure (X → ℝ)} {v w : (X → ℝ) → Y → ℂ}
    (hv : ∀ i, MemLp (fun φ => v φ i) 2 μ) (hw : ∀ i, MemLp (fun φ => w φ i) 2 μ) :
    |(sqNormField μ v).toReal - (sqNormField μ w).toReal| ≤
      Real.sqrt (sqNormField μ (fun φ i => v φ i - w φ i)).toReal *
        (Real.sqrt (sqNormField μ v).toReal + Real.sqrt (sqNormField μ w).toReal) := by
  let v₂ := (cubic_vector_memLp hv).toLp (fun φ => WithLp.toLp 2 (v φ))
  let w₂ := (cubic_vector_memLp hw).toLp (fun φ => WithLp.toLp 2 (w φ))
  have hs (i : Y) : MemLp (fun φ => v φ i - w φ i) 2 μ := (hv i).sub (hw i)
  have he : (cubic_vector_memLp hs).toLp (fun φ => WithLp.toLp 2 (fun i => v φ i - w φ i)) =
      v₂ - w₂ := by
    symm
    exact MemLp.toLp_sub (cubic_vector_memLp hv) (cubic_vector_memLp hw)
  rw [← cubic_vector_norm_sq hv, ← cubic_vector_norm_sq hw, ← cubic_vector_norm_sq hs, he,
    Real.sqrt_sq (norm_nonneg v₂), Real.sqrt_sq (norm_nonneg w₂), Real.sqrt_sq (norm_nonneg (v₂ - w₂))]
  change |‖v₂‖ ^ 2 - ‖w₂‖ ^ 2| ≤ _
  rw [show ‖v₂‖ ^ 2 - ‖w₂‖ ^ 2 = (‖v₂‖ - ‖w₂‖) * (‖v₂‖ + ‖w₂‖) by ring,
    abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le _ _) (by positivity)

end Phi44.Proofs
