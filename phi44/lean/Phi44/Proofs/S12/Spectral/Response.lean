module

public import Phi44.Statements.S12.ResponseIdentities
public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.Foundations.S12.Existence
public import Phi44.Proofs.S12.Exist.Sobolev
import Phi44.Proofs.S12.Spectral.Symmetry
import Phi44.Proofs.S12.Spectral.Estimates
import Phi44.Proofs.S12.Exist.Symmetry
import Phi44.Proofs.S12.Exist.GibbsData
import Phi44.Proofs.S8b.Exports.ProjectionBounds

/-! Wave testing and the normalized centered response equations, paper lines 4103–4118. -/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace Phi44.Proofs.S12Spectral

open S12Exist

variable {L : ℕ}

/-- The (L^2) realization, used on positive lengths of the response family. -/
noncomputable def scalar (μ : Measure (TorusField L)) (f : TorusField L → ℂ) : ScalarL2 μ := by
  classical
  exact if h : MemLp f 2 μ then h.toLp f else 0

theorem scalar_eq {μ : Measure (TorusField L)} {f : TorusField L → ℂ} (h : MemLp f 2 μ) :
    scalar μ f = h.toLp f := by
  unfold scalar
  exact dite_eq_left h

abbrev GradientL2 (μ : Measure (TorusField L)) := PiLp 2 (fun _ : TorusSite L => ScalarL2 μ)

/-- A vector field realized componentwise in the Hilbert space. -/
noncomputable def grad (μ : Measure (TorusField L)) (G : TorusField L → TorusSite L → ℂ) :
    GradientL2 μ := WithLp.toLp 2 (fun i => scalar μ fun φ => G φ i)

theorem grad_apply {μ : Measure (TorusField L)} {G : TorusField L → TorusSite L → ℂ}
    (h : ∀ i, MemLp (fun φ => G φ i) 2 μ) (i : TorusSite L) :
    grad μ G i = (h i).toLp _ := scalar_eq (h i)

theorem pairing {μ : Measure (TorusField L)} {f z : TorusField L → ℂ}
    (hf : MemLp f 2 μ) (hz : MemLp z 2 μ) :
    l2Inner μ f z = ⟪scalar μ f, scalar μ z⟫_ℂ := by
  rw [scalar_eq hf, scalar_eq hz, l2Inner_toLp hf hz]

variable [NeZero L]

private theorem gradPair {μ : Measure (TorusField L)} {G K : TorusField L → TorusSite L → ℂ}
    (hG : ∀ i, MemLp (fun φ => G φ i) 2 μ) (hK : ∀ i, MemLp (fun φ => K φ i) 2 μ) :
    l2InnerField μ G K = ⟪grad μ G, grad μ K⟫_ℂ := by
  rw [l2InnerField_toLp hG hK, PiLp.inner_apply]
  simp only [grad_apply hG, grad_apply hK]

omit [NeZero L] in
theorem scalarNorm {μ : Measure (TorusField L)} {f : TorusField L → ℂ}
    (hf : MemLp f 2 μ) : sqNorm μ f = ENNReal.ofReal (‖scalar μ f‖ ^ 2) := by
  rw [scalar_eq hf, exports_sqNorm_eq_lpNorm_sq hf, Lp.norm_toLp, toReal_eLpNorm]

theorem gradNorm {μ : Measure (TorusField L)} {G : TorusField L → TorusSite L → ℂ}
    (h : ∀ i, MemLp (fun φ => G φ i) 2 μ) :
    sqNormField μ G = ENNReal.ofReal (‖grad μ G‖ ^ 2) := by
  rw [sqNormField, lintegral_finsetSum', PiLp.norm_sq_eq_of_L2,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  · exact Finset.sum_congr rfl fun i _ => scalarNorm (h i)
  · exact fun i _ => (h i).aestronglyMeasurable.enorm.pow_const _

omit [NeZero L] in
theorem gradSub {μ : Measure (TorusField L)} {G K : TorusField L → TorusSite L → ℂ}
    (hG : ∀ i, MemLp (fun φ => G φ i) 2 μ) (hK : ∀ i, MemLp (fun φ => K φ i) 2 μ) :
    grad μ (fun φ i => G φ i - K φ i) = grad μ G - grad μ K := by
  ext i : 1
  change grad μ (fun φ i => G φ i - K φ i) i = grad μ G i - grad μ K i
  have hsub (i : TorusSite L) : MemLp (fun φ => G φ i - K φ i) 2 μ := (hG i).sub (hK i)
  rw [grad_apply hsub, grad_apply hG, grad_apply hK]
  exact MemLp.toLp_sub (hG i) (hK i)

omit [NeZero L] in
theorem nonlinearMemLp {μ : Measure (TorusField L)} {X z : TorusField L → ℂ}
    (hX : MemLp X 2 μ) (hz : MemLp z 2 μ) :
    MemLp (nonlinearResponse μ X z) 2 μ := hz.sub (hX.const_mul _)

omit [NeZero L] in
private theorem nonlinearLp {μ : Measure (TorusField L)} {X z : TorusField L → ℂ}
    (hX : MemLp X 2 μ) (hz : MemLp z 2 μ) :
    scalar μ (nonlinearResponse μ X z) = scalar μ z -
      (responseCoeff μ X z : ℂ) • scalar μ X := by
  let c : ℂ := responseCoeff μ X z
  have hc : MemLp (c • X) 2 μ := hX.const_smul c
  rw [scalar_eq (nonlinearMemLp hX hz), scalar_eq hz, scalar_eq hX]
  change (hz.sub hc).toLp (z - c • X) = _
  rw [MemLp.toLp_sub, MemLp.toLp_const_smul]
  exact hc

private theorem waveGradientPair {μ : Measure (TorusField L)} [IsFiniteMeasure μ]
    {j : TorusSite L} {V : TorusField L → TorusSite L → ℂ}
    (hV : ∀ i, MemLp (fun φ => V φ i) 2 μ) {b : ℂ}
    (hb : meanField μ V = fun i => b * waveCoeff j i) :
    l2InnerField μ (fun _ => waveCoeff j) V = b := by
  unfold l2InnerField
  rw [integral_finsetSum]
  · simp only [integral_const_mul]
    change (∑ i, conj (waveCoeff j i) * meanField μ V i) = b
    rw [hb]
    simp_rw [mul_left_comm (conj (waveCoeff j _)) b, ← Finset.mul_sum, waveGrad_sum, mul_one]
  · exact fun i _ => ((hV i).integrable (by norm_num)).const_mul _

section Response

variable {μ : Measure (TorusField L)} [IsProbabilityMeasure μ] {k : TorusSite L}
variable {A : ℝ → ℝ} {Z : ℝ → TorusField L → ℂ} {G : ℝ → TorusField L → TorusSite L → ℂ}

local notation "X" => wave k
local notation "DX" => (fun _ : TorusField L => waveCoeff k)
local notation "α" => (fun r => responseCoeff μ X (Z r))
local notation "W" => (fun r => nonlinearResponse μ X (Z r))
local notation "s" => (fun r : ℝ => (r ^ 2)⁻¹)

theorem responsePairWave (hX : MemLp X 2 μ) (hpos : 0 < sqNorm μ X)
    (h : IsResponseFamily μ X (waveCoeff k) A Z G) {r : ℝ} (hr : 0 < r) :
    (l2Inner μ X (Z r)).im = 0 ∧
    l2Inner μ X (Z r) = (α r : ℂ) * ((sqNorm μ X).toReal : ℂ) ∧
    A r = (sqNorm μ X).toReal⁻¹ + s r * α r := by
  have hw := (h r hr).2.2.2 X DX (waveWeakGrad hX)
  have he := waveGradientPair (j := k) (b := 1) (h r hr).2.1.2.1
    (by simpa only [one_mul] using (h r hr).2.2.1)
  have hn := scalarNorm hX
  have hto : (sqNorm μ X).toReal = ‖scalar μ X‖ ^ 2 := by
    rw [hn, ENNReal.toReal_ofReal (sq_nonneg _)]
  have hxx : l2Inner μ X X = ((sqNorm μ X).toReal : ℂ) := by
    rw [pairing hX hX, hto, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    rfl
  have hN : 0 < (sqNorm μ X).toReal :=
    ENNReal.toReal_pos hpos.ne' (hn ▸ ENNReal.ofReal_ne_top)
  have hs : 0 < s r := inv_pos.mpr (sq_pos_of_pos hr)
  rw [he, hxx] at hw
  have hi := congrArg Complex.im hw
  have hi' : (l2Inner μ X (Z r)).im = 0 := by
    simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, add_zero, zero_add, zero_mul, mul_zero] at hi
    exact (mul_eq_zero.mp hi).resolve_left hs.ne'
  have hc : (α r : ℂ) * ((sqNorm μ X).toReal : ℂ) = l2Inner μ X (Z r) := by
    unfold responseCoeff
    rw [← Complex.ofReal_mul, div_mul_cancel₀ _ hN.ne']
    exact Complex.ext (Complex.ofReal_re _) ((Complex.ofReal_im _).trans hi'.symm)
  refine ⟨hi', hc.symm, ?_⟩
  rw [← hc, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    ← Complex.ofReal_one, ← Complex.ofReal_add] at hw
  have hh := Complex.ofReal_injective hw
  change _ = _ + s r * α r
  apply (eq_of_sub_eq_zero)
  apply (mul_left_cancel₀ hN.ne')
  rw [mul_zero, mul_sub, mul_add, mul_inv_cancel₀ hN.ne']
  linarith only [hh]

theorem responsePerpWave (hX : MemLp X 2 μ) (hpos : 0 < sqNorm μ X)
    (h : IsResponseFamily μ X (waveCoeff k) A Z G) {r : ℝ} (hr : 0 < r) :
    ⟪scalar μ X, scalar μ (W r)⟫_ℂ = 0 := by
  have hz := (h r hr).2.1.1
  have he := (responsePairWave hX hpos h hr).2.1
  rw [pairing hX hz] at he
  rw [nonlinearLp hX hz, inner_sub_right, inner_smul_right, he, inner_self_eq_norm_sq_to_K,
    scalarNorm hX, ENNReal.toReal_ofReal (sq_nonneg _), Complex.ofReal_pow]
  exact sub_self _

/-- Weak scalar resolvent equations with both arguments taken from the normalized family. -/
theorem responseForm (hX : MemLp X 2 μ) (hpos : 0 < sqNorm μ X)
    (h : IsResponseFamily μ X (waveCoeff k) A Z G) (r : ℝ) (hr : 0 < r)
    (t : ℝ) (ht : 0 < t) :
    (⟪grad μ (G t) - grad μ DX, grad μ (G r) - grad μ DX⟫_ℂ).re +
      s r * (⟪scalar μ (W t), scalar μ (W r)⟫_ℂ).re = α t - 1 := by
  have hGr := (h r hr).2.1.2.1
  have hGt := (h t ht).2.1.2.1
  have hD (i : TorusSite L) : MemLp (fun _ : TorusField L => waveCoeff k i) 2 μ := memLp_const _
  have hmean (u : ℝ) (hu : 0 < u) : ⟪grad μ DX, grad μ (G u)⟫_ℂ = 1 := by
    rw [← gradPair hD (h u hu).2.1.2.1]
    exact waveGradientPair (b := 1) (h u hu).2.1.2.1
      (by simpa only [one_mul] using (h u hu).2.2.1)
  have hc : ⟪grad μ DX, grad μ DX⟫_ℂ = 1 := by
    rw [← gradPair hD hD]
    exact waveGradientPair (b := 1) hD (by
      funext i
      simp only [meanField, integral_const, probReal_univ, one_smul, one_mul])
  have hform := (h r hr).2.2.2 (Z t) (G t) (h t ht).2.1
  rw [gradPair hGt hGr, pairing (h t ht).2.1.1 (h r hr).2.1.1,
      pairing (h t ht).2.1.1 hX] at hform
  let x := scalar μ X
  let z (u : ℝ) := scalar μ (Z u)
  let w (u : ℝ) := scalar μ (W u)
  have hw (u : ℝ) (hu : 0 < u) : z u = w u + (α u : ℂ) • x := by
    rw [show w u = _ from nonlinearLp hX (h u hu).2.1.1, sub_add_cancel]
  have hp (u : ℝ) (hu : 0 < u) : ⟪x, w u⟫_ℂ = 0 := responsePerpWave hX hpos h hu
  have hp' (u : ℝ) (hu : 0 < u) : ⟪w u, x⟫_ℂ = 0 := inner_eq_zero_symm.mp (hp u hu)
  have hsum : ⟪grad μ (G t) - grad μ DX, grad μ (G r) - grad μ DX⟫_ℂ =
      ⟪grad μ (G t), grad μ (G r)⟫_ℂ - 1 := by
    have hg : ⟪grad μ (G t), grad μ DX⟫_ℂ = 1 := by
      rw [← inner_conj_symm, hmean t ht, map_one]
    rw [inner_sub_left, inner_sub_right, inner_sub_right, hg, hc, hmean r hr, sub_self, sub_zero]
  let n := (sqNorm μ X).toReal
  have hxx : ⟪x, x⟫_ℂ = (n : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    dsimp only [n]
    rw [scalarNorm hX, ENNReal.toReal_ofReal (sq_nonneg _), Complex.ofReal_pow]
    rfl
  have hn : n ≠ 0 := (ENNReal.toReal_pos hpos.ne' (scalarNorm hX ▸ ENNReal.ofReal_ne_top)).ne'
  change _ + (s r : ℂ) * ⟪z t, z r⟫_ℂ = (A r : ℂ) * ⟪z t, x⟫_ℂ at hform
  rw [hw t ht, hw r hr] at hform
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    hp r hr, hp' t ht, Complex.conj_ofReal, hxx, mul_zero, zero_add, add_zero] at hform
  rw [(responsePairWave hX hpos h hr).2.2, Complex.ofReal_add, Complex.ofReal_inv,
    Complex.ofReal_mul] at hform
  have hcancel : (n : ℂ)⁻¹ * (n : ℂ) = 1 :=
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hn)
  have hform' : ⟪grad μ (G t), grad μ (G r)⟫_ℂ +
      (s r : ℂ) * ⟪w t, w r⟫_ℂ = (α t : ℂ) := by
    rw [Complex.ofReal_inv] at hform
    change _ = ((n : ℂ)⁻¹ + (s r : ℂ) * (α r : ℂ)) * ((α t : ℂ) * (n : ℂ)) at hform
    have ha : (n : ℂ)⁻¹ * ((α t : ℂ) * (n : ℂ)) = (α t : ℂ) := by
      calc
        _ = (α t : ℂ) * ((n : ℂ)⁻¹ * (n : ℂ)) := by ring
        _ = _ := by rw [hcancel, mul_one]
    rw [add_mul, ha] at hform
    simp only [Complex.ofReal_inv, Complex.ofReal_pow] at hform ⊢
    linear_combination hform
  rw [hsum]
  simpa only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero,
    Complex.ofReal_re, sub_add_eq_add_sub] using congrArg Complex.re
      (congrArg (fun c : ℂ => c - 1) hform')

theorem responseGenerator (hX : MemLp X 2 μ) (hpos : 0 < sqNorm μ X)
    (h : IsResponseFamily μ X (waveCoeff k) A Z G) {r : ℝ} (hr : 0 < r) :
    let n := (sqNorm μ X).toReal
    IsWeakGenerator μ (Z r) (G r) (fun φ => -((n⁻¹ : ℂ) * X φ - (s r : ℂ) * W r φ)) := by
  let n := (sqNorm μ X).toReal
  let F (φ : TorusField L) := -((n⁻¹ : ℂ) * X φ - (s r : ℂ) * W r φ)
  have hz := (h r hr).2.1
  have hw := nonlinearMemLp hX hz.1
  have hf : MemLp F 2 μ := ((hX.const_mul _).sub (hw.const_mul _)).neg
  refine ⟨hz, hf, fun ψ K hψ => ?_⟩
  have he := (h r hr).2.2.2 ψ K hψ
  rw [pairing hψ.1 hz.1, pairing hψ.1 hX, (responsePairWave hX hpos h hr).2.2,
    Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_inv] at he
  rw [pairing hψ.1 hf]
  have hF : scalar μ F = -((n⁻¹ : ℂ) • scalar μ X - (s r : ℂ) • scalar μ (W r)) := by
    rw [scalar_eq hf, scalar_eq hX, scalar_eq hw]
    change (((hX.const_smul (n⁻¹ : ℂ)).sub (hw.const_smul (s r : ℂ))).neg).toLp
      (-( (n⁻¹ : ℂ) • X - (s r : ℂ) • W r)) = _
    rw [MemLp.toLp_neg, MemLp.toLp_sub, MemLp.toLp_const_smul, MemLp.toLp_const_smul]
    all_goals first | exact hX.const_smul _ | exact hw.const_smul _ | exact (hX.const_smul _).sub (hw.const_smul _)
  rw [hF, inner_neg_right, neg_neg, inner_sub_right, inner_smul_right, inner_smul_right,
    nonlinearLp hX hz.1, inner_sub_right, inner_smul_right]
  simp only [n, Complex.ofReal_inv, Complex.ofReal_pow] at he ⊢
  linear_combination he

end Response

theorem nonlinearSector (h1 : ResponseFamily.ExistsUnique.Stmt)
    {L : ℕ} [NeZero L] (mass g : ℝ) (hg : 0 < g) (k : TorusSite L)
    {A Z G} (h : IsResponseFamily (torusGibbs L mass g) (wave k) (waveCoeff k) A Z G)
    {r : ℝ} (hr : 0 < r) :
    InSector (torusGibbs L mass g) k (nonlinearResponse (torusGibbs L mass g) (wave k) (Z r)) := by
  let μ := torusGibbs L mass g
  let W := fun r => nonlinearResponse μ (wave k) (Z r)
  intro a
  filter_upwards [responseSector h1 mass g hg k h hr a] with φ hφ
  have he : wave k (torusShiftField a φ) = Complex.exp (wavePhase k a * Complex.I) * wave k φ := by
    have ht := wave_translate k a (torusShiftField a φ)
    have hshift : (fun x => torusShiftField a φ (x + a)) = φ := by
      funext x
      rw [torusShiftField, add_sub_cancel_right]
    rw [hshift, Complex.exp_neg] at ht
    exact ((eq_inv_mul_iff_mul_eq₀ (Complex.exp_ne_zero _)).mp ht).symm
  dsimp only [W, nonlinearResponse]
  rw [hφ, he]
  ring

theorem _root_.Phi44.Proofs.responseIdentities_of (h1 : ResponseFamily.ExistsUnique.Stmt)
    (h2 : FlowDomain.Stmt) : ResponseIdentities.Stmt := by
  intro L _ mass g hg k A Z G h r hr
  let μ := torusGibbs L mass g
  have hd := torusDensity h2 mass g hg (L := L)
  let : IsProbabilityMeasure μ := hd.isProbabilityMeasure
  obtain ⟨hX, hpos, _, _⟩ := h1 L mass g hg k
  have hz := (h r hr).2.1.1
  have hw := nonlinearMemLp hX hz
  let W := fun r => nonlinearResponse μ (wave k) (Z r)
  have hsector := nonlinearSector h1 mass g hg k h hr
  have hperp : l2Inner μ (wave k) (W r) = 0 := by
    rw [pairing hX hw, responsePerpWave hX hpos h hr]
  have hspin (i : TorusSite L) : MemLp (fun φ : TorusField L => (φ i : ℂ)) 2 μ :=
    Complex.ofRealCLM.comp_memLp' (by simpa only [pow_one] using torusPower_memLp mass g hg hd i 1)
  have hid := responsePairWave hX hpos h hr
  refine ⟨hid.1, sectorOrthogonalSpins mass g k hw hspin hsector hperp,
    scalarNorm hw ▸ ENNReal.ofReal_lt_top, hid.2.2, ?_, ?_⟩
  · rw [scalarNorm hw, ENNReal.toReal_ofReal (sq_nonneg _)]
    have he := coefficientDerivative (responseForm hX hpos h) hr
    simpa only [sub_add_cancel] using he.add_const 1
  · simpa only [Complex.ofReal_inv, Complex.ofReal_pow] using responseGenerator hX hpos h hr

end Phi44.Proofs.S12Spectral
