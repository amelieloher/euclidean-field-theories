module

public import YMFlow.M456.Proofs.TheoremE.Plaq
public import YMFlow.Paper.Defs.S13Cube
public import YMFlow.Paper.Defs.Coupling
public import YMFlow.M456.Statements.Common

/-!
# Theorem E: bounds of the residual of (e.projection) (13:439-446, 13:453-458)

Above by the gradient of a smooth function `Φ` of the links of the cube, whose exterior derivative vanishes;
below by a test function `F̃` of links outside the cube: `E[F̃ ∂*𝖷] = E⟨∂F̃, 𝖷⟩ = 0` for `𝖷 ∈ 𝔡_S`.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal ContDiff

namespace YMFlow.M456.Proofs.TheoremE

open YMFlow YMFlow.Lib.Haar

variable {N : ℕ} {L : ℕ+}

/-- A function of the links of `S` which is smooth in them is smooth. -/
theorem smooth_of_dep {S : Set (Link (Torus L))} {Φ : Field (Torus L) (SU N) → ℝ} (hk : IsCk ∞ Φ (finLinks S))
    (hd : DependsOn Φ S) : HS.IsSmooth Φ := by
  classical
  intro U
  let r : (Link (Torus L) → Lie N) →L[ℝ] (finLinks S → Lie N) :=
    ContinuousLinearMap.pi fun e => ContinuousLinearMap.proj e.1
  have h := hk U
  rw [← map_zero r] at h
  have e : (fun a : Link (Torus L) → Lie N => Φ (HS.expMul a U)) = chart Φ (finLinks S) U ∘ r := by
    funext a
    refine hd _ _ fun e he => ?_
    have he' : e ∈ finLinks S := Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩
    simp [HS.expMul, expMul, extendZero, he', r]
  rw [e]
  exact h.comp (0 : Link (Torus L) → Lie N) r.contDiff.contDiffAt

/-- The gradient of a function of the links of `S` vanishes outside `S`. -/
theorem grad_eq_zero_of_dep {S : Set (Link (Torus L))} {Φ : Field (Torus L) (SU N) → ℝ} (hd : DependsOn Φ S)
    (U : Field (Torus L) (SU N)) {e : Link (Torus L)} (he : e ∉ S) : HS.grad Φ U e = 0 := by
  have h : (fun X : Lie N => Φ (HS.expMul (Pi.single e X) U)) = fun _ => Φ U := funext fun X =>
    hd _ _ fun f hf => by
      have hne : f ≠ e := fun h => he (h ▸ hf)
      simp [HS.expMul, Pi.single_eq_of_ne hne, YMFlow.Lib.SUChart.expSU_zero']
  rw [HS.grad, h, fderiv_const_apply, map_zero]

/-- The gradient of a function of the links of `S` is a function of the links of `S`. -/
theorem grad_dep {S : Set (Link (Torus L))} {Φ : Field (Torus L) (SU N) → ℝ} (hd : DependsOn Φ S) :
    DependsOn (HS.grad Φ) S := fun U U' h => funext fun e => by
  have : (fun X : Lie N => Φ (HS.expMul (Pi.single e X) U)) = fun X => Φ (HS.expMul (Pi.single e X) U') :=
    funext fun X => hd _ _ fun f hf => by simp [HS.expMul, h f hf]
  rw [HS.grad, HS.grad, this]

/-- **The upper bound of the residual** (13:439-446). -/
theorem resid_le {μ : Measure (Field (Torus L) (SU N))} (hB : _root_.YMFlow.M2.HSForm.Bochner N)
    {H : Field (Torus L) (SU N) → ℝ} (hH : HS.IsSmooth H) [IsProbabilityMeasure μ]
    (hμ : μ = (HS.haar (Link (Torus L)) N).withDensity (fun U => ENNReal.ofReal (Real.exp (-H U))))
    {S : Set (Link (Torus L))} {Φ : Field (Torus L) (SU N) → ℝ} (hk : IsCk ∞ Φ (finLinks S)) (hd : DependsOn Φ S)
    {g f : Field (Torus L) (SU N) → ℝ} (hg : IsDivergence μ (gradField Φ) g) (hf : MemLp f 2 μ) :
    cubeResidual μ S f ≤ ENNReal.ofReal (∫ U, (g U - f U) ^ 2 ∂μ) := by
  have hs : HS.IsSmooth Φ := smooth_of_dep hk hd
  have hcmp : ∀ a, xc (HS.grad Φ) a = vD Φ a := fun a => funext fun U => cmp_grad hs U a
  have hcs : ∀ a, HS.IsSmooth (xc (HS.grad Φ) a) := fun a => by rw [hcmp]; exact isSmooth_vD hs a
  have hIn : HS.InFd μ (HS.grad Φ) := (hB (Link (Torus L)) μ H hH inferInstance hμ (HS.grad Φ) hcs).1
  have hext : HS.IsExtDeriv (HS.grad Φ) (0 : Field (Torus L) (SU N) → HS.TwoForm (Link (Torus L)) N) := by
    have h := isExtDeriv_dX hcs
    rwa [show dX (HS.grad Φ) = 0 from funext fun U => funext fun a => funext fun b => dX_grad hs U a b] at h
  have hOn : InFdOn μ S (HS.grad Φ) := ⟨hIn, fun U e he => grad_eq_zero_of_dep hd U he, grad_dep hd⟩
  have hle : cubeResidual μ S f ≤ ∫⁻ U, ENNReal.ofReal ((g U - f U) ^ 2 +
      twoNormSq ((0 : Field (Torus L) (SU N) → TwoForm L N) U)) ∂μ := by
    unfold cubeResidual
    exact iInf_le_of_le (HS.grad Φ) (iInf_le_of_le g (iInf_le_of_le 0 (iInf_le _
      ⟨hOn, hg, hext, MemLp.zero⟩)))
  refine hle.trans ?_
  have hgf : MemLp (fun U => g U - f U) 2 μ := hg.2.1.sub hf
  rw [ofReal_integral_eq_lintegral_ofReal hgf.integrable_sq
    (Filter.Eventually.of_forall fun U => sq_nonneg _)]
  refine lintegral_mono fun U => ENNReal.ofReal_le_ofReal ?_
  simp [twoNormSq, HS.twoNormSq]

/-- Cauchy-Schwarz: `k ≤ E[fw]` and `E w² ≤ C` give `k²/C ≤ E f²`. -/
theorem sq_div_le_of_pairing {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {f w : Ω → ℝ} (hf : MemLp f 2 μ)
    (hw : MemLp w 2 μ) {k C : ℝ} (hk0 : 0 ≤ k) (hC : 0 < C) (hvar : ∫ x, w x ^ 2 ∂μ ≤ C)
    (hk : k ≤ ∫ x, f x * w x ∂μ) : k ^ 2 / C ≤ ∫ x, f x ^ 2 ∂μ := by
  have hfw : Integrable (fun x => f x * w x) μ := hf.integrable_mul hw
  have h6 : 0 ≤ ∫ x, (f x - k / C * w x) ^ 2 ∂μ := integral_nonneg fun U => sq_nonneg _
  have e : ∀ x, (f x - k / C * w x) ^ 2 =
      ((k / C) ^ 2 * w x ^ 2 + -(2 * (k / C)) * (f x * w x)) + f x ^ 2 := fun U => by ring
  simp only [e] at h6
  have hi : Integrable (fun x => (k / C) ^ 2 * w x ^ 2 + -(2 * (k / C)) * (f x * w x)) μ :=
    (hw.integrable_sq.const_mul _).add (hfw.const_mul _)
  rw [integral_add hi hf.integrable_sq, integral_lin hw.integrable_sq hfw] at h6
  have h7 := mul_le_mul_of_nonneg_left hvar (sq_nonneg (k / C))
  have h8 := mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ 2 * (k / C))
  have e1 : 2 * (k / C) * k = 2 * (k ^ 2 / C) := by ring
  have e2 : (k / C) ^ 2 * C = k ^ 2 / C := by field_simp
  rw [e1] at h8
  rw [e2] at h7
  linarith

/-- **The lower bound of the residual** (13:453-458): a test function `F̃` of links outside `S` with variance at
most `C` and covariance at least `k ≥ 0` with `φ` bounds the residual of `φ - Eφ` below by `k²/C`. -/
theorem le_resid {μ : Measure (Field (Torus L) (SU N))} [IsProbabilityMeasure μ]
    {S S' : Set (Link (Torus L))} (hSS : ∀ e ∈ S', e ∉ S) {Ft : Field (Torus L) (SU N) → ℝ}
    (hk : IsCk ∞ Ft (finLinks S')) (hd : DependsOn Ft S') {φ : Field (Torus L) (SU N) → ℝ} (hφ : MemLp φ 2 μ)
    {k C : ℝ} (hk0 : 0 ≤ k) (hC : 0 < C) (hvar : ∫ U, (Ft U - ∫ V, Ft V ∂μ) ^ 2 ∂μ ≤ C)
    (hcov : k ≤ ∫ U, (φ U - ∫ V, φ V ∂μ) * (Ft U - ∫ V, Ft V ∂μ) ∂μ) :
    ENNReal.ofReal (k ^ 2 / C) ≤ cubeResidual μ S (fun U => φ U - ∫ V, φ V ∂μ) := by
  have hs : HS.IsSmooth Ft := smooth_of_dep hk hd
  refine le_iInf fun X => le_iInf fun g => le_iInf fun G => le_iInf fun h => ?_
  obtain ⟨⟨hX, hX0, -⟩, hg, -, hG2⟩ := h
  set f := fun U => φ U - ∫ V, φ V ∂μ with hf
  set w := fun U => Ft U - ∫ V, Ft V ∂μ with hw
  have hf2 : MemLp f 2 μ := hφ.sub (memLp_const _)
  have hF2 : MemLp Ft 2 μ := memLp_of_continuous (IsSmooth.continuous hs) μ 2
  have hw2 : MemLp w 2 μ := hF2.sub (memLp_const _)
  have h1 : ∫ U, Ft U * g U ∂μ = 0 := by
    rw [← hg.2.2 Ft hs]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun U => Finset.sum_eq_zero fun e _ => ?_)
    by_cases he : e ∈ S'
    · rw [hX0 U e (hSS e he), inner_zero_right]
    · rw [grad_eq_zero_of_dep hd U he, inner_zero_left]
  have h2 : ∫ U, g U ∂μ = 0 := by
    have h := hg.2.2 (fun _ => (1 : ℝ)) (isSmooth_const 1)
    simp only [one_mul] at h
    rw [← h]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun U => Finset.sum_eq_zero fun e _ => ?_)
    rw [grad_eq_zero_of_dep (S := (∅ : Set (Link (Torus L)))) (fun _ _ _ => rfl) U (Set.notMem_empty e),
      inner_zero_left]
  have hgi : Integrable g μ := hg.2.1.integrable (by norm_num)
  have hFg : Integrable (fun U => Ft U * g U) μ := hF2.integrable_mul hg.2.1
  have h3 : ∫ U, w U * g U ∂μ = 0 := by
    have e : ∀ U, w U * g U = Ft U * g U - (∫ V, Ft V ∂μ) * g U := fun U => sub_mul _ _ _
    simp only [e]
    rw [integral_sub hFg (hgi.const_mul _), h1, integral_const_mul, h2, mul_zero, sub_zero]
  have hgf : MemLp (fun U => f U - g U) 2 μ := hf2.sub hg.2.1
  have hfw : Integrable (fun U => f U * w U) μ := hf2.integrable_mul hw2
  have hwg : Integrable (fun U => w U * g U) μ := hw2.integrable_mul hg.2.1
  have h4 : k ≤ ∫ U, (f U - g U) * w U ∂μ := by
    have e : ∀ U, (f U - g U) * w U = f U * w U - w U * g U := fun U => by ring
    simp only [e]
    rw [integral_sub hfw hwg, h3, sub_zero]
    exact hcov
  have h9 := sq_div_le_of_pairing hgf hw2 hk0 hC hvar h4
  refine (ENNReal.ofReal_le_ofReal h9).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal hgf.integrable_sq
    (Filter.Eventually.of_forall fun U => sq_nonneg _)]
  refine lintegral_mono fun U => ENNReal.ofReal_le_ofReal ?_
  have h10 : 0 ≤ twoNormSq (G U) := YMFlow.Lib.Misc.twoNormSq_nonneg _
  have h11 : (f U - g U) ^ 2 = (g U - f U) ^ 2 := by ring
  linarith

end YMFlow.M456.Proofs.TheoremE
