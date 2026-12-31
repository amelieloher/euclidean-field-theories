module

public import YMFlow.M2.Statements.Linear
public import YMFlow.M2.Proofs.HSSquare.Space
import YMFlow.Lib.Haar.Haar02
import YMFlow.Lib.Haar.Haar05

/-!
# x.hssquare (02:143-151, the proof of Lemma l.hs): the square completion of the HS energy

* The first conjunct: Lax–Milgram on the pairs `(v, ∂v)` of mean zero (`Space.lean`, coercive by the
  Poincaré inequality for weak gradients, `WPoinc.lean`) gives `u` with weak gradient `𝖷_f` and
  `E⟨𝖷_f, ∂v⟩ = E[(f - E f) v]` for every `v ∈ H¹`. Testing with smooth `v` (part (g) of x.hsform) gives
  `∂*𝖷_f = f - E f`; `d𝖷_f = 0` because `𝖷_f` is a weak gradient (`Ext.lean`).
* The second conjunct: `E[∂*𝖷] = 0` (test with `F = 1`) and the algebra of the square.

The helper files `Chart`, `Calc`, `Haar`, `Frame`, `Fields`, `Bochner`, `BochnerInt`, `Law`, `Conv`, `Poly`,
`PartF`, `Connect`, `Lap`, `Poinc` are copies of the helpers of the proof of x.hsform (namespace renamed).
-/

public section

noncomputable section

open scoped Matrix.Norms.Frobenius Topology ENNReal RealInnerProductSpace
open Filter MeasureTheory

namespace YMFlow.M2.Proofs.HSSquare

open YMFlow

variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ## The square completion -/

private theorem gradPair_one (U : ι → SU N) (x : ι → Lie N) :
    HS.gradPair (fun _ => (1 : ℝ)) U x = 0 := by
  rw [Lib.Haar.gradPair_eq (Lib.Haar.isSmooth_const 1)]
  simp only [Lib.Haar.vDeriv_const, zero_mul, Finset.sum_const_zero]

/-- The second conjunct: `E[∂*𝖷] = 0` and the completion of the square. -/
private theorem square {μ : Measure (ι → SU N)} [IsProbabilityMeasure μ]
    {f g : (ι → SU N) → ℝ} {X : (ι → SU N) → (ι → Lie N)} {G : (ι → SU N) → HS.TwoForm ι N}
    (hf : MemLp f 2 μ) (hd : HS.IsDivergence μ X g) (hG : MemLp G 2 μ) :
    ∫ U, g U ∂μ = 0 ∧
      (∫ U, (f U - ∫ U', f U' ∂μ) ^ 2 ∂μ) - 2 * ∫ U, f U * g U ∂μ +
          ∫ U, (g U ^ 2 + HS.twoNormSq (G U)) ∂μ =
        ∫ U, (g U - f U + ∫ U', f U' ∂μ) ^ 2 ∂μ + ∫ U, HS.twoNormSq (G U) ∂μ := by
  have hg := hd.2.1
  have h0 : ∫ U, g U ∂μ = 0 := by
    have := hd.2.2 (fun _ => 1) (Lib.Haar.isSmooth_const 1)
    simp only [gradPair_one, integral_zero, one_mul] at this
    exact this.symm
  refine ⟨h0, ?_⟩
  set m := ∫ U', f U' ∂μ
  have If2 : Integrable (fun U => (f U - m) ^ 2) μ :=
    (memLp_two_iff_integrable_sq (hf.sub (memLp_const m)).1).1 (hf.sub (memLp_const m))
  have Ig2 : Integrable (fun U => g U ^ 2) μ := (memLp_two_iff_integrable_sq hg.1).1 hg
  have Ifg : Integrable (fun U => f U * g U) μ := Lib.Haar.integrable_mul_L2 hf hg
  have Ig : Integrable g μ := hg.integrable one_le_two
  have IG := Lib.Haar.integrable_twoNormSq hG
  have e : ∀ U, (g U - f U + m) ^ 2 =
      ((f U - m) ^ 2 - 2 * (f U * g U)) + (g U ^ 2 + 2 * m * g U) := fun U => by ring
  have I1 : Integrable (fun U => (f U - m) ^ 2 - 2 * (f U * g U)) μ := If2.sub (Ifg.const_mul 2)
  have I2 : Integrable (fun U => g U ^ 2 + 2 * m * g U) μ := Ig2.add (Ig.const_mul _)
  simp_rw [e]
  rw [integral_add I1 I2, integral_sub If2 (Ifg.const_mul 2), integral_add Ig2 (Ig.const_mul _),
    integral_const_mul, integral_const_mul, h0, integral_add Ig2 IG]
  ring

/-! ## The existence of `u` and `𝖷_f` -/

private theorem weakGrad_sub_const {v : (ι → SU N) → ℝ} {Y : (ι → SU N) → (ι → Lie N)}
    (hv : MemLp v 2 (HS.haar ι N)) (hw : HS.IsWeakGrad v Y) (c : ℝ) :
    HS.IsWeakGrad (fun U => v U - c) Y := by
  refine ⟨hw.1.sub (integrable_const c), hw.2.1, fun φ hφ a => ?_⟩
  rw [hw.2.2 φ hφ a]
  congr 1
  have hc := Lib.Haar.IsSmooth.continuous_vDeriv hφ (HS.basisAt a)
  have I1 : Integrable (fun U => v U * HS.vDeriv φ U (HS.basisAt a)) (HS.haar ι N) :=
    Lib.Haar.integrable_mul_L2 hv (Lib.Haar.memLp_of_continuous hc _ 2)
  have I2 : Integrable (fun U => c * HS.vDeriv φ U (HS.basisAt a)) (HS.haar ι N) :=
    (Lib.Haar.ic hc).const_mul c
  simp_rw [sub_mul]
  rw [integral_sub I1 I2, integral_const_mul, Lib.Haar.integral_vDeriv_eq_zero hφ, mul_zero, sub_zero]

/-- The variational equation for `x ∈ T` given by Lax–Milgram, for every `v ∈ H¹(μ)`. -/
private theorem variational {μ : Measure (ι → SU N)} [IsProbabilityMeasure μ] (d : Lib.Haar.LawData μ)
    {f' : (ι → SU N) → ℝ} (hf' : MemLp f' 2 μ) (hm : ∫ U, f' U ∂μ = 0)
    {x : Lp (Pv ι N) 2 μ} (hx : ∀ y ∈ T d, Bfull μ x y = ∫ U, f' U * y U none ∂μ)
    {v : (ι → SU N) → ℝ} {Yv : (ι → SU N) → (ι → Lie N)} (hv : MemLp v 2 μ)
    (hw : HS.IsWeakGrad v Yv) (hY : MemLp Yv 2 μ) :
    ∫ U, ∑ e, inner ℝ (rY (x : (ι → SU N) → Pv ι N) U e) (Yv U e) ∂μ = ∫ U, f' U * v U ∂μ := by
  set cv := ∫ U, v U ∂μ
  have hvc : MemLp (fun U => v U - cv) 2 μ := hv.sub (memLp_const cv)
  have hm0 : ∫ U, (v U - cv) ∂μ = 0 := by
    rw [integral_sub (hv.integrable one_le_two) (integrable_const cv)]
    simp [cv]
  have hT := mem_T d hvc hY (weakGrad_sub_const (d.memLp_haar hv) hw cv) hm0
  have h := hx _ hT
  have hae := (memLp_pemb hvc hY).coeFn_toLp
  rw [Bfull_apply] at h
  have e1 : ∫ U, ∑ e, inner ℝ (rY (x : (ι → SU N) → Pv ι N) U e) (Yv U e) ∂μ =
      ∫ U, ∑ c, (x : (ι → SU N) → Pv ι N) U (some c) *
        ((memLp_pemb hvc hY).toLp (pemb (fun U => v U - cv) Yv) : (ι → SU N) → Pv ι N) U (some c)
          ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with U hU
    rw [hU, Lib.Haar.inner_recon]
    exact Finset.sum_congr rfl fun a _ => by rw [pemb_some, ← xc_rY]; rfl
  have e2 : ∫ U, f' U * ((memLp_pemb hvc hY).toLp (pemb (fun U => v U - cv) Yv) :
      (ι → SU N) → Pv ι N) U none ∂μ = ∫ U, f' U * (v U - cv) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with U hU
    rw [hU, pemb_none]
  have I1 : Integrable (fun U => f' U * v U) μ := Lib.Haar.integrable_mul_L2 hf' hv
  have I2 : Integrable (fun U => f' U * cv) μ := (hf'.integrable one_le_two).mul_const cv
  rw [e1, h, e2]
  simp_rw [mul_sub]
  rw [integral_sub I1 I2, integral_mul_const, hm, zero_mul, sub_zero]

/-- The first conjunct. -/
private theorem exists_part (hSm : _root_.YMFlow.M2.HSForm.Smooth N) {μ : Measure (ι → SU N)}
    (hμ : HS.IsLaw μ) [IsProbabilityMeasure μ] (d : Lib.Haar.LawData μ) {f : (ι → SU N) → ℝ}
    (hf : MemLp f 2 μ) :
    ∃ (u : (ι → SU N) → ℝ) (Xf : (ι → SU N) → (ι → Lie N)),
      MemLp u 2 μ ∧ HS.IsWeakGrad u Xf ∧ MemLp Xf 2 μ ∧
      (∀ (v : (ι → SU N) → ℝ) (Yv : (ι → SU N) → (ι → Lie N)),
        MemLp v 2 μ → HS.IsWeakGrad v Yv → MemLp Yv 2 μ →
          ∫ U, ∑ e, inner ℝ (Xf U e) (Yv U e) ∂μ = ∫ U, (f U - ∫ U', f U' ∂μ) * v U ∂μ) ∧
      HS.InFd μ Xf ∧ HS.IsDivergence μ Xf (fun U => f U - ∫ U', f U' ∂μ) ∧ HS.IsExtDeriv Xf 0 := by
  set m := ∫ U', f U' ∂μ
  have hf' : MemLp (fun U => f U - m) 2 μ := hf.sub (memLp_const m)
  have hm : ∫ U, (f U - m) ∂μ = 0 := by
    rw [integral_sub (hf.integrable one_le_two) (integrable_const m)]
    simp [m]
  obtain ⟨x, hxT, hx⟩ := exists_sol d hf'
  have hu : MemLp (rv (x : (ι → SU N) → Pv ι N)) 2 μ := memLp_rv (Lp.memLp x)
  have hX : MemLp (rY (x : (ι → SU N) → Pv ι N)) 2 μ := memLp_rY (Lp.memLp x)
  have hwg := (of_mem_T d hxT).1
  have hvar := fun (v : (ι → SU N) → ℝ) (Yv : (ι → SU N) → (ι → Lie N)) hv hw hY =>
    variational d hf' hm hx (v := v) (Yv := Yv) hv hw hY
  have hdiv : HS.IsDivergence μ (rY (x : (ι → SU N) → Pv ι N)) (fun U => f U - m) := by
    refine ⟨hX, hf', fun F hF => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hSm ι μ hμ F hF
    have h4 := hvar F (HS.grad F) h1 h3 h2
    calc ∫ U, HS.gradPair F U (rY (x : (ι → SU N) → Pv ι N) U) ∂μ
        = ∫ U, ∑ e, inner ℝ (rY (x : (ι → SU N) → Pv ι N) U e) (HS.grad F U e) ∂μ :=
          integral_congr_ae (Eventually.of_forall fun U =>
            Finset.sum_congr rfl fun e _ => real_inner_comm _ _)
      _ = ∫ U, (f U - m) * F U ∂μ := h4
      _ = ∫ U, F U * (f U - m) ∂μ :=
          integral_congr_ae (Eventually.of_forall fun U => mul_comm _ _)
  have hext := isExt_of_weakGrad (d.memLp_haar hu) (d.memLp_haar hX) hwg
  refine ⟨rv (x : (ι → SU N) → Pv ι N), rY (x : (ι → SU N) → Pv ι N), hu, hwg, hX, hvar,
    ⟨measurable_rY x, hX, ⟨_, hdiv⟩, ⟨0, hext, MemLp.zero⟩⟩, hdiv, hext⟩

/-- **x.hssquare**. -/
theorem proof : ∀ (N : ℕ), (_root_.YMFlow.M2.HSForm.Stmt N) → _root_.YMFlow.M2.HSSquare.Stmt N := by
  intro N hS ι _ _ μ hμ f hf
  haveI := hμ.1
  obtain ⟨d⟩ := Lib.Haar.IsLaw.data hμ
  exact ⟨exists_part hS.2.2.2.2.2.2 hμ d hf, fun X g G _ hd _ hG => square hf hd hG⟩

end YMFlow.M2.Proofs.HSSquare
