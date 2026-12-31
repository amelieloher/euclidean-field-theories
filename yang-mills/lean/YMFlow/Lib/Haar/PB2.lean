module

public import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Data.Set.Finite.List
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import YMFlow.M2.Statements.Linear
public import YMFlow.Lib.Haar.Haar06
public import YMFlow.Lib.Haar.PB1
public import YMFlow.Lib.Misc.Misc18

/-!
# YMFlow.Lib.Haar.PB2

Library subject `Haar`: shared declarations and the proof declarations they need,
copied here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.HSForm.Hodge`
- `YMFlow.M2.Proofs.HSForm.PartC`
- `YMFlow.M2.Proofs.HSForm.Inv`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Haar

open scoped Matrix.Norms.Frobenius Topology ENNReal RealInnerProductSpace
open Filter MeasureTheory
open YMFlow
variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {X : (ι → SU N) → (ι → Lie N)} {G : (ι → SU N) → HS.TwoForm ι N}

theorem hodge_Z (hX : MemLp X 2 (HS.haar ι N)) (hext : HS.IsExtDeriv X G)
    (hG : MemLp G 2 (HS.haar ι N)) (m : ℕ) :
    ∃ w, HS.IsSmooth w ∧ (N : ℝ) ^ 2 / 2 *
      ∫ U, HS.vNormSq (fld (pc hX m) U - HS.grad w U) ∂HS.haar ι N ≤
        ∫ U, HS.twoNormSq (G U) ∂HS.haar ι N := by
  have hp := pc_mem hX m
  have hps : ∀ c, HS.IsSmooth (pc hX m c : (ι → SU N) → ℝ) := fun c => isSmooth_of_mem_Vm (hp c)
  obtain ⟨q0, hq0, e0⟩ := divH_mem hp
  have hmean : ∫ U, q0 U ∂HS.haar ι N = 0 := by
    simp only [e0, divH_fld]
    rw [integral_neg, integral_finsetSum _ fun a _ => ic (continuous_vD (hps a) a)]
    simp [integral_vD_eq_zero (hps _)]
  obtain ⟨w, hw, hwe⟩ := exists_lap_preimage hq0 hmean
  have hws := isSmooth_of_mem_Vm hw
  refine ⟨w, hws, ?_⟩
  have hgx : ∀ c, xc (HS.grad w) c = vD w c := fun c => funext fun V => cmp_grad hws V c
  have hgs : ∀ c, HS.IsSmooth (xc (HS.grad w) c) := fun c => by
    rw [hgx]; exact isSmooth_vD hws c
  have hZx : ∀ c, xc (fun V => fld (pc hX m) V - HS.grad w V) c =
      fun V => pc hX m c V - vD w c V := fun c => funext fun V => by
    simp only [xc, cmp_sub]
    rw [show cmp (fld (pc hX m) V) c = pc hX m c V from cmp_sum_smul _ c, cmp_grad hws]
    rfl
  have hZs : ∀ c, HS.IsSmooth (xc (fun V => fld (pc hX m) V - HS.grad w V) c) := fun c => by
    rw [hZx]; exact isSmooth_sub (hps c) (isSmooth_vD hws c)
  have h := bochner_haar hZs
  have hdiv : ∀ U, divH (fun _ => 0) (fun V => fld (pc hX m) V - HS.grad w V) U = 0 := by
    intro U
    have h1 := hwe U
    rw [e0, divH_fld] at h1
    have hd : ∀ a, vD (fun V => pc hX m a V - vD w a V) a U =
        vD (pc hX m a) a U - vD (vD w a) a U := fun a =>
      vDeriv_sub (hps a) (isSmooth_vD hws a) U _
    have h0 : ∀ a, vD (fun _ : ι → SU N => (0 : ℝ)) a U = 0 := fun a => vDeriv_const 0 U _
    simp only [divH, hZx, hd, h0, mul_zero, add_zero, neg_sub, Finset.sum_sub_distrib]
    linarith
  have hd : ∀ U a b, dX (fun V => fld (pc hX m) V - HS.grad w V) U a b = dX (fld (pc hX m)) U a b :=
    fun U a b => by rw [dX_sub (isSmooth_fld hp) hgs, dX_grad hws, sub_zero]
  have htw : ∀ U, HS.twoNormSq (dX (fun V => fld (pc hX m) V - HS.grad w V) U) =
      HS.twoNormSq (dX (fld (pc hX m)) U) := fun U => by
    simp only [HS.twoNormSq, hd]
  simp only [hdiv, htw, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero,
    zero_add] at h
  exact h.trans (tw_proj_le hX hext hG m)

/-- **Hodge** for Haar measure: the squared distance of `X` from the gradients is at most
`2/N² ∫|G|²`. -/
theorem hodge_haar (hN : 0 < N) (hX : MemLp X 2 (HS.haar ι N)) (hext : HS.IsExtDeriv X G)
    (hG : MemLp G 2 (HS.haar ι N)) {ε : ℝ} (hε : 0 < ε) :
    ∃ u, HS.IsSmooth u ∧ ∫ U, HS.vNormSq (X U - HS.grad u U) ∂HS.haar ι N ≤
      2 / (N : ℝ) ^ 2 * ∫ U, HS.twoNormSq (G U) ∂HS.haar ι N + ε := by
  set T := ∫ U, HS.twoNormSq (G U) ∂HS.haar ι N
  have hT : 0 ≤ T := integral_nonneg fun U => YMFlow.Lib.Misc.twoNormSq_nonneg _
  set K := 2 / (N : ℝ) ^ 2 * T
  have hK : 0 ≤ K := by positivity
  set δ := ε / (2 * (K + 1))
  have hδ : 0 < δ := by positivity
  have hδK : δ * K ≤ ε / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have ht := tendsto_finsetSum Finset.univ fun c _ =>
    YMFlow.Lib.Misc.tendsto_proj (ν := HS.haar ι N) (memLp_xc hX c)
  simp only [Finset.sum_const_zero] at ht
  have hb : (0 : ℝ) < ε / 2 / (1 + 1 / δ) := by positivity
  obtain ⟨m, hm⟩ := (ht.eventually (Iio_mem_nhds hb)).exists
  obtain ⟨w, hws, hw⟩ := hodge_Z hX hext hG m
  refine ⟨w, hws, ?_⟩
  have hN2 : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
  have hZ : ∫ U, HS.vNormSq (fld (pc hX m) U - HS.grad w U) ∂HS.haar ι N ≤ K := by
    rw [show K = 2 / (N : ℝ) ^ 2 * T from rfl, div_mul_eq_mul_div, le_div_iff₀ hN2]
    linarith
  have hsq : ∀ c, Integrable (fun U => (xc X c U - pc hX m c U) ^ 2) (HS.haar ι N) := fun c =>
    (memLp_two_iff_integrable_sq ((memLp_xc hX c).sub
      (memLp_of_continuous (pc hX m c).continuous _ 2)).1).1
      ((memLp_xc hX c).sub (memLp_of_continuous (pc hX m c).continuous _ 2))
  have hXY : ∫ U, HS.vNormSq (X U - fld (pc hX m) U) ∂HS.haar ι N =
      ∑ c, ∫ U, (xc X c U - pc hX m c U) ^ 2 ∂HS.haar ι N := by
    have e : ∀ U, HS.vNormSq (X U - fld (pc hX m) U) = ∑ c, (xc X c U - pc hX m c U) ^ 2 := by
      intro U
      rw [vNormSq_eq]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [cmp_sub, show cmp (fld (pc hX m) U) c = pc hX m c U from cmp_sum_smul _ c]
      rfl
    simp only [e]
    exact integral_finsetSum _ fun c _ => hsq c
  have I1 : Integrable (fun U => HS.vNormSq (X U - HS.grad w U)) (HS.haar ι N) :=
    integrable_vNormSq (hX.sub (memLp_of_continuous (continuous_grad hws) _ 2))
  have I2 : Integrable (fun U => (1 + δ) * HS.vNormSq (fld (pc hX m) U - HS.grad w U))
      (HS.haar ι N) :=
    (ic (continuous_vNormSq ((continuous_fld _).sub (continuous_grad hws)))).const_mul _
  have I3 : Integrable (fun U => (1 + 1 / δ) * HS.vNormSq (X U - fld (pc hX m) U))
      (HS.haar ι N) :=
    (integrable_vNormSq (hX.sub (memLp_of_continuous (continuous_fld _) _ 2))).const_mul _
  calc ∫ U, HS.vNormSq (X U - HS.grad w U) ∂HS.haar ι N
      ≤ ∫ U, ((1 + δ) * HS.vNormSq (fld (pc hX m) U - HS.grad w U) +
          (1 + 1 / δ) * HS.vNormSq (X U - fld (pc hX m) U)) ∂HS.haar ι N :=
        integral_mono I1 (I2.add I3) fun U => vNormSq_sub_le _ _ _ hδ
    _ = (1 + δ) * ∫ U, HS.vNormSq (fld (pc hX m) U - HS.grad w U) ∂HS.haar ι N +
          (1 + 1 / δ) * ∑ c, ∫ U, (xc X c U - pc hX m c U) ^ 2 ∂HS.haar ι N := by
        rw [integral_add I2 I3, integral_const_mul, integral_const_mul, hXY]
    _ ≤ (1 + δ) * K + (1 + 1 / δ) * (ε / 2 / (1 + 1 / δ)) := by
        gcongr
        exact (hm).le
    _ ≤ K + ε := by
        rw [mul_div_cancel₀ _ (by positivity)]
        nlinarith

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open scoped Matrix.Norms.Frobenius Topology ENNReal RealInnerProductSpace
open Filter MeasureTheory
open YMFlow
variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The distance from the gradients for a law. -/
theorem hodge_mu (hN : 0 < N) {μ : Measure (ι → SU N)} (d : LawData μ)
    {X : (ι → SU N) → (ι → Lie N)} {G : (ι → SU N) → HS.TwoForm ι N} (hX : MemLp X 2 μ)
    (hext : HS.IsExtDeriv X G) (hG : MemLp G 2 μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ u, HS.IsSmooth u ∧ ∫ U, HS.vNormSq (X U - HS.grad u U) ∂μ ≤
      2 * d.A / (d.a * (N : ℝ) ^ 2) * ∫ U, HS.twoNormSq (G U) ∂μ + ε := by
  have hA := d.hA
  have ha := d.ha
  obtain ⟨u, hu, hle⟩ := hodge_haar hN (d.memLp_haar hX) hext (d.memLp_haar hG)
    (ε := ε / d.A) (by positivity)
  refine ⟨u, hu, ?_⟩
  have I : Integrable (fun U => HS.vNormSq (X U - HS.grad u U)) (HS.haar ι N) :=
    integrable_vNormSq ((d.memLp_haar hX).sub (memLp_of_continuous (continuous_grad hu) _ 2))
  have q1 := integral_mu_le d (fun U => YMFlow.Lib.Misc.vNormSq_nonneg _) I
  have q2 := integral_haar_le_mu d (fun U => YMFlow.Lib.Misc.twoNormSq_nonneg _)
    (integrable_twoNormSq (d.memLp_haar hG))
  have hN2 : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
  calc ∫ U, HS.vNormSq (X U - HS.grad u U) ∂μ
      ≤ d.A * ∫ U, HS.vNormSq (X U - HS.grad u U) ∂HS.haar ι N := q1
    _ ≤ d.A * (2 / (N : ℝ) ^ 2 * ∫ U, HS.twoNormSq (G U) ∂HS.haar ι N + ε / d.A) := by gcongr
    _ = 2 * d.A / (d.a * (N : ℝ) ^ 2) * (d.a * ∫ U, HS.twoNormSq (G U) ∂HS.haar ι N) + ε := by
        field_simp
    _ ≤ 2 * d.A / (d.a * (N : ℝ) ^ 2) * ∫ U, HS.twoNormSq (G U) ∂μ + ε := by gcongr

/-- Part (c) of x.hsform, with `c = N²/(8r)`. -/
theorem coercive_part (N : ℕ) : _root_.YMFlow.M2.HSForm.Coercive N := by
  intro r hr
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine ⟨1, one_pos, fun ι _ _ μ w a A _ _ _ _ _ _ X _ => ?_⟩
    have h0 : ∀ U, HS.vNormSq (X U) = 0 := fun U => by
      unfold HS.vNormSq
      refine Finset.sum_eq_zero fun e _ => ?_
      rw [← real_inner_self_eq_norm_sq, YMFlow.Lib.Misc.inner_eq]
      simp
    simp [h0]
  refine ⟨(N : ℝ) ^ 2 / (8 * r), by positivity,
    fun ι _ _ μ w a A hprob ha hAr hw hb hμ X hXfd => ?_⟩
  let d : LawData μ := ⟨w, a, A, ha, hw, hb, hμ⟩
  have hAr' : d.A ≤ r * d.a := hAr
  have hA := d.hA
  have ha' := d.ha
  obtain ⟨-, hX2, ⟨g, hg⟩, ⟨G, hext, hG⟩⟩ := id hXfd
  rw [energy_eq d hXfd hg hext hG]
  have IG : Integrable (fun U => g U ^ 2) μ := (memLp_two_iff_integrable_sq hg.2.1.1).1 hg.2.1
  have IT := integrable_twoNormSq hG
  have IGT : Integrable (fun U => g U ^ 2 + HS.twoNormSq (G U)) μ := IG.add IT
  rw [← ofReal_integral_eq_lintegral_ofReal IGT (Eventually.of_forall fun U =>
    add_nonneg (sq_nonneg _) (YMFlow.Lib.Misc.twoNormSq_nonneg _)), integral_add IG IT]
  refine ENNReal.ofReal_le_ofReal ?_
  set κ := 2 * d.A / (d.a * (N : ℝ) ^ 2)
  set Sx := ∫ U, HS.vNormSq (X U) ∂μ
  set Sg := ∫ U, g U ^ 2 ∂μ
  set T := ∫ U, HS.twoNormSq (G U) ∂μ
  have hT : 0 ≤ T := integral_nonneg fun U => YMFlow.Lib.Misc.twoNormSq_nonneg _
  have hSg : 0 ≤ Sg := integral_nonneg fun U => sq_nonneg _
  have hN2 : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
  have hκ0 : 0 < κ := by positivity
  have hfin : Sx ≤ 5 / 2 * κ * T + 4 * κ * Sg := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨u, hu, hle⟩ := hodge_mu hN d hX2 hext hG (ε := 2 * ε / 5) (by positivity)
    have := coercive_core hN d hX2 hg hu
    nlinarith
  have hκ : κ ≤ 2 * r / (N : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) hN2]
    nlinarith
  have hr0 : 0 < r := by linarith
  calc (N : ℝ) ^ 2 / (8 * r) * Sx ≤ (N : ℝ) ^ 2 / (8 * r) * (4 * κ * (T + Sg)) := by
        gcongr; nlinarith
    _ ≤ (N : ℝ) ^ 2 / (8 * r) * (4 * (2 * r / (N : ℝ) ^ 2) * (T + Sg)) := by gcongr
    _ = Sg + T := by field_simp; ring

theorem coer_bound {μ : Measure (ι → SU N)} (hμ : HS.IsLaw μ) : ∃ c : ℝ, 0 < c ∧
    ∀ (X : (ι → SU N) → (ι → Lie N)) (g : (ι → SU N) → ℝ) (G : (ι → SU N) → HS.TwoForm ι N),
      Measurable X → HS.IsDivergence μ X g → HS.IsExtDeriv X G → MemLp G 2 μ →
        c * ∫ U, HS.vNormSq (X U) ∂μ ≤ ∫ U, (g U ^ 2 + HS.twoNormSq (G U)) ∂μ := by
  haveI := hμ.1
  obtain ⟨d⟩ := IsLaw.data hμ
  obtain ⟨c, hc, hcoer⟩ := coercive_part N (max 1 (d.A / d.a)) (le_max_left _ _)
  refine ⟨c, hc, fun X g G hm hd he hG => ?_⟩
  have hfd : HS.InFd μ X := ⟨hm, hd.1, ⟨g, hd⟩, ⟨G, he, hG⟩⟩
  have hAr : d.A ≤ max 1 (d.A / d.a) * d.a := by
    calc d.A = d.A / d.a * d.a := by field_simp [d.ha.ne']
      _ ≤ max 1 (d.A / d.a) * d.a := mul_le_mul_of_nonneg_right (le_max_right _ _) d.ha.le
  have h1 := hcoer ι μ d.w d.a d.A hμ.1 d.ha hAr d.hw d.hb d.hμ X hfd
  rw [energy_eq d hfd hd he hG] at h1
  have hint : Integrable (fun U => g U ^ 2 + HS.twoNormSq (G U)) μ :=
    ((memLp_two_iff_integrable_sq hd.2.1.1).1 hd.2.1).add (integrable_twoNormSq hG)
  have hnn : ∀ U, 0 ≤ g U ^ 2 + HS.twoNormSq (G U) := fun U =>
    add_nonneg (sq_nonneg _) (YMFlow.Lib.Misc.twoNormSq_nonneg _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnn)] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hnn)).1 h1

theorem coercive_S {μ : Measure (ι → SU N)} [IsProbabilityMeasure μ] (hμ : HS.IsLaw μ) :
    IsCoercive (BS μ) := by
  obtain ⟨c, hc, hb⟩ := coer_bound hμ
  refine ⟨c / (1 + 2 * c), by positivity, fun u => ?_⟩
  obtain ⟨X, g, G, hm, hd, he, hG, hu⟩ := u.2
  have IX := integrable_vNormSq (ν := μ) hd.1
  have IG : Integrable (fun U => g U ^ 2) μ := (memLp_two_iff_integrable_sq hd.2.1.1).1 hd.2.1
  have IR := integrable_twoNormSq (ν := μ) hG
  have hB : BS μ u u = ∫ U, g U ^ 2 ∂μ + ∫ U, HS.twoNormSq (G U) ∂μ := by
    rw [BS_apply, Bfull_emb hu hu, ← integral_add IG IR]
    exact integral_congr_ae (Eventually.of_forall fun U => by
      simp only [twoInner_self, sq])
  have hn : ‖u‖ * ‖u‖ = ∫ U, HS.vNormSq (X U) ∂μ + ∫ U, g U ^ 2 ∂μ +
      2 * ∫ U, HS.twoNormSq (G U) ∂μ := by
    have e : ‖u‖ * ‖u‖ = ∫ U, (HS.vNormSq (X U) + g U ^ 2 + 2 * HS.twoNormSq (G U)) ∂μ := by
      change ‖(u : Lp (Fx ι N) 2 μ)‖ * ‖(u : Lp (Fx ι N) 2 μ)‖ = _
      rw [← sq, ← real_inner_self_eq_norm_sq, inner_Lp_emb hu hu]
      exact integral_congr_ae (Eventually.of_forall fun U => by
        simp only [real_inner_self_eq_norm_sq, norm_sq_emb])
    have IXG : Integrable (fun U => HS.vNormSq (X U) + g U ^ 2) μ := IX.add IG
    rw [e, integral_add IXG (IR.const_mul 2), integral_add IX IG, integral_const_mul]
  have h1 := hb X g G hm hd he hG
  rw [integral_add IG IR] at h1
  have P0 : 0 ≤ ∫ U, HS.vNormSq (X U) ∂μ := integral_nonneg fun U => YMFlow.Lib.Misc.vNormSq_nonneg _
  have Q0 : 0 ≤ ∫ U, g U ^ 2 ∂μ := integral_nonneg fun U => sq_nonneg _
  have R0 : 0 ≤ ∫ U, HS.twoNormSq (G U) ∂μ := integral_nonneg fun U => YMFlow.Lib.Misc.twoNormSq_nonneg _
  rw [mul_assoc, hn, hB, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

end YMFlow.Lib.Haar
