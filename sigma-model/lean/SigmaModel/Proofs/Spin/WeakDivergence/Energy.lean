module

public import SigmaModel.Statements.Spin.Errors
public import SigmaModel.Proofs.Spin.WeakDivergence.Fubini
public import SigmaModel.Proofs.Spin.WeakDivergence.ConditionalEnergy
public import SigmaModel.Proofs.Spin.WeakDivergence.Moments

/-!
# Scalar weak divergence energy estimate

SpinErrorEnergy, L3593–L3602. Test in each input law, integrate the
nonnegative upper bound, apply Hölder and solve the scalar inequality.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel

namespace SpinWeakDivergenceProof

private theorem spinLp_bound {Ω E : Type} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} {p : ℝ≥0} {f : Ω → E} {A : ℝ}
    (h : SpinLpLe μ p f A) (hA : 0 ≤ A) :
    MemLp f (ENNReal.ofReal (p : ℝ)) μ ∧ lpNorm f (ENNReal.ofReal (p : ℝ)) μ ≤ A := by
  rw [ENNReal.ofReal_coe_nnreal]
  have hm : MemLp f (p : ℝ≥0∞) μ :=
    memLp_iff.mpr (h.2.trans_lt ENNReal.ofReal_lt_top)
  refine And.intro hm ?_
  rw [← toReal_eLpNorm, ← ENNReal.toReal_ofReal hA]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top h.2

private theorem lp_norm_bound {Ω E : Type} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} {p : ℝ≥0} {f : Ω → E} {A : ℝ}
    (h : SpinLpLe μ p f A) (hA : 0 ≤ A) :
    MemLp (fun x => ‖f x‖) (ENNReal.ofReal (p : ℝ)) μ ∧
      lpNorm (fun x => ‖f x‖) (ENNReal.ofReal (p : ℝ)) μ ≤ A := by
  obtain ⟨hm, hn⟩ := spinLp_bound h hA
  exact ⟨hm.norm, (lpNorm_norm hm.aestronglyMeasurable _).trans_le hn⟩

end SpinWeakDivergenceProof

open SpinWeakDivergenceProof

theorem SpinErrorEnergy.proof : SpinErrorEnergy.Stmt := by
  classical
  intro p hp
  let P : ℝ := p
  have hP : 2 ≤ P := by exact_mod_cast hp
  have hP0 : 0 < P := by linarith
  refine ⟨Real.sqrt (P - 1) + 1, by positivity, ?_⟩
  intro X G _ _ n μ _ π hF D U err E a b _ hE hab hc hw hD herr hsites
  let f := fun q : Config G n × X => D (Bg.ambientConfig q.1, q.2)
  let u := fun y (q : Config G n × X) => ‖U q y‖
  let d := fun y (q : Config G n × X) =>
    (spinSiteDeriv (fun v => D (v, q.2)) q.1 y).toReal
  let e := fun q : Config G n × X => |err q|
  have hf : MemLp f (ENNReal.ofReal P) μ := by simpa [P, f] using hD
  have hu (y : G) := lp_norm_bound (hsites y).1 (hab y).1
  have hd (y : G) := spinLp_bound (hsites y).2 (hab y).2
  have he : MemLp e (ENNReal.ofReal P) μ ∧ lpNorm e (ENNReal.ofReal P) μ ≤ E := by
    simpa only [Real.norm_eq_abs, e, P] using lp_norm_bound herr hE
  have hpair (y : G) : MemLp (fun q => u y q * d y q) (ENNReal.ofReal (P / 2)) μ ∧
      lpNorm (fun q => u y q * d y q) (ENNReal.ofReal (P / 2)) μ ≤ a y * b y := by
    have hh := Bg.LpTools.memLp_mul_and_lpNorm_le (div_pos hP0 two_pos) hP0 hP0
      (by field_simp; ring) (hu y).1 (hd y).1
    exact ⟨hh.1, hh.2.trans (mul_le_mul (hu y).2 (hd y).2 lpNorm_nonneg (hab y).1)⟩
  let T := lpNorm f (ENNReal.ofReal P) μ
  let L := fun q => |f q| ^ P
  let W := fun y q => |f q| ^ (P - 2) * (u y q * d y q)
  let V := fun q => |f q| ^ (P - 1) * e q
  let R := fun q => (P - 1) * (∑ y, W y q) + V q
  have hL := abs_moment hP0 hf
  have hW (y : G) : Integrable (W y) μ ∧
      (∫ q, W y q ∂μ) ≤ T ^ (P - 2) * (a y * b y) := by
    have hh := weighted_product hP0 (div_pos hP0 two_pos) (sub_nonneg.mpr hP)
      (by field_simp; ring) hf (hpair y).1
      (fun q => mul_nonneg (norm_nonneg _) ENNReal.toReal_nonneg)
    exact ⟨hh.1, hh.2.trans (mul_le_mul_of_nonneg_left (hpair y).2
      (Real.rpow_nonneg lpNorm_nonneg _))⟩
  have hV : Integrable V μ ∧ (∫ q, V q ∂μ) ≤ T ^ (P - 1) * E := by
    have hh := weighted_product hP0 hP0 (by linarith : 0 ≤ P - 1)
      (by field_simp; ring) hf he.1 (fun q => abs_nonneg _)
    exact ⟨hh.1, hh.2.trans (mul_le_mul_of_nonneg_left he.2
      (Real.rpow_nonneg lpNorm_nonneg _))⟩
  have hsum : Integrable (fun q => ∑ y, W y q) μ :=
    integrable_finsetSum _ fun y _ => (hW y).1
  have hR : Integrable R μ := (hsum.const_mul (P - 1)).add hV.1
  have hLsec := nonnegative_disintegration μ π hF hL.1
    (fun q => Real.rpow_nonneg (abs_nonneg (f q)) P)
  have hRsec := nonnegative_disintegration μ π hF hR (fun q => by
    apply add_nonneg
    · apply mul_nonneg (by linarith)
      exact Finset.sum_nonneg fun y _ => mul_nonneg
        (Real.rpow_nonneg (abs_nonneg _) _) (mul_nonneg (norm_nonneg _) ENNReal.toReal_nonneg)
    · exact mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (abs_nonneg _))
  have htest : (∫ q, L q ∂μ) ≤ ∫ q, R q ∂μ := by
    rw [hF L hL.1, hF R hR]
    apply integral_mono_ae hLsec.2 hRsec.2
    filter_upwards [hLsec.1, hRsec.1] with v hvL hvR
    exact conditional_test (π v) P hP (fun q => D (q, v))
      (fun q => U (q, v)) (fun q => err (q, v)) (hc v) (hw v) hvL hvR
  have hquad : T ^ P ≤ T ^ (P - 2) * ((P - 1) * ∑ y, a y * b y) +
      T ^ (P - 1) * E := by
    have hsw := Finset.sum_le_sum (s := Finset.univ) fun y _ => (hW y).2
    rw [← Finset.mul_sum] at hsw
    calc
      T ^ P = ∫ q, L q ∂μ := hL.2.symm
      _ ≤ ∫ q, R q ∂μ := htest
      _ = (P - 1) * (∑ y, ∫ q, W y q ∂μ) + ∫ q, V q ∂μ := by
        rw [show R = fun q => (P - 1) * (∑ y, W y q) + V q from rfl,
          integral_add (hsum.const_mul _) hV.1, integral_const_mul,
          integral_finsetSum _ fun y _ => (hW y).1]
      _ ≤ (P - 1) * (T ^ (P - 2) * ∑ y, a y * b y) + T ^ (P - 1) * E :=
        add_le_add (mul_le_mul_of_nonneg_left hsw (by linarith)) hV.2
      _ = _ := by ring
  have hA : 0 ≤ ∑ y, a y * b y :=
    Finset.sum_nonneg fun y _ => mul_nonneg (hab y).1 (hab y).2
  have ht := quadratic_bound hP (show 0 ≤ T from lpNorm_nonneg)
    (mul_nonneg (by linarith) hA) hE hquad
  rw [Real.sqrt_mul (by linarith : 0 ≤ P - 1)] at ht
  have hfinal : T ≤ (Real.sqrt (P - 1) + 1) * (Real.sqrt (∑ y, a y * b y) + E) := by
    refine ht.trans ?_
    nlinarith only [Real.sqrt_nonneg (P - 1), Real.sqrt_nonneg (∑ y, a y * b y),
      hE, mul_nonneg (Real.sqrt_nonneg (P - 1)) hE]
  have hh := ENNReal.ofReal_le_ofReal hfinal
  rw [show ENNReal.ofReal T = eLpNorm f (ENNReal.ofReal P) μ by
    dsimp only [T]
    rw [← toReal_eLpNorm, ENNReal.ofReal_toReal hf.eLpNorm_ne_top],
    ENNReal.ofReal_coe_nnreal] at hh
  exact hh

end SigmaModel
