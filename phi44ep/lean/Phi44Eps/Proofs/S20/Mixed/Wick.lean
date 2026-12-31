module

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.Moments.Covariance
import Phi44Eps.Proofs.Foundations.LogLaplace.Gaussian
import Phi44Eps.Proofs.S6.TwoCurrents.Cumulant
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Wick's formula with means

Paper `paper/phi44eps.tex`, lines 9084–9087, in the proof of Lemma 20.11. For a jointly Gaussian triple `(X,Y,Z)` the mean of `X² Y Z` is `(Var X + (E X)²) cov(Y,Z) + 2 cov(X,Y) cov(X,Z)` and terms with a factor `E Y` or `E Z` (`wick_mean`).
The centred formula comes from the fourth cumulant, the moments of odd order vanish by symmetry, and the triple is reduced to pairs by polarization.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace Phi44Eps.Proofs.LongWave

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- `f` is integrable and has the mean `c`. -/
structure HasMean (f : Ω → ℝ) (c : ℝ) (P : Measure Ω) : Prop where
  integrable : Integrable f P
  integral_eq : ∫ ω, f ω ∂P = c

namespace HasMean

variable {f g : Ω → ℝ} {a b : ℝ}

theorem add (hf : HasMean f a P) (hg : HasMean g b P) : HasMean (fun ω => f ω + g ω) (a + b) P :=
  ⟨hf.integrable.add hg.integrable, by rw [integral_add hf.integrable hg.integrable, hf.integral_eq, hg.integral_eq]⟩

theorem const_mul (hf : HasMean f a P) (c : ℝ) : HasMean (fun ω => c * f ω) (c * a) P :=
  ⟨hf.integrable.const_mul c, by rw [integral_const_mul, hf.integral_eq]⟩

theorem congr (hf : HasMean f a P) (h : ∀ ω, f ω = g ω) (hc : a = b) : HasMean g b P := by
  obtain rfl : f = g := funext h
  exact hc ▸ hf

theorem const [IsProbabilityMeasure P] (c : ℝ) : HasMean (fun _ => c) c P := ⟨integrable_const c, by simp⟩

end HasMean

/-- Translating a Gaussian vector preserves Gaussianity. -/
private theorem gaussian_sub_const {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {X : Ω → E} (h : HasGaussianLaw X P) (c : E) :
    HasGaussianLaw (fun ω => X ω - c) P := by
  have h1 := h.isGaussian_map
  refine ⟨h.aemeasurable.sub_const c, ?_⟩
  change IsGaussian (P.map ((fun x : E => x - c) ∘ X))
  rw [← AEMeasurable.map_map_of_aemeasurable (show Measurable (fun x : E => x - c) from (continuous_id.sub continuous_const).measurable).aemeasurable h.aemeasurable]
  infer_instance

/-- The fourth moment of a centred jointly Gaussian pair. -/
private theorem wick_pair {X Y : Ω → ℝ} (h : HasGaussianLaw (fun ω => (X ω, Y ω)) P) (hx : ∫ ω, X ω ∂P = 0) (hy : ∫ ω, Y ω ∂P = 0) :
    HasMean (fun ω => X ω ^ 2 * Y ω ^ 2) ((∫ ω, X ω * X ω ∂P) * (∫ ω, Y ω * Y ω ∂P) + 2 * (∫ ω, X ω * Y ω ∂P) ^ 2) P := by
  have h9 := h.isProbabilityMeasure
  let L : (ℝ × ℝ) →L[ℝ] (Fin 4 → ℝ) := ContinuousLinearMap.pi fun i => if i < 2 then ContinuousLinearMap.fst ℝ ℝ ℝ else ContinuousLinearMap.snd ℝ ℝ ℝ
  let F : Ω → Fin 4 → ℝ := fun ω => L (X ω, Y ω)
  have hF : HasGaussianLaw F P := h.map_fun L
  have h0 : ∀ ω, F ω 0 = X ω := fun _ => rfl
  have h1 : ∀ ω, F ω 1 = X ω := fun _ => rfl
  have h2 : ∀ ω, F ω 2 = Y ω := fun _ => rfl
  have h3 : ∀ ω, F ω 3 = Y ω := fun _ => rfl
  have hG := gaussianCumulants Ω P (Fin 4) (fun i ω => F ω i) hF
  have hm := hG.1 (univ : Finset (Fin 4))
  have he : (fun ω => ∏ i : Fin 4, F ω i) = fun ω => X ω ^ 2 * Y ω ^ 2 := by
    funext ω
    rw [Fin.prod_univ_four, h0, h1, h2, h3]
    ring
  rw [he] at hm
  refine ⟨hm, ?_⟩
  let ν := P.map F
  have hν (g : (Fin 4 → ℝ) → ℝ) (hg : Measurable g) : ∫ v, g v ∂ν = ∫ ω, g (F ω) ∂P := integral_map hF.aemeasurable hg.aestronglyMeasurable
  have hc : signedCumulant ν (id : Fin 4 → Fin 4) = 0 := by
    rw [signedCumulant]
    have heq : jointCumulant ν (fun i v => v (id i)) = jointCumulant P (fun i ω => F ω i) := by
      unfold jointCumulant
      refine sum_congr rfl fun π _ => ?_
      congr 1
      refine prod_congr rfl fun Q _ => ?_
      exact hν _ (Finset.measurable_fun_prod _ fun i _ => measurable_pi_apply i)
    rw [heq, hG.2 (by simp), mul_zero]
  have hμ (i : Fin 4) : ∫ v, v (id i) ∂ν = 0 := by
    rw [hν _ (measurable_pi_apply _)]
    fin_cases i
    · exact hx
    · exact hx
    · exact hy
    · exact hy
  have hw := TwoCurrents.signedCumulant_four ν (id : Fin 4 → Fin 4) hμ
  rw [hc] at hw
  simp only [id_eq] at hw
  have hp (i j : Fin 4) : (∫ v, v i * v j ∂ν) = ∫ ω, F ω i * F ω j ∂P := hν _ ((measurable_pi_apply i).mul (measurable_pi_apply j))
  have hprod : (∫ v, ∏ i : Fin 4, v i ∂ν) = ∫ ω, ∏ i : Fin 4, F ω i ∂P := hν _ (Finset.measurable_fun_prod _ fun i _ => measurable_pi_apply i)
  simp only [hp, hprod] at hw
  simp only [h0, h1, h2, h3, he] at hw
  linarith

/-- The third moment of a centred Gaussian variable vanishes. -/
private theorem cube_mean {X : Ω → ℝ} (h : HasGaussianLaw X P) (hx : ∫ ω, X ω ∂P = 0) : HasMean (fun ω => X ω ^ 3) 0 P := by
  have h9 := h.isProbabilityMeasure
  have hi : Integrable (fun ω => X ω ^ 3) P := by
    have h1 := (h.memLp (p := 3) (by norm_num)).integrable_norm_pow (by norm_num)
    exact h1.mono' (h.aemeasurable.pow_const 3).aestronglyMeasurable (.of_forall fun ω => by rw [norm_pow])
  refine ⟨hi, ?_⟩
  have h1 := h.map_eq_gaussianReal
  rw [hx] at h1
  have h2 : ∫ ω, X ω ^ 3 ∂P = ∫ v, v ^ 3 ∂P.map X := (integral_map h.aemeasurable (by fun_prop : Measurable fun v : ℝ => v ^ 3).aestronglyMeasurable).symm
  have h3 : ∫ v, v ^ 3 ∂P.map X = ∫ v, (-v) ^ 3 ∂P.map X := by
    have h4 : (P.map X).map (fun v => -v) = P.map X := by rw [h1, gaussianReal_map_neg, neg_zero]
    conv_lhs => rw [← h4]
    exact integral_map measurable_neg.aemeasurable (by fun_prop : Measurable fun v : ℝ => v ^ 3).aestronglyMeasurable
  have h5 : ∫ v, (-v) ^ 3 ∂P.map X = -∫ v, v ^ 3 ∂P.map X := by
    rw [← integral_neg]
    exact integral_congr_ae (.of_forall fun v => by ring)
  linarith

section Triple

variable {X Y Z : Ω → ℝ}

private theorem comb (h : HasGaussianLaw (fun ω => (X ω, Y ω, Z ω)) P) (a b c : ℝ) : HasGaussianLaw (fun ω => a * X ω + b * Y ω + c * Z ω) P := by
  have h1 := h.map_fun (a • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) + b • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
    c • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
  exact h1.congr (.of_forall fun ω => rfl)

private theorem comb_pair (h : HasGaussianLaw (fun ω => (X ω, Y ω, Z ω)) P) (b c : ℝ) : HasGaussianLaw (fun ω => (X ω, b * Y ω + c * Z ω)) P := by
  have h1 := h.map_fun ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod (b • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
    c • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
  exact h1.congr (.of_forall fun ω => rfl)

/-- The moments of a centred jointly Gaussian triple. -/
private theorem centred_moments (h : HasGaussianLaw (fun ω => (X ω, Y ω, Z ω)) P) (hx : ∫ ω, X ω ∂P = 0) (hy : ∫ ω, Y ω ∂P = 0) (hz : ∫ ω, Z ω ∂P = 0) :
    HasMean (fun ω => X ω ^ 2 * Y ω) 0 P ∧ HasMean (fun ω => X ω ^ 2 * Z ω) 0 P ∧ HasMean (fun ω => X ω * Y ω * Z ω) 0 P ∧
      HasMean (fun ω => X ω ^ 2 * (Y ω * Z ω)) ((∫ ω, X ω * X ω ∂P) * (∫ ω, Y ω * Z ω ∂P) + 2 * ((∫ ω, X ω * Y ω ∂P) * ∫ ω, X ω * Z ω ∂P)) P := by
  have lx : HasGaussianLaw X P := h.fst
  have ly : HasGaussianLaw Y P := h.snd.fst
  have lz : HasGaussianLaw Z P := h.snd.snd
  have hc (a b c : ℝ) : HasMean (fun ω => (a * X ω + b * Y ω + c * Z ω) ^ 3) 0 P := by
    have h1 : HasMean (fun ω => a * X ω + b * Y ω + c * Z ω) (a * 0 + b * 0 + c * 0) P :=
      (((HasMean.mk lx.integrable hx).const_mul a).add ((HasMean.mk ly.integrable hy).const_mul b)).add ((HasMean.mk lz.integrable hz).const_mul c)
    exact cube_mean (comb h a b c) (by rw [h1.integral_eq]; ring)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ((((hc 1 1 0).add ((hc 1 (-1) 0).const_mul (-1))).add ((hc 0 1 0).const_mul (-2))).const_mul (1 / 6)).congr (fun ω => by ring) (by ring)
  · exact ((((hc 1 0 1).add ((hc 1 0 (-1)).const_mul (-1))).add ((hc 0 0 1).const_mul (-2))).const_mul (1 / 6)).congr (fun ω => by ring) (by ring)
  · exact ((((hc 1 1 1).add ((hc 1 1 (-1)).const_mul (-1))).add (((hc 1 (-1) 1).const_mul (-1)).add ((hc (-1) 1 1).const_mul (-1)))).const_mul (1 / 24)).congr (fun ω => by ring) (by ring)
  · have hp (b c : ℝ) := wick_pair (comb_pair h b c) hx (by
      rw [integral_add (ly.integrable.const_mul b) (lz.integrable.const_mul c), integral_const_mul, integral_const_mul, hy, hz]
      ring)
    have hXY : Integrable (fun ω => X ω * Y ω) P := lx.memLp_two.integrable_mul ly.memLp_two
    have hXZ : Integrable (fun ω => X ω * Z ω) P := lx.memLp_two.integrable_mul lz.memLp_two
    have hYZ : Integrable (fun ω => Y ω * Z ω) P := ly.memLp_two.integrable_mul lz.memLp_two
    have hYY : Integrable (fun ω => Y ω * Y ω) P := ly.memLp_two.integrable_mul ly.memLp_two
    have hZZ : Integrable (fun ω => Z ω * Z ω) P := lz.memLp_two.integrable_mul lz.memLp_two
    have e1 (b c : ℝ) : ∫ ω, X ω * (b * Y ω + c * Z ω) ∂P = b * (∫ ω, X ω * Y ω ∂P) + c * ∫ ω, X ω * Z ω ∂P :=
      (((HasMean.mk hXY rfl).const_mul b).add ((HasMean.mk hXZ rfl).const_mul c)).congr (fun ω => by ring) rfl |>.integral_eq
    have e2 (b c : ℝ) : ∫ ω, (b * Y ω + c * Z ω) * (b * Y ω + c * Z ω) ∂P = b ^ 2 * (∫ ω, Y ω * Y ω ∂P) + c ^ 2 * (∫ ω, Z ω * Z ω ∂P) + 2 * b * c * ∫ ω, Y ω * Z ω ∂P :=
      ((((HasMean.mk hYY rfl).const_mul (b ^ 2)).add ((HasMean.mk hZZ rfl).const_mul (c ^ 2))).add ((HasMean.mk hYZ rfl).const_mul (2 * b * c))).congr (fun ω => by ring) rfl |>.integral_eq
    simp only [e1, e2] at hp
    exact (((hp 1 1).add ((hp 1 (-1)).const_mul (-1))).const_mul (1 / 4)).congr (fun ω => by ring) (by ring)

/-- **Wick's formula with means** (line 9084). -/
theorem wick_mean (h : HasGaussianLaw (fun ω => (X ω, Y ω, Z ω)) P) :
    HasMean (fun ω => X ω ^ 2 * (Y ω * Z ω))
      ((Var[X; P] + (∫ ω, X ω ∂P) ^ 2) * cov[Y, Z; P] + 2 * (cov[X, Y; P] * cov[X, Z; P]) +
        ((Var[X; P] + (∫ ω, X ω ∂P) ^ 2) * ((∫ ω, Y ω ∂P) * ∫ ω, Z ω ∂P) + 2 * (∫ ω, X ω ∂P) * ((∫ ω, Y ω ∂P) * cov[X, Z; P] + (∫ ω, Z ω ∂P) * cov[X, Y; P]))) P := by
  have h9 := h.isProbabilityMeasure
  have lx : HasGaussianLaw X P := h.fst
  have ly : HasGaussianLaw Y P := h.snd.fst
  have lz : HasGaussianLaw Z P := h.snd.snd
  set m := ∫ ω, X ω ∂P with hm
  set a := ∫ ω, Y ω ∂P with ha
  set b := ∫ ω, Z ω ∂P with hb
  have h' : HasGaussianLaw (fun ω => (X ω - m, Y ω - a, Z ω - b)) P := gaussian_sub_const h (m, a, b)
  have z0 {W : Ω → ℝ} (hW : HasGaussianLaw W P) {c : ℝ} (hc : ∫ ω, W ω ∂P = c) : HasMean (fun ω => W ω - c) 0 P :=
    ((HasMean.mk hW.integrable hc).add (HasMean.const (-c))).congr (fun ω => by ring) (by ring)
  have mx := z0 lx hm.symm
  have my := z0 ly ha.symm
  have mz := z0 lz hb.symm
  obtain ⟨c1, c2, c3, c4⟩ := centred_moments h' mx.integral_eq my.integral_eq mz.integral_eq
  have k {U V : Ω → ℝ} {p q : ℝ} (hU : HasGaussianLaw U P) (hV : HasGaussianLaw V P) (hp : ∫ ω, U ω ∂P = p) (hq : ∫ ω, V ω ∂P = q) : HasMean (fun ω => (U ω - p) * (V ω - q)) (cov[U, V; P]) P := by
    refine ⟨(hU.memLp_two.sub (memLp_const p)).integrable_mul (hV.memLp_two.sub (memLp_const q)), ?_⟩
    rw [covariance, hp, hq]
  have kxx := k lx lx hm.symm hm.symm
  rw [covariance_self lx.aemeasurable] at kxx
  have kxy := k lx ly hm.symm ha.symm
  have kxz := k lx lz hm.symm hb.symm
  have kyz := k ly lz ha.symm hb.symm
  rw [kxx.integral_eq, kxy.integral_eq, kxz.integral_eq, kyz.integral_eq] at c4
  refine (((c4.add ((c1.const_mul b).add (c2.const_mul a))).add ((kxx.const_mul (a * b)).add ((c3.const_mul (2 * m)).add ((kxy.const_mul (2 * m * b)).add (kxz.const_mul (2 * m * a)))))).add
    (((mx.const_mul (2 * m * a * b)).add (kyz.const_mul (m ^ 2))).add (((my.const_mul (m ^ 2 * b)).add (mz.const_mul (m ^ 2 * a))).add (HasMean.const (m ^ 2 * a * b))))).congr (fun ω => by ring) (by ring)

end Triple

end Phi44Eps.Proofs.LongWave
