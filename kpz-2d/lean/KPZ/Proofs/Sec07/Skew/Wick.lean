module

public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import KPZ.Proofs.Sec07.Skew.GaussianFourth

/-! Polarisation of the centred Gaussian fourth moment for the Wick pairings
in Step 2 of the proof of Lemma 7.4. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Skew

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private theorem fourth_of_gaussian {X : Ω → ℝ} (hX : HasGaussianLaw X P)
    (hc : ∫ ω, X ω ∂P = 0) :
    (∫ ω, X ω ^ 4 ∂P) = 3 * (∫ ω, X ω ^ 2 ∂P) ^ 2 := by
  let V := variance X P
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have he : V = ∫ ω, X ω ^ 2 ∂P := by
    unfold V
    rw [variance_eq_integral hX.aemeasurable, hc]
    simp only [sub_zero]
  have hmap := hX.map_eq_gaussianReal
  change P.map X = gaussianReal (∫ ω, X ω ∂P) V.toNNReal at hmap
  rw [← integral_map hX.aemeasurable (by fun_prop : AEStronglyMeasurable
    (fun x : ℝ => x ^ 4) (P.map X)), hmap, hc, integral_pow_four_gaussianReal,
    Real.coe_toNNReal _ hV, he]

private theorem mul_two {a b : Ω → ℝ} (ha : MemLp a 4 P) (hb : MemLp b 4 P) :
    MemLp (fun ω => a ω * b ω) 2 P := by
  let : ENNReal.HolderTriple 4 4 2 := by
    have h : Real.HolderTriple 4 4 2 := ⟨by norm_num, by norm_num, by norm_num⟩
    simpa only [ENNReal.ofReal_ofNat] using h.ennrealOfReal
  exact ha.fun_mul hb

private theorem mul_integrable {a b : Ω → ℝ} (ha : MemLp a 2 P) (hb : MemLp b 2 P) :
    Integrable (fun ω => a ω * b ω) P := ha.integrable_mul hb

private theorem pow_four_integrable {a : Ω → ℝ} (ha : MemLp a 4 P) :
    Integrable (fun ω => a ω ^ 4) P := by
  convert mul_integrable (mul_two ha ha) (mul_two ha ha) using 1
  funext ω
  ring

private theorem pair_square {a b : Ω → ℝ} (ha : HasGaussianLaw a P)
    (hb : HasGaussianLaw b P) (hp : HasGaussianLaw (fun ω => a ω + b ω) P)
    (hm : HasGaussianLaw (fun ω => a ω - b ω) P)
    (ha₀ : ∫ ω, a ω ∂P = 0) (hb₀ : ∫ ω, b ω ∂P = 0) :
    (∫ ω, a ω ^ 2 * b ω ^ 2 ∂P) =
      (∫ ω, a ω ^ 2 ∂P) * (∫ ω, b ω ^ 2 ∂P) +
        2 * (∫ ω, a ω * b ω ∂P) ^ 2 := by
  have hp₀ : (∫ ω, a ω + b ω ∂P) = 0 := by
    rw [integral_add ha.integrable hb.integrable, ha₀, hb₀, add_zero]
  have hm₀ : (∫ ω, a ω - b ω ∂P) = 0 := by
    rw [integral_sub ha.integrable hb.integrable, ha₀, hb₀, sub_zero]
  have ha₂ := ha.memLp_two.integrable_sq
  have hb₂ := hb.memLp_two.integrable_sq
  have hab := mul_integrable ha.memLp_two hb.memLp_two
  have hadd : Integrable (fun ω => a ω ^ 2 + b ω ^ 2) P := ha₂.add hb₂
  have hplus : (∫ ω, (a ω + b ω) ^ 2 ∂P) =
      (∫ ω, a ω ^ 2 ∂P) + (∫ ω, b ω ^ 2 ∂P) + 2 * (∫ ω, a ω * b ω ∂P) := by
    calc
      _ = ∫ ω, (a ω ^ 2 + b ω ^ 2) + 2 * (a ω * b ω) ∂P := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun _ => by ring)
      _ = _ := by
        rw [integral_add hadd (hab.const_mul 2), integral_add ha₂ hb₂,
          integral_const_mul]
  have hminus : (∫ ω, (a ω - b ω) ^ 2 ∂P) =
      (∫ ω, a ω ^ 2 ∂P) + (∫ ω, b ω ^ 2 ∂P) - 2 * (∫ ω, a ω * b ω ∂P) := by
    calc
      _ = ∫ ω, (a ω ^ 2 + b ω ^ 2) - 2 * (a ω * b ω) ∂P := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun _ => by ring)
      _ = _ := by
        rw [integral_sub hadd (hab.const_mul 2), integral_add ha₂ hb₂,
          integral_const_mul]
  have hap := pow_four_integrable (ha.memLp (p := 4) (by norm_num))
  have hbp := pow_four_integrable (hb.memLp (p := 4) (by norm_num))
  have hpp := pow_four_integrable (hp.memLp (p := 4) (by norm_num))
  have hmp := pow_four_integrable (hm.memLp (p := 4) (by norm_num))
  have hpm : Integrable (fun ω => (a ω + b ω) ^ 4 + (a ω - b ω) ^ 4) P := hpp.add hmp
  have hsum : Integrable (fun ω => a ω ^ 4 + b ω ^ 4) P := hap.add hbp
  calc
    _ = ∫ ω, (((a ω + b ω) ^ 4 + (a ω - b ω) ^ 4) -
        2 * (a ω ^ 4 + b ω ^ 4)) / 12 ∂P := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun _ => by ring)
    _ = _ := by
      rw [integral_div, integral_sub hpm (hsum.const_mul 2),
        integral_add hpp hmp, integral_const_mul, integral_add hap hbp,
        fourth_of_gaussian ha ha₀, fourth_of_gaussian hb hb₀,
        fourth_of_gaussian hp hp₀, fourth_of_gaussian hm hm₀, hplus, hminus]
      ring

section LinearForms

variable {E : Type*} [AddCommGroup E] [Module ℝ E] (X : E →ₗ[ℝ] Ω → ℝ)

private noncomputable def moment (P : Measure Ω) (x y : E) : ℝ :=
  ∫ ω, X x ω * X y ω ∂P

private theorem moment_comm (x y : E) : moment X P x y = moment X P y x := by
  unfold moment
  simp only [mul_comm]

private theorem moment_add (hg : ∀ x, HasGaussianLaw (X x) P) (x y z : E) :
    moment X P x (y + z) = moment X P x y + moment X P x z := by
  unfold moment
  simp only [map_add, Pi.add_apply, mul_add]
  exact integral_add (mul_integrable (hg x).memLp_two (hg y).memLp_two)
    (mul_integrable (hg x).memLp_two (hg z).memLp_two)

private theorem moment_sub (hg : ∀ x, HasGaussianLaw (X x) P) (x y z : E) :
    moment X P x (y - z) = moment X P x y - moment X P x z := by
  unfold moment
  simp only [map_sub, Pi.sub_apply, mul_sub]
  exact integral_sub (mul_integrable (hg x).memLp_two (hg y).memLp_two)
    (mul_integrable (hg x).memLp_two (hg z).memLp_two)

private theorem pair_square_forms (hg : ∀ x, HasGaussianLaw (X x) P)
    (hc : ∀ x, ∫ ω, X x ω ∂P = 0) (x y : E) :
    (∫ ω, X x ω ^ 2 * X y ω ^ 2 ∂P) =
      moment X P x x * moment X P y y + 2 * moment X P x y ^ 2 := by
  simp only [moment, ← pow_two]
  exact pair_square (hg x) (hg y) (by simpa only [map_add, Pi.add_def] using hg (x+y))
    (by simpa only [map_sub, Pi.sub_def] using hg (x-y)) (hc x) (hc y)

private theorem split_square {A b c : Ω → ℝ} (hA : MemLp A 2 P)
    (hb : MemLp b 4 P) (hc : MemLp c 4 P) :
    (∫ ω, A ω * (b ω + c ω) ^ 2 ∂P) - (∫ ω, A ω * (b ω - c ω) ^ 2 ∂P) =
      4 * (∫ ω, A ω * (b ω * c ω) ∂P) := by
  have hp : Integrable (fun ω => A ω * (b ω + c ω) ^ 2) P := by
    simpa only [pow_two, Pi.add_apply] using mul_integrable hA (mul_two (hb.add hc) (hb.add hc))
  have hm : Integrable (fun ω => A ω * (b ω - c ω) ^ 2) P := by
    simpa only [pow_two, Pi.sub_apply] using mul_integrable hA (mul_two (hb.sub hc) (hb.sub hc))
  rw [← integral_sub hp hm, ← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun _ => by ring)

private theorem square_mul_forms (hg : ∀ x, HasGaussianLaw (X x) P)
    (hc : ∀ x, ∫ ω, X x ω ∂P = 0) (x y z : E) :
    (∫ ω, X x ω ^ 2 * (X y ω * X z ω) ∂P) =
      moment X P x x * moment X P y z + 2 * moment X P x y * moment X P x z := by
  have h4 (u : E) : MemLp (X u) 4 P := (hg u).memLp (by norm_num)
  have hx : MemLp (fun ω => X x ω ^ 2) 2 P := by
    simpa only [pow_two] using mul_two (h4 x) (h4 x)
  have h := split_square hx (h4 y) (h4 z)
  simp_rw [← Pi.add_apply, ← Pi.sub_apply, ← map_add, ← map_sub] at h
  rw [pair_square_forms X hg hc, pair_square_forms X hg hc] at h
  simp only [moment_add X hg, moment_sub X hg] at h
  rw [moment_comm X (P := P) (y+z) y, moment_comm X (P := P) (y+z) z,
    moment_comm X (P := P) (y-z) y, moment_comm X (P := P) (y-z) z] at h
  simp only [moment_add X hg, moment_sub X hg] at h
  rw [moment_comm X (P := P) z y] at h
  linear_combination -h / 4

/-- Fourth mixed moment of four jointly centred real Gaussian linear forms. -/
private theorem integral_four_linear_forms (hg : ∀ x, HasGaussianLaw (X x) P)
    (hc : ∀ x, ∫ ω, X x ω ∂P = 0) (x y z w : E) :
    (∫ ω, (X x ω * X y ω) * (X z ω * X w ω) ∂P) =
      (∫ ω, X x ω * X y ω ∂P) * (∫ ω, X z ω * X w ω ∂P) +
      (∫ ω, X x ω * X z ω ∂P) * (∫ ω, X y ω * X w ω ∂P) +
      (∫ ω, X x ω * X w ω ∂P) * (∫ ω, X y ω * X z ω ∂P) := by
  have h4 (u : E) : MemLp (X u) 4 P := (hg u).memLp (by norm_num)
  have h := split_square (mul_two (h4 z) (h4 w)) (h4 x) (h4 y)
  simp_rw [← Pi.add_apply, ← Pi.sub_apply, ← map_add, ← map_sub] at h
  have hs (u : E) :
      (∫ ω, (X z ω * X w ω) * X u ω ^ 2 ∂P) =
        moment X P u u * moment X P z w + 2 * moment X P u z * moment X P u w := by
    simpa only [mul_comm (X u _ ^ 2)] using square_mul_forms X hg hc u z w
  rw [hs, hs] at h
  simp only [moment_add X hg, moment_sub X hg] at h
  rw [moment_comm X (P := P) (x+y) x, moment_comm X (P := P) (x+y) y, moment_comm X (P := P) (x-y) x,
    moment_comm X (P := P) (x-y) y, moment_comm X (P := P) (x+y) z, moment_comm X (P := P) (x+y) w,
    moment_comm X (P := P) (x-y) z, moment_comm X (P := P) (x-y) w] at h
  simp only [moment_add X hg, moment_sub X hg] at h
  rw [moment_comm X (P := P) y x, moment_comm X (P := P) z x, moment_comm X (P := P) z y,
    moment_comm X (P := P) w x, moment_comm X (P := P) w y] at h
  simp only [mul_comm (X z _ * X w _) (X x _ * X y _)] at h
  change _ = moment X P x y * moment X P z w + moment X P x z * moment X P y w +
    moment X P x w * moment X P y z
  linear_combination -h / 4

end LinearForms

private theorem real_process_linear_forms {T : Type*} {Y : T → Ω → ℝ}
    (hY : IsGaussianProcess Y P) :
    ∀ q : T →₀ ℝ, HasGaussianLaw (Finsupp.linearCombination ℝ Y q) P := by
  classical
  intro q
  let L : (q.support → ℝ) →L[ℝ] ℝ :=
    { toFun := fun f => ∑ i : q.support, q i * f i
      map_add' := by intro f g; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c f
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring }
  have hL := (hY.hasGaussianLaw q.support).map_fun L
  convert hL using 1
  funext ω
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, L, Finset.restrict_def,
    ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact (Finset.sum_attach q.support (fun i => q i * Y i ω)).symm

/-- Isserlis's fourth-moment formula for four members of a centred real Gaussian process.
The indices may coincide. -/
private theorem integral_four_process {T : Type*} {Y : T → Ω → ℝ} (hY : IsGaussianProcess Y P)
    (h0 : ∀ i, ∫ ω, Y i ω ∂P = 0) (i j k l : T) :
    (∫ ω, (Y i ω * Y j ω) * (Y k ω * Y l ω) ∂P) =
      (∫ ω, Y i ω * Y j ω ∂P) * (∫ ω, Y k ω * Y l ω ∂P) +
      (∫ ω, Y i ω * Y k ω ∂P) * (∫ ω, Y j ω * Y l ω ∂P) +
      (∫ ω, Y i ω * Y l ω ∂P) * (∫ ω, Y j ω * Y k ω ∂P) := by
  classical
  let X := Finsupp.linearCombination ℝ Y
  have hc (q : T →₀ ℝ) : ∫ ω, X q ω ∂P = 0 := by
    simp only [X, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [integral_finsetSum _ (fun t _ => (hY.hasGaussianLaw_eval t).integrable.const_mul _)]
    simp only [integral_const_mul, h0, mul_zero, Finset.sum_const_zero]
  simpa only [X, Finsupp.linearCombination_single, one_smul] using
    integral_four_linear_forms X (real_process_linear_forms hY) hc
      (Finsupp.single i 1) (Finsupp.single j 1) (Finsupp.single k 1) (Finsupp.single l 1)

private def component {T : Type*} (Z : T → Ω → ℂ) (i : T) (b : Bool) (ω : Ω) : ℝ :=
  if b then (Z i ω).re else (Z i ω).im

private noncomputable def componentFactor (b : Bool) : ℂ :=
  if b then 1 else Complex.I

omit [MeasurableSpace Ω] in
private theorem component_sum {T : Type*} (Z : T → Ω → ℂ) (i : T) (ω : Ω) :
    (∑ b : Bool, (component Z i b ω : ℂ) * componentFactor b) = Z i ω := by
  simpa only [Fintype.sum_bool, component, componentFactor, ite_true, Bool.false_eq_true, ite_false, mul_one]
    using Complex.re_add_im (Z i ω)

/-- The complex bilinear Wick pairing, obtained by complexifying the real identity. -/
public theorem integral_four_complex_process {T : Type*} {Z : T → Ω → ℂ}
    (hZ : IsGaussianProcess (fun (u : T × Bool) ω =>
      if u.2 then (Z u.1 ω).re else (Z u.1 ω).im) P)
    (h0 : ∀ i, ∫ ω, Z i ω ∂P = 0) (i j k l : T) :
    (∫ ω, (Z i ω * Z j ω) * (Z k ω * Z l ω) ∂P) =
      (∫ ω, Z i ω * Z j ω ∂P) * (∫ ω, Z k ω * Z l ω ∂P) +
      (∫ ω, Z i ω * Z k ω ∂P) * (∫ ω, Z j ω * Z l ω ∂P) +
      (∫ ω, Z i ω * Z l ω ∂P) * (∫ ω, Z j ω * Z k ω ∂P) := by
  let Y := fun (u : T × Bool) => component Z u.1 u.2
  have hY : IsGaussianProcess Y P := hZ
  let : IsProbabilityMeasure P := hY.isProbabilityMeasure
  have h4 (u : T × Bool) : MemLp (Y u) 4 P := (hY.hasGaussianLaw_eval u).memLp (by norm_num)
  let A (i : T) (b : Bool) (ω : Ω) := (Y (i,b) ω : ℂ) * componentFactor b
  have hA (i : T) (b : Bool) : MemLp (A i b) 4 P := (h4 (i,b)).ofReal.mul_const _
  have hZLp (i : T) : MemLp (Z i) 4 P := by
    have h := (hA i false).add (hA i true)
    convert h using 1
    funext ω
    simpa only [Fintype.sum_bool, A, Y, Pi.add_apply, add_comm] using (component_sum Z i ω).symm
  have hmean (u : T × Bool) : ∫ ω, Y u ω ∂P = 0 := by
    obtain ⟨q, b⟩ := u
    cases b with
    | false =>
      change (∫ ω, Complex.imCLM (Z q ω) ∂P) = 0
      rw [Complex.imCLM.integral_comp_comm ((hZLp q).integrable (by norm_num)), h0]
      rfl
    | true =>
      change (∫ ω, Complex.reCLM (Z q ω) ∂P) = 0
      rw [Complex.reCLM.integral_comp_comm ((hZLp q).integrable (by norm_num)), h0]
      rfl
  let C (i j : T) (b c : Bool) := Complex.ofReal (∫ ω, Y (i,b) ω * Y (j,c) ω ∂P)
  have he (i j : T) :
      (∫ ω, Z i ω * Z j ω ∂P) =
        ∑ b : Bool, ∑ c : Bool, C i j b c * (componentFactor b * componentFactor c) := by
    calc
      _ = ∫ ω, ∑ b : Bool, ∑ c : Bool, A i b ω * A j c ω ∂P := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun ω => by
          simp only [← Finset.mul_sum, ← Finset.sum_mul, A, Y, component_sum]
      _ = _ := by
        have hI (b c : Bool) : Integrable (fun ω => A i b ω * A j c ω) P :=
          ((hA i b).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)).integrable_mul
            ((hA j c).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4))
        rw [integral_finsetSum _ (fun b _ => integrable_finsetSum _ (fun c _ => hI b c))]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [integral_finsetSum _ (fun c _ => hI b c)]
        refine Finset.sum_congr rfl fun c _ => ?_
        change (∫ ω, (↑(Y (i,b) ω) * componentFactor b) *
          (↑(Y (j,c) ω) * componentFactor c) ∂P) = _
        simp_rw [mul_mul_mul_comm, ← Complex.ofReal_mul]
        rw [integral_mul_const, integral_complex_ofReal]
  have hpair (i j : T) (b c : Bool) : MemLp (fun ω => A i b ω * A j c ω) 2 P := by
    let : ENNReal.HolderTriple 4 4 2 := by
      have h : Real.HolderTriple 4 4 2 := ⟨by norm_num, by norm_num, by norm_num⟩
      simpa only [ENNReal.ofReal_ofNat] using h.ennrealOfReal
    exact (hA i b).fun_mul (hA j c)
  have hI (b c d e : Bool) : Integrable
      (fun ω => (A i b ω * A j c ω) * (A k d ω * A l e ω)) P :=
    (hpair i j b c).integrable_mul (hpair k l d e)
  calc
    _ = ∫ ω, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool, ∑ e : Bool,
        (A i b ω * A j c ω) * (A k d ω * A l e ω) ∂P := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun ω => by
        simp only [← Finset.mul_sum, ← Finset.sum_mul, A, Y, component_sum]
    _ = ∑ b : Bool, ∑ c : Bool, ∑ d : Bool, ∑ e : Bool,
        (C i j b c * C k l d e + C i k b d * C j l c e + C i l b e * C j k c d) *
          ((componentFactor b * componentFactor c) * (componentFactor d * componentFactor e)) := by
      rw [integral_finsetSum _ (fun b _ => integrable_finsetSum _ (fun c _ =>
        integrable_finsetSum _ (fun d _ => integrable_finsetSum _ (fun e _ => hI b c d e))))]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [integral_finsetSum _ (fun c _ => integrable_finsetSum _ (fun d _ =>
        integrable_finsetSum _ (fun e _ => hI b c d e)))]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [integral_finsetSum _ (fun d _ => integrable_finsetSum _ (fun e _ => hI b c d e))]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [integral_finsetSum _ (fun e _ => hI b c d e)]
      refine Finset.sum_congr rfl fun e _ => ?_
      have h := integral_four_process hY hmean (i,b) (j,c) (k,d) (l,e)
      dsimp only [A]
      simp_rw [mul_mul_mul_comm, ← Complex.ofReal_mul]
      rw [integral_mul_const, integral_complex_ofReal, h]
      simp only [Complex.ofReal_add, Complex.ofReal_mul, C]
    _ = _ := by
      rw [he i j, he k l, he i k, he j l, he i l, he j k]
      simp only [Fintype.sum_bool]
      ring

end KPZ.Skew
