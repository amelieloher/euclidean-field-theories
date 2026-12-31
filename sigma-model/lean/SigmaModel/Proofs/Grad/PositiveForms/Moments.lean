module

public import SigmaModel.Proofs.Euclid.Radius.MomentHolder
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Moment inequalities for GradVelocityPositiveForms
P2:L3417–3445. These bounds express Hölder and the triangle inequality
using the real Lp norms of a probability law.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel.GradVelocityPositiveForms

variable {Ω E F : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable [NormedAddCommGroup E] [NormedAddCommGroup F]

theorem lp_nonneg (p : ℝ≥0) (f : Ω → E) : 0 ≤ euclidLp μ p f :=
  ENNReal.toReal_nonneg

theorem lp_bound {p : ℝ≥0} {f : Ω → E} {g : Ω → F} {A : ℝ}
    (hg : MemLp g (p : ℝ≥0∞) μ) (hf : AEStronglyMeasurable f μ)
    (hA : 0 ≤ A) (h : ∀ᵐ z ∂μ, ‖f z‖ ≤ A * ‖g z‖) :
    MemLp f (p : ℝ≥0∞) μ ∧ euclidLp μ p f ≤ A * euclidLp μ p g := by
  have hh := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hf h (p : ℝ≥0∞)
  have ht := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := A)) hg.eLpNorm_ne_top
  have hm : MemLp f (p : ℝ≥0∞) μ := by
    unfold MemLp
    exact lt_of_le_of_lt hh ht.lt_top
  refine ⟨hm, ?_⟩
  simpa only [euclidLp, ENNReal.toReal_mul, ENNReal.toReal_ofReal hA] using
    ENNReal.toReal_mono ht hh

theorem lp_lower [IsProbabilityMeasure μ] {p q : ℝ≥0} {f : Ω → E}
    (hq : MemLp f (q : ℝ≥0∞) μ) (hpq : p ≤ q) : euclidLp μ p f ≤ euclidLp μ q f :=
  ENNReal.toReal_mono hq.eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le (by exact_mod_cast hpq))

theorem lp_const [IsProbabilityMeasure μ] {p : ℝ≥0} (hp : p ≠ 0) (v : E) :
    euclidLp μ p (fun _ => v) = ‖v‖ := by
  change lpNorm (fun _ => v) (p : ℝ≥0∞) μ = _
  rw [lpNorm_const (by exact_mod_cast hp) (IsProbabilityMeasure.ne_zero μ)]
  simp

theorem integral_norm_pow {f : Ω → E} {n : ℕ} (hn : 0 < n)
    (hf : MemLp f (n : ℝ≥0∞) μ) :
    (∫ z, ‖f z‖ ^ n ∂μ) = euclidLp μ (n : ℝ≥0) f ^ n := by
  rw [← euclidLp_nat_power μ (fun z => ‖f z‖) n hn (fun _ => norm_nonneg _) hf.norm]
  unfold euclidLp
  rw [eLpNorm_norm _ hf.aestronglyMeasurable]

theorem integral_rpow_mul_sq {h : Ω → ℝ} {f : Ω → E} (hh : ∀ z, 0 ≤ h z)
    (hH : MemLp h 5 μ) (hf : MemLp f 4 μ) :
    (∫ z, h z ^ (5 / 2 : ℝ) * ‖f z‖ ^ 2 ∂μ) ≤
      euclidLp μ 5 h ^ (5 / 2 : ℝ) * euclidLp μ 4 f ^ 2 := by
  have hH' := hH.norm_rpow_div (ENNReal.ofReal (5 / 2 : ℝ))
  have hf' := hf.norm_rpow_div (ENNReal.ofReal (2 : ℝ))
  have hH'' : MemLp (fun z => h z ^ (5 / 2 : ℝ)) (ENNReal.ofReal 2) μ := by
    rw [← (by norm_num : ENNReal.ofReal 5 = 5),
      ← ENNReal.ofReal_div_of_pos (by norm_num),
      show (5 : ℝ) / (5 / 2 : ℝ) = 2 by norm_num, ENNReal.toReal_ofReal (by norm_num)]
      at hH'
    simpa only [Real.norm_of_nonneg (hh _)] using hH'
  have hf'' : MemLp (fun z => ‖f z‖ ^ 2) (ENNReal.ofReal 2) μ := by
    rw [← (by norm_num : ENNReal.ofReal 4 = 4),
      ← ENNReal.ofReal_div_of_pos (by norm_num),
      show (4 : ℝ) / (2 : ℝ) = 2 by norm_num, ENNReal.toReal_ofReal (by norm_num)] at hf'
    simpa only [Real.rpow_two] using hf'
  have hconj : (2 : ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hbound := integral_mul_le_Lp_mul_Lq_of_nonneg hconj
    (ae_of_all μ fun z => Real.rpow_nonneg (hh z) _) (ae_of_all μ fun _ => sq_nonneg _)
    hH'' hf''
  simp only [Real.rpow_two] at hbound
  have hp (z : Ω) : (h z ^ (5 / 2 : ℝ)) ^ 2 = h z ^ (5 : ℕ) := by
    rw [← Real.rpow_two, ← Real.rpow_mul (hh z)]
    norm_num
  simp_rw [hp, ← pow_mul] at hbound
  norm_num at hbound
  have h5 := (euclidLp_nat_power μ h 5 (by decide) hh (by simpa using hH)).symm
  have h4 := integral_norm_pow (n := 4) (by decide) (by simpa using hf)
  norm_num at h5 h4
  rw [h5, h4] at hbound
  have h51 : (euclidLp μ 5 h ^ (5 : ℕ)) ^ (1 / 2 : ℝ) =
      euclidLp μ 5 h ^ (5 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (lp_nonneg 5 h)]
    norm_num
  rw [h51, ← Real.sqrt_eq_rpow, show euclidLp μ 4 f ^ (4 : ℕ) =
    (euclidLp μ 4 f ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)] at hbound
  exact hbound

/-- An upper bound on a real Lp norm, with the finiteness hypothesis retained. -/
structure MomentBound (μ : Measure Ω) (p : ℝ≥0) (f : Ω → E) (M : ℝ) : Prop where
  mem : MemLp f (p : ℝ≥0∞) μ
  bound : euclidLp μ p f ≤ M

namespace MomentBound

variable {f g : Ω → E} {A B : ℝ} {p q : ℝ≥0}

theorem nonneg (h : MomentBound μ p f A) : 0 ≤ A := (lp_nonneg p f).trans h.bound

theorem mono (h : MomentBound μ p f A) (hAB : A ≤ B) : MomentBound μ p f B :=
  ⟨h.mem, h.bound.trans hAB⟩

theorem lower [IsProbabilityMeasure μ] (h : MomentBound μ q f A) (hpq : p ≤ q) :
    MomentBound μ p f A :=
  ⟨h.mem.mono_exponent (by exact_mod_cast hpq), (lp_lower h.mem hpq).trans h.bound⟩

theorem congr (h : MomentBound μ p f A) (he : g =ᵐ[μ] f) : MomentBound μ p g A := by
  refine ⟨(memLp_congr_ae he).2 h.mem, ?_⟩
  rw [euclidLp, eLpNorm_congr_ae he]
  exact h.bound

theorem add (hf : MomentBound μ p f A) (hg : MomentBound μ p g B) (hp : 1 ≤ p) :
    MomentBound μ p (fun z => f z + g z) (A + B) :=
  ⟨hf.mem.add hg.mem, (lpNorm_add_le hf.mem (by exact_mod_cast hp)).trans
    (add_le_add hf.bound hg.bound)⟩

theorem sub (hf : MomentBound μ p f A) (hg : MomentBound μ p g B) (hp : 1 ≤ p) :
    MomentBound μ p (fun z => f z - g z) (A + B) :=
  ⟨hf.mem.sub hg.mem, (lpNorm_sub_le hf.mem (by exact_mod_cast hp)).trans
    (add_le_add hf.bound hg.bound)⟩

theorem const [IsProbabilityMeasure μ] (p : ℝ≥0) (hp : p ≠ 0) (v : E) :
    MomentBound μ p (fun _ => v) ‖v‖ := ⟨memLp_const _, (lp_const hp _).le⟩

theorem scaled {g : Ω → F} {K : ℝ} (hf : MomentBound μ p f A)
    (hg : AEStronglyMeasurable g μ) (hK : 0 ≤ K) (h : ∀ z, ‖g z‖ ≤ K * ‖f z‖) :
    MomentBound μ p g (K * A) := by
  obtain ⟨h₁, h₂⟩ := lp_bound hf.mem hg hK (ae_of_all μ h)
  exact ⟨h₁, h₂.trans (mul_le_mul_of_nonneg_left hf.bound hK)⟩

theorem apply_map {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] (h : MomentBound μ p f A) (T : E →L[𝕜] F) :
    MomentBound μ p (fun z => T (f z)) (‖T‖ * A) :=
  h.scaled (T.continuous.comp_aestronglyMeasurable h.mem.aestronglyMeasurable)
    (norm_nonneg _) (fun _ => T.le_opNorm _)

theorem dominated {g : Ω → F} (hf : MomentBound μ p f A)
    (hg : AEStronglyMeasurable g μ) (h : ∀ z, ‖g z‖ ≤ ‖f z‖) : MomentBound μ p g A :=
  (hf.scaled hg zero_le_one (by simpa using h)).mono (by rw [one_mul])

theorem product {g : Ω → F} (hf : MomentBound μ 4 f A) (hg : MomentBound μ 4 g B) :
    MomentBound μ 2 (fun z => ‖f z‖ * ‖g z‖) (A * B) := by
  let : ENNReal.HolderTriple 4 4 2 := by
    constructor
    rw [← (by norm_num : ENNReal.ofReal 4 = 4), ← (by norm_num : ENNReal.ofReal 2 = 2),
      ← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_inv_of_pos (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hf' : MemLp (fun z => ‖f z‖) (4 : ℝ≥0∞) μ := hf.mem.norm
  have hg' : MemLp (fun z => ‖g z‖) (4 : ℝ≥0∞) μ := hg.mem.norm
  have hm : MemLp (fun z => ‖f z‖ * ‖g z‖) 2 μ := hf'.mul hg'
  have hh := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (p := 4) (q := 4) (r := 2)
    (fun (x y : ℝ) => x * y) 1 (by fun_prop) hf.mem.norm.aestronglyMeasurable
    hg.mem.norm.aestronglyMeasurable (by simp [norm_mul])
  refine ⟨hm, ?_⟩
  have ht := ENNReal.mul_ne_top hf.mem.eLpNorm_ne_top hg.mem.eLpNorm_ne_top
  have h := ENNReal.toReal_mono ht (by
    simpa only [ENNReal.coe_one, one_mul, eLpNorm_norm _ hf.mem.aestronglyMeasurable,
      eLpNorm_norm _ hg.mem.aestronglyMeasurable] using hh :
      eLpNorm (fun z => ‖f z‖ * ‖g z‖) 2 μ ≤ eLpNorm f 4 μ * eLpNorm g 4 μ)
  rw [ENNReal.toReal_mul] at h
  exact h.trans (mul_le_mul hf.bound hg.bound (lp_nonneg _ _) hf.nonneg)

theorem norm (hf : MomentBound μ p f A) : MomentBound μ p (fun z => ‖f z‖) A := by
  refine ⟨hf.mem.norm, ?_⟩
  unfold euclidLp
  rw [eLpNorm_norm _ hf.mem.aestronglyMeasurable]
  exact hf.bound

theorem mul_const {f : Ω → ℝ} (hf : MomentBound μ p f A) {c : ℝ} (hc : 0 ≤ c) :
    MomentBound μ p (fun z => c * f z) (c * A) :=
  hf.scaled (aestronglyMeasurable_const.mul hf.mem.aestronglyMeasurable) hc
    (by simp [abs_of_nonneg hc])

theorem sum {ι : Type*} {s : Finset ι} {f : ι → Ω → E} {A : ι → ℝ}
    (h : ∀ i ∈ s, MomentBound μ p (f i) (A i)) (hp : 1 ≤ p) :
    MomentBound μ p (fun z => ∑ i ∈ s, f i z) (∑ i ∈ s, A i) := by
  have hm : ∀ i ∈ s, MemLp (f i) (p : ℝ≥0∞) μ := fun i hi => (h i hi).mem
  have he : (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, f i := by
    funext z
    simp [Finset.sum_apply]
  rw [he]
  refine ⟨he ▸ memLp_finsetSum _ hm, (lpNorm_sum_le hm (by exact_mod_cast hp)).trans ?_⟩
  exact Finset.sum_le_sum fun i hi => (h i hi).bound

end MomentBound

end SigmaModel.GradVelocityPositiveForms

