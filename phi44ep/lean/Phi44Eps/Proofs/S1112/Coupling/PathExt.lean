module

public import Phi44Eps.Proofs.S1112.Coupling.Picard
public import Phi44Eps.Defs.Core.Running
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The iterates as functions of countably many values of the noise

Paper `paper/phi44eps.tex`, line 4008: the law of the solution is determined by the law of the noise. The noise has continuous paths in the length `ℓ ≥ 1`, so it is a measurable function of its values at the dyadic lengths
(`ext_smp`, `jm_ext`), and an iterate at one sample point depends on the path of the noise at this point only (`iter_congr`).
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.ObsCoupling

/-- The index of a sample: the level, the number of the dyadic length, and the site. -/
abbrev Idx : Type := ℕ × ℕ × Site

/-- The dyadic lengths `≥ 1`. -/
@[expose] noncomputable def gr (n k : ℕ) : ℝ := max 1 ((k : ℝ) / 2 ^ n)

/-- The samples of a path. -/
@[expose] noncomputable def smp (X : ℝ → Field) (i : Idx) : ℝ := X (gr i.1 i.2.1) i.2.2

/-- The path of given samples. -/
@[expose] noncomputable def ext (z : Idx → ℝ) (l : ℝ) (x : Site) : ℝ := limUnder atTop fun n : ℕ => z (n, ⌈l * 2 ^ n⌉₊, x)

theorem ext_smp {X : ℝ → Field} (hX : ∀ x, ContinuousOn (fun l => X l x) (Ici 1)) {l : ℝ} (hl : 1 ≤ l) (x : Site) : ext (smp X) l x = X l x := by
  have h2 (n : ℕ) : (0 : ℝ) < 2 ^ n := by positivity
  have h3 (n : ℕ) : l ≤ (⌈l * 2 ^ n⌉₊ : ℝ) / 2 ^ n := by
    rw [le_div_iff₀ (h2 n)]
    exact Nat.le_ceil _
  have h4 (n : ℕ) : (⌈l * 2 ^ n⌉₊ : ℝ) / 2 ^ n ≤ l + (1 / 2) ^ n := by
    rw [div_le_iff₀ (h2 n), add_mul, ← mul_pow]
    norm_num
    exact (Nat.ceil_lt_add_one (by positivity)).le
  have e (n : ℕ) : gr n ⌈l * 2 ^ n⌉₊ = (⌈l * 2 ^ n⌉₊ : ℝ) / 2 ^ n := max_eq_right (hl.trans (h3 n))
  have h5 : Tendsto (fun n : ℕ => l + (1 / 2 : ℝ) ^ n) atTop (𝓝 l) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).const_add l
  have h6 : Tendsto (fun n : ℕ => gr n ⌈l * 2 ^ n⌉₊) atTop (𝓝[Ici 1] l) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun n => le_max_left _ _⟩
    simp only [e]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h5 h3 h4
  exact (((hX x) l hl).tendsto.comp h6).limUnder_eq

theorem measurable_eval_idx : Measurable fun p : (Idx → ℝ) × Idx => p.1 p.2 := measurable_from_prod_countable_left fun i => measurable_pi_apply i

/-- The extension is jointly measurable. -/
theorem jm_ext {Ω : Type*} [MeasurableSpace Ω] {S : Ω → Idx → ℝ} (hS : Measurable S) : JM fun l ω x => ext (S ω) l x := by
  refine (MeasureTheory.StronglyMeasurable.limUnder fun n => Measurable.stronglyMeasurable ?_).measurable
  have h1 : Measurable fun p : (ℝ × Ω) × Site => ⌈p.1.1 * 2 ^ n⌉₊ := Nat.measurable_ceil.comp (measurable_fst.fst.mul_const _)
  have h2 : Measurable fun p : (ℝ × Ω) × Site => (S p.1.2, ((n, ⌈p.1.1 * 2 ^ n⌉₊, p.2) : Idx)) := (hS.comp measurable_fst.snd).prodMk (measurable_const.prodMk (h1.prodMk measurable_snd))
  have h3 := measurable_eval_idx.comp h2
  simp only [Function.comp_def] at h3
  exact h3

/-- The step at one sample point depends on the paths at this point only. -/
theorem step_congr {Ω Ω' E : Type*} {β : ℝ} {B : ℝ → (E → ℝ) → E → ℝ} {N X : ℝ → Ω → E → ℝ} {N' X' : ℝ → Ω' → E → ℝ} {ω : Ω} {ω' : Ω'} (h : ∀ l, 1 ≤ l → N l ω = N' l ω') (h' : ∀ l, 1 ≤ l → X l ω = X' l ω')
    {l : ℝ} (hl : 1 ≤ l) : step β B N X l ω = step β B N' X' l ω' := by
  funext x
  rw [step, step, h l hl]
  congr 1
  refine integral_congr_ae (.of_forall fun s => ?_)
  dsimp only
  by_cases hs : l < s
  · rw [h' s (hl.trans hs.le)]
  · simp [wt, hs]

theorem iter_congr {Ω Ω' E : Type*} {β : ℝ} {B : ℝ → (E → ℝ) → E → ℝ} {N : ℝ → Ω → E → ℝ} {N' : ℝ → Ω' → E → ℝ} {ω : Ω} {ω' : Ω'} (h : ∀ l, 1 ≤ l → N l ω = N' l ω') (n : ℕ) :
    ∀ l, 1 ≤ l → iter β B N n l ω = iter β B N' n l ω' := by
  induction n with
  | zero => exact fun l _ => rfl
  | succ n ih => exact fun l hl => step_congr h ih hl

end Phi44Eps.Proofs.ObsCoupling
