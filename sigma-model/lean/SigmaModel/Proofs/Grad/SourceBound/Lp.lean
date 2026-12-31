module

public import SigmaModel.Defs.Euclid.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.MeasureTheory.Function.LpSeminorm.Prod

/-!
Lp estimates for the sums and products in the source bound, P2:L3148–3167.
-/

public section

namespace SigmaModel.GradSourceBound

open MeasureTheory Finset
open scoped NNReal ENNReal

variable {Ω E F : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedAddCommGroup F]

structure LpBound (μ : Measure Ω) (r : ℝ≥0) (f : Ω → E) (C : ℝ) : Prop where
  mem : MemLp f (r : ℝ≥0∞) μ
  upper : euclidLp μ r f ≤ C

namespace LpBound

variable {r : ℝ≥0} {f : Ω → E} {C D : ℝ}

theorem nonneg (h : LpBound μ r f C) : 0 ≤ C := ENNReal.toReal_nonneg.trans h.upper

theorem weaken (h : LpBound μ r f C) (hle : C ≤ D) : LpBound μ r f D :=
  ⟨h.mem, h.upper.trans hle⟩

theorem mono (h : LpBound μ r f C) {g : Ω → F} (hg : AEStronglyMeasurable g μ)
    (hgf : ∀ x, ‖g x‖ ≤ ‖f x‖) : LpBound μ r g C := by
  have hm := h.mem.mono hg (ae_of_all _ hgf)
  exact ⟨hm, ((ENNReal.toReal_le_toReal hm.eLpNorm_ne_top h.mem.eLpNorm_ne_top).mpr
    (eLpNorm_mono hg hgf)).trans h.upper⟩

theorem norm (h : LpBound μ r f C) : LpBound μ r (fun x => ‖f x‖) C :=
  h.mono h.mem.norm.aestronglyMeasurable fun _ => (norm_norm _).le

theorem zero (μ : Measure Ω) (r : ℝ≥0) : LpBound μ r (fun _ : Ω => (0 : E)) 0 :=
  ⟨MemLp.zero, by simp [euclidLp]⟩

theorem add {g : Ω → E} (hr : 1 ≤ r)
    (hf : LpBound μ r f C) (hg : LpBound μ r g D) :
    LpBound μ r (fun x => f x + g x) (C+D) := by
  have hm := hf.mem.add hg.mem
  refine ⟨hm, ?_⟩
  unfold euclidLp
  have h1 := eLpNorm_add_le (μ := μ) (f := f) (g := g)
    (by exact_mod_cast hr : (1 : ℝ≥0∞) ≤ r)
  have hh := (ENNReal.toReal_le_toReal hm.eLpNorm_ne_top
    (ENNReal.add_ne_top.mpr ⟨hf.mem.eLpNorm_ne_top,hg.mem.eLpNorm_ne_top⟩)).mpr h1
  rw [ENNReal.toReal_add hf.mem.eLpNorm_ne_top hg.mem.eLpNorm_ne_top] at hh
  exact hh.trans (add_le_add hf.upper hg.upper)

theorem sum {ι : Type*} (hr : 1 ≤ r) (s : Finset ι) {f : ι → Ω → E} {C : ι → ℝ}
    (h : ∀ i ∈ s, LpBound μ r (f i) (C i)) :
    LpBound μ r (fun x => ∑ i ∈ s, f i x) (∑ i ∈ s, C i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using zero (E := E) μ r
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact add hr (h i (mem_insert_self _ _)) (ih fun j hj => h j (mem_insert_of_mem hj))

theorem smul [NormedSpace ℝ E] (h : LpBound μ r f C) (a : ℝ) :
    LpBound μ r (fun x => a • f x) (|a| * C) := by
  refine ⟨h.mem.const_smul a, ?_⟩
  change (eLpNorm (a • f) (r : ℝ≥0∞) μ).toReal ≤ _
  rw [eLpNorm_const_smul, ENNReal.toReal_mul, ← Real.norm_eq_abs, toReal_enorm]
  exact mul_le_mul_of_nonneg_left h.upper (norm_nonneg _)

theorem clm [NormedSpace ℝ E] [NormedSpace ℝ F] (h : LpBound μ r f C)
    (A : E →L[ℝ] F) : LpBound μ r (fun z => A (f z)) (‖A‖*C) := by
  have h' := h.norm.smul ‖A‖
  rw [abs_of_nonneg (norm_nonneg _)] at h'
  exact h'.mono (A.comp_memLp' h.mem).aestronglyMeasurable fun z => by
    simpa [Real.norm_of_nonneg (mul_nonneg (norm_nonneg A) (norm_nonneg (f z)))]
      using A.le_opNorm (f z)

theorem mono_exp [IsProbabilityMeasure μ] {s : ℝ≥0} (h : LpBound μ s f C)
    (hrs : r ≤ s) : LpBound μ r f C := by
  have hp : (r : ℝ≥0∞) ≤ (s : ℝ≥0∞) := by exact_mod_cast hrs
  have hm := h.mem.mono_exponent hp
  have hh := eLpNorm_le_eLpNorm_of_exponent_le (μ := μ) (f := f) hp
  exact ⟨hm, ((ENNReal.toReal_le_toReal hm.eLpNorm_ne_top h.mem.eLpNorm_ne_top).mpr hh).trans
    h.upper⟩

private theorem holder_double (q : ℝ≥0∞) : ENNReal.HolderTriple (q + q) (q + q) q := ⟨by
  simp only [← two_mul q, ENNReal.mul_inv (Or.inl two_ne_zero)
    (Or.inl (by simp : (2 : ℝ≥0∞) ≠ ∞))]
  rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]⟩

theorem mul {f g : Ω → ℝ} (hf : LpBound μ (r+r) f C) (hg : LpBound μ (r+r) g D) :
    LpBound μ r (fun z => f z * g z) (C*D) := by
  let p : ℝ≥0∞ := r
  let := holder_double p
  have hf' : MemLp f (p+p) μ := by simpa only [p, ENNReal.coe_add] using hf.mem
  have hg' : MemLp g (p+p) μ := by simpa only [p, ENNReal.coe_add] using hg.mem
  have hm : MemLp (fun z => f z * g z) p μ := hf'.mul hg'
  have hh : eLpNorm (fun z => f z * g z) p μ ≤ eLpNorm f (p+p) μ * eLpNorm g (p+p) μ := by
    simpa only [ENNReal.coe_one, one_mul] using
      eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (p := p+p) (q := p+p) (r := p)
        (· * ·) 1 continuous_mul hf'.aestronglyMeasurable hg'.aestronglyMeasurable
        (ae_of_all μ fun z => by simp [norm_mul])
  have he := (ENNReal.toReal_le_toReal hm.eLpNorm_ne_top
    (ENNReal.mul_ne_top hf'.eLpNorm_ne_top hg'.eLpNorm_ne_top)).mpr hh
  rw [ENNReal.toReal_mul] at he
  change _ ≤ euclidLp μ (r+r) f * euclidLp μ (r+r) g at he
  exact ⟨hm, he.trans (mul_le_mul hf.upper hg.upper ENNReal.toReal_nonneg hf.nonneg)⟩

theorem piLp {d : ℕ} {f : Ω → Amb d} (hr : 1 ≤ r) (hf : AEStronglyMeasurable f μ)
    (h : ∀ i : Fin d, LpBound μ r (fun z => f z i) C) :
    LpBound μ r f (d * C) := by
  let v (i : Fin d) (z : Ω) := ‖f z i‖
  have h1 := sum hr Finset.univ (f := v) (C := fun _ => C) fun i _ => (h i).norm
  have h2 (z : Ω) : ‖f z‖ ≤ ‖∑ i, v i z‖ := by
    have he : ∑ i : Fin d, f z i • EuclideanSpace.single i (1 : ℝ) = f z := by
      conv_rhs => rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr (f z)]
      simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
    calc
      ‖f z‖ = ‖∑ i : Fin d, f z i • EuclideanSpace.single i (1 : ℝ)‖ :=
        congrArg (fun u : Amb d => ‖u‖) he.symm
      _ ≤ _ := (norm_sum_le _ _).trans_eq (sum_congr rfl fun i _ => by
        rw [norm_smul]
        have hnorm : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
          change ‖(PiLp.single 2 i (1 : ℝ) : Amb d)‖ = 1
          simp
        rw [hnorm, mul_one])
  exact (h1.mono hf h2).weaken (by simp)

end LpBound
end SigmaModel.GradSourceBound


