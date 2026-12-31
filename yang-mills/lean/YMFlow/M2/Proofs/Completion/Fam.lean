module

public import YMFlow.M2.Proofs.Completion.Term
public import YMFlow.M1.Defs.GaussStep
public import YMFlow.M1.Defs.Common
public import YMFlow.M1.Defs.Family
public import YMFlow.Defs.Field
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import YMFlow.Defs.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import YMFlow.Defs.LocalTerms
public import YMFlow.M1.Defs.Nodes
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.Normed.Group.InfiniteSum
import YMFlow.Lib.OneStep.OneStep01

/-!
# The raw family of l.completion

`rawFam 𝓕 X = Σ_{ps} t_ps`, the sum of the terms (06:436) of the tuples `ps` of plaquettes with `(ps 0)`
at the corner `0` whose loops have exactly the links `X` (a finite sum: `tuples X`). The formal sum
`Σ_x Σ_X rawFam 𝓕 X ∘ θ_x` is the `W₀` of 06:434. Here: dependence, smoothness, gauge invariance, the
bound of `cNorm` by the terms, and linearity in `𝓕`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.Completion

open YMFlow
open scoped ENNReal NNReal ContDiff

variable {N l : ℕ} [NeZero l]

/-- The tuples of plaquettes, the first with the corner `0`, whose loops have exactly the links `X`. -/
def tuples (X : Finset (Link ℤ)) : Finset (Fin l → Plaq ℤ) :=
  (Fintype.piFinset fun _ => plaqAround X).filter fun ps => (ps 0).1 = 0 ∧ termLinks ps = X

omit [NeZero l] in
theorem plaq_mem_plaqAround (ps : Fin l → Plaq ℤ) (i : Fin l) : ps i ∈ plaqAround (termLinks ps) :=
  mem_plaqAround_of ⟨0, mem_termLinks (plaq_links_mem (ps i) 0)⟩

theorem mem_tuples {X : Finset (Link ℤ)} {ps : Fin l → Plaq ℤ} :
    ps ∈ tuples X ↔ (ps 0).1 = 0 ∧ termLinks ps = X := by
  unfold tuples
  rw [Finset.mem_filter, Fintype.mem_piFinset]
  constructor
  · exact fun h => h.2
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => ?_, h1, h2⟩
    rw [← h2]
    exact plaq_mem_plaqAround ps i

/-- The family `X ↦ Σ_{ps ∈ tuples X} t_ps`. -/
def rawFam (𝓕 : PForm N l) (X : Finset (Link ℤ)) (U : Field ℤ (SU N)) : ℝ :=
  ∑ ps ∈ tuples X, term 𝓕 ps U

theorem rawFam_dep (𝓕 : PForm N l) (X : Finset (Link ℤ)) :
    DependsOn (rawFam 𝓕 X) (X : Set (Link ℤ)) := by
  intro U U' h
  refine Finset.sum_congr rfl fun ps hps => ?_
  have h2 := (mem_tuples.1 hps).2
  exact term_dep 𝓕 ps U U' (fun e he => h e (by rw [← h2]; exact he))

theorem chart_rawFam (𝓕 : PForm N l) (X : Finset (Link ℤ)) (U : Field ℤ (SU N)) :
    chart (rawFam 𝓕 X) X U = fun a => ∑ ps ∈ tuples X, chart (term 𝓕 ps) X U a := by
  funext a
  rfl

theorem rawFam_smooth (𝓕 : PForm N l) (X : Finset (Link ℤ)) :
    IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) (rawFam 𝓕 X) X := by
  intro U
  rw [chart_rawFam]
  exact ContDiffAt.sum fun ps _ => term_smooth 𝓕 ps X U

theorem rawFam_gauge (𝓕 : PForm N l) (h𝓕 : 𝓕.ConjInv) (X : Finset (Link ℤ)) :
    GaugeInv (rawFam 𝓕 X) := by
  intro g U
  exact Finset.sum_congr rfl fun ps _ => term_gauge 𝓕 h𝓕 ps g U

theorem rawFam_eq_one_mul (𝓕 : PForm N l) (X : Finset (Link ℤ)) :
    rawFam 𝓕 X = fun V => 1 * ∑ ps ∈ tuples X, term 𝓕 ps V := by
  funext V
  rw [one_mul]
  rfl

theorem cNorm_rawFam_le (𝓕 : PForm N l) (X : Finset (Link ℤ)) (j : ℕ) :
    cNorm (rawFam 𝓕 X) X j ≤ ∑ ps ∈ tuples X, cNorm (term 𝓕 ps) X j := by
  refine Lib.OneStep.cNorm_le_of_forall _ _ _ _ fun U i hi => ?_
  rw [rawFam_eq_one_mul]
  refine (Lib.OneStep.derivX_avg_le (tuples X) (fun ps => term 𝓕 ps) 1 X U i
    (fun ps _ => (contDiff_chart_term 𝓕 ps X U).contDiffAt.of_le (by exact_mod_cast le_top))).trans ?_
  simp only [nnnorm_one, ENNReal.coe_one, one_mul]
  exact Finset.sum_le_sum fun ps _ => Lib.OneStep.le_cNorm _ _ U hi

/-! ## Linearity -/

omit [NeZero l] in
theorem term_add (𝓕 𝓖 : PForm N l) (ps : Fin l → Plaq ℤ) (U : Field ℤ (SU N)) :
    term (𝓕 + 𝓖) ps U = term 𝓕 ps U + term 𝓖 ps U := by
  simp only [term, termM, Pi.add_apply, smul_add, add_apply]

omit [NeZero l] in
theorem term_smul (r : ℝ) (𝓕 : PForm N l) (ps : Fin l → Plaq ℤ) (U : Field ℤ (SU N)) :
    term (r • 𝓕) ps U = r * term 𝓕 ps U := by
  simp only [term, termM, Pi.smul_apply, smul_comm _ r, smul_apply, smul_eq_mul]

/-- `𝓕 ↦ rawFam 𝓕`, a linear map. -/
def rawFamL : PForm N l →ₗ[ℝ] (Finset (Link ℤ) → Field ℤ (SU N) → ℝ) where
  toFun := rawFam
  map_add' 𝓕 𝓖 := by
    funext X U
    simp only [rawFam, term_add, Finset.sum_add_distrib, Pi.add_apply]
  map_smul' r 𝓕 := by
    funext X U
    simp only [rawFam, term_smul, ← Finset.mul_sum, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]

/-- `a ↦ normalizeFamily a` (M1), a linear map. -/
def normL : (Finset (Link ℤ) → Field ℤ (SU N) → ℝ) →ₗ[ℝ] (Finset (Link ℤ) → Field ℤ (SU N) → ℝ) where
  toFun := normalizeFamily
  map_add' a b := by
    funext Y U
    simp only [normalizeFamily, Pi.add_apply, ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    ring
  map_smul' r a := by
    funext Y U
    simp only [normalizeFamily, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    ring

end YMFlow.M2.Proofs.Completion
