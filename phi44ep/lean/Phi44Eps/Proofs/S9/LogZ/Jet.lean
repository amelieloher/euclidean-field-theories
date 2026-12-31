module

public import Phi44Eps.Statements.S9.Forms
import Phi44Eps.Proofs.Foundations.LogLaplace.Reindex
public import Phi44Eps.Proofs.S5.GrowingSource.LocalFunctions
import Phi44Eps.Proofs.S5.GrowingSource.Main
import Phi44Eps.Proofs.S5.Sources.Main
import Phi44Eps.Proofs.S7.FiniteFlow.Entry
import Phi44Eps.Proofs.S9.LogZ.Cumulants
import Phi44Eps.Proofs.S9.LogZ.Tilt

/-!
# `log Z_R` as a local function of the source

Paper `paper/phi44eps.tex`, lines 201–206, 2799 and 3135. A joint cumulant is symmetric and linear in each entry. A source of finite support is a weight (`sourceWeight`), so the derivative of a cumulant in the
source is the cumulant with one more entry (`hasDerivAt_jointCumulant_tilted`). The sources `ψ_L h` have a common bound and are equal to `h` at every site for large `L`, so (e.src.truncate) is the continuity in the
source (`sourceContinuous`).
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace LogZ

open GrowingSource

theorem isLocal_fieldPairing {q : Field} (hq : q.support.Finite) : IsLocal (fieldPairing q) :=
  fieldPairing_eq_support hq ▸ isLocal_linearSum _ _

/-- A joint cumulant as a function of the direction with the index `i`. -/
private theorem logZDeriv_update (μ : Measure Field) {l : ℕ} (q : Fin l → Field) (i : Fin l) (r : Field) :
    logZDeriv μ (Function.update q i r) = jointCumulant μ fun o : Option {j // j ≠ i} => o.elim (fieldPairing r) fun j => fieldPairing (q j) := by
  rw [logZDeriv, ← LogLaplace.jointCumulant_equiv μ (Equiv.optionSubtypeNe i)]
  congr 1
  funext o φ
  rcases o with _ | j
  · simp
  · simp [j.2]

/-- Joint cumulants are linear in every direction. -/
private theorem logZDeriv_linear {μ : Measure Field} (hμ : HasExpMoments μ) {l : ℕ} {q : Fin l → Field} (hq : ∀ i, (q i).support.Finite) (i : Fin l)
    {u v : Field} (a b : ℝ) (hu : u.support.Finite) (hv : v.support.Finite) :
    logZDeriv μ (Function.update q i (a • u + b • v)) = a * logZDeriv μ (Function.update q i u) + b * logZDeriv μ (Function.update q i v) := by
  have hW (k : Fin 2) : IsLocal (![fieldPairing u, fieldPairing v] k) := by
    fin_cases k
    · exact isLocal_fieldPairing hu
    · exact isLocal_fieldPairing hv
  have key := FiniteFlow.jointCumulant_sum_entry μ (fun j : {j // j ≠ i} => fieldPairing (q j)) ![a, b] ![fieldPairing u, fieldPairing v] fun k Q =>
    (isLocal_prod Q fun o => by
      rcases o with _ | j
      · exact hW k
      · exact isLocal_fieldPairing (hq j)).integrable hμ
  have e : (fun φ : Field => ∑ k, ![a, b] k * ![fieldPairing u, fieldPairing v] k φ) = fieldPairing (a • u + b • v) := by
    funext φ
    have hs : Summable fun x => u x * φ x := summable_of_hasFiniteSupport (hu.subset fun x hx => left_ne_zero_of_mul hx)
    have hs' : Summable fun x => v x * φ x := summable_of_hasFiniteSupport (hv.subset fun x hx => left_ne_zero_of_mul hx)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, fieldPairing, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc]
    rw [(hs.mul_left a).tsum_add (hs'.mul_left b), tsum_mul_left, tsum_mul_left]
  rw [e, Fin.sum_univ_two] at key
  simp only [logZDeriv_update]
  exact key

/-- The sum of finitely many pairings, in an exponent. -/
private theorem integrable_exp_pairings {μ : Measure Field} (hμ : HasExpMoments μ) {l : ℕ} {q : Fin l → Field} (hq : ∀ i, (q i).support.Finite) {q' : Field}
    (hq' : q'.support.Finite) (θ : Fin l → ℝ) (t : ℝ) : Integrable (fun φ => Real.exp (t * fieldPairing q' φ + ∑ i, θ i * fieldPairing (q i) φ)) μ := by
  classical
  set s : Finset Site := hq'.toFinset ∪ univ.biUnion fun i => (hq i).toFinset with hs
  have e' (x : Site) (hx : x ∉ s) : q' x = 0 := by
    by_contra h
    exact hx (mem_union_left _ (by simpa using h))
  have e (i : Fin l) (x : Site) (hx : x ∉ s) : q i x = 0 := by
    by_contra h
    exact hx (mem_union_right _ (mem_biUnion.2 ⟨i, mem_univ i, by simpa using h⟩))
  refine ((isLocal_exp_linearSum s fun x => t * q' x + ∑ i, θ i * q i x).integrable hμ).congr (ae_of_all _ fun φ => congrArg Real.exp ?_)
  simp only [fieldPairing_eq_linearSum e', fieldPairing_eq_linearSum (e _), linearSum, add_mul, sum_add_distrib, mul_sum, sum_mul, mul_assoc]
  rw [sum_comm]

section Law

variable {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}

theorem admissible_of_isSource {h : Field} (hh : IsSource h) (hχ : cutSusceptibility ε g lam R < ⊤) (hR : 0 < R) :
    AdmissibleSource ε g lam (ENNReal.ofReal R) h := by
  obtain ⟨a, ha⟩ := hh
  exact .inr ⟨ENNReal.ofReal_lt_top, (chiTop_ofReal ε g lam hR).trans_lt hχ, a, 1, ha⟩

/-- The law `E_{R,h}` exists and has exponential moments. -/
theorem cutLaw_exists (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) {h : Field}
    (hh : IsSource h) : LatticeLawExists ε g lam (cutKernel ε R) h ∧ HasExpMoments (cutLaw ε g lam R h) := by
  have key := arbitraryFieldLattice ε hε g lam (ENNReal.ofReal R) h hgb (ENNReal.ofReal_pos.2 hR) (admissible_of_isSource hh hχ hR)
  have h1 := key.1
  have h2 := key.2.1
  rw [cutLawTop_ofReal ε g lam hR] at h2
  refine ⟨?_, h2⟩
  simpa only [CutLawTopExists, cutKernelTop, ENNReal.ofReal_ne_top, ite_false, ENNReal.toReal_ofReal hR.le] using h1

/-- A change of the source in a direction with finite support is a weight. -/
private theorem cutLaw_add (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) {h : Field}
    (hh : IsSource h) {q : Field} (hq : q.support.Finite) (t : ℝ) :
    cutLaw ε g lam R (h + t • q) = (cutLaw ε g lam R h).tilted fun φ => t * fieldPairing q φ := by
  have key := (sourceWeight.2 ε hε g lam (ENNReal.ofReal R) h (t • q) hgb (ENNReal.ofReal_pos.2 hR) (admissible_of_isSource hh hχ hR)
    (hq.subset (Function.support_const_smul_subset t q))).2.2
  rw [cutLawTop_ofReal ε g lam hR, cutLawTop_ofReal ε g lam hR] at key
  rw [key]
  refine congrArg _ (funext fun φ => ?_)
  simp only [fieldPairing, Pi.smul_apply, smul_eq_mul, mul_assoc, tsum_mul_left]

end Law

/-- The sources `ψ_L h` have a common bound. -/
private theorem hasGrowth_truncatedSource {ψ : Space → ℝ} (hψ : IsCutoffProfile ψ) {a : ℝ} {h : Field} (hh : HasGrowth a 1 h) (L : ℝ) :
    HasGrowth a 1 (truncatedSource ψ L h) := fun x => by
  obtain ⟨h1, h2⟩ := hψ.mem_Icc (scaledSite L x)
  rw [truncatedSource, abs_mul, abs_of_nonneg h1]
  exact (mul_le_of_le_one_left (abs_nonneg _) h2).trans (hh x)

private theorem tendsto_truncatedSource {ψ : Space → ℝ} (hψ : IsCutoffProfile ψ) (h : Field) (x : Site) :
    Tendsto (fun L => truncatedSource ψ L h x) atTop (𝓝 (h x)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (max 1 ‖siteToSpace x‖)] with L hL
  have hL0 : 0 < L := one_pos.trans_le ((le_max_left _ _).trans hL)
  rw [truncatedSource, hψ.eq_one, one_mul]
  rw [scaledSite, norm_smul, norm_inv, Real.norm_of_nonneg hL0.le, inv_mul_le_iff₀ hL0, mul_one]
  exact (le_max_right _ _).trans hL

end LogZ

open LogZ GrowingSource

/-- **`log Z_R` as a local function of the source** (lines 201–206, 2799 and 3135). -/
theorem logZIsLocalJet : Phi44Eps.LogZIsLocalJet.Stmt := by
  intro ε hε g lam R hgb hR hχ
  refine ⟨fun h hh => (cutLaw_exists hε hgb hR hχ hh).1, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro l _ h _ q _ σ
    exact LogLaplace.jointCumulant_equiv (cutLaw ε g lam R h) σ fun i φ => fieldPairing (q i) φ
  · intro l _ h hh q hq i u v a b hu hv
    exact logZDeriv_linear (cutLaw_exists hε hgb hR hχ hh).2 hq i a b hu hv
  · intro l hl h hh q hq q' hq'
    have hμ := (cutLaw_exists hε hgb hR hχ hh).2
    have := hμ.1
    have : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
    have key := hasDerivAt_jointCumulant_tilted (μ := cutLaw ε g lam R h) (F := fun i => fieldPairing (q i)) (H := fieldPairing q')
      (fun i => (isLocal_fieldPairing (hq i)).continuous.measurable.aemeasurable) (isLocal_fieldPairing hq').continuous.measurable.aemeasurable
      (integrable_exp_pairings hμ hq hq')
    simp only [logZJet, logZDeriv_snoc, cutLaw_add hε hgb hR hχ hh hq']
    exact key
  · intro ψ hψ l _ h ⟨a, ha⟩ q hq
    have key := (sourceContinuous ε hε g lam (ENNReal.ofReal R) hgb (ENNReal.ofReal_pos.2 hR) ENNReal.ofReal_lt_top ((chiTop_ofReal ε g lam hR).trans_lt hχ)
      ℝ atTop (fun L => truncatedSource ψ L h) h a 1 (.of_forall (hasGrowth_truncatedSource hψ ha)) ha (tendsto_truncatedSource hψ h)).2
    simp only [cutLawTop_ofReal ε g lam hR] at key
    exact tendsto_jointCumulant (fun i => isLocal_fieldPairing (hq i)) key

end Phi44Eps.Proofs
