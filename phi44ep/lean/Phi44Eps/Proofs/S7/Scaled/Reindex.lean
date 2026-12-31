module

public import Phi44Eps.Statements.S7.FlowStatements
import Phi44Eps.Proofs.S5.FreeInequalities.Invariant
import Phi44Eps.Proofs.S5.FreeLaws.Embed
import Phi44Eps.Proofs.S5.FreeState.Main
import Phi44Eps.Proofs.S7.Flow.Signs
import Phi44Eps.Proofs.S7.Running.Sums
import Phi44Eps.Proofs.S7.Series.Kernel
import Mathlib.Logic.Equiv.Option

/-!
# Reindexing the families in the flow equation

In the terms of line 1845 a singleton contributes a two-point function.
Attaching a site to its complement replaces the site at the singleton index.
-/

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.Scaled

public section

variable {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem cumulant_translate (hp : IsFlowParam ε g lam) (hR : 0 < R) (x : ι → Site) (a : Site) :
    signedCumulant (cutLaw ε g lam R 0) (fun i => x i + a) = signedCumulant (cutLaw ε g lam R 0) x := by
  have hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨hp.1, hp.2.1.trans (by norm_num)⟩
  have hJ := FlowSeries.isInteractionKernel_cutKernel hε lam hR
  have hm : (cutLaw ε g lam R 0).map (fun φ x => φ (x + a)) = cutLaw ε g lam R 0 :=
    (freeStateInvariant.1 g (-lam) _ 0 hp.2.2 hJ le_rfl (freeStateLimit g (-lam) _ hp.2.2 hJ).1).1 a
  have h := FreeLaws.signedCumulant_map (cutLaw ε g lam R 0) (fun z : Site => z + a) x
  rw [hm] at h
  exact h.symm

theorem twoPoint_neg (hp : IsFlowParam ε g lam) (hR : 0 < R) (x : Site) :
    twoPoint (cutLaw ε g lam R 0) (-x) = twoPoint (cutLaw ε g lam R 0) x := by
  calc
    _ = pairMoment (cutLaw ε g lam R 0) x 0 := by
      rw [FlowRunning.pairMoment_cut hp hR, zero_sub]
    _ = pairMoment (cutLaw ε g lam R 0) 0 x := pairMoment_comm _ _ _
    _ = _ := by rw [FlowRunning.pairMoment_cut hp hR, sub_zero]

/-- Attaching a site to the complement of the singleton replaces that entry. -/
theorem cumulant_attach_compl_singleton (μ : Measure Field) (x : ι → Site) (i : ι) (b : Site) :
    signedCumulant μ (attachSite (fun j : (({i} : Finset ι)ᶜ : Finset ι) => x j) b) =
      signedCumulant μ (Function.update x i b) := by
  let e : (({i} : Finset ι)ᶜ : Finset ι) ≃ {j : ι // j ≠ i} :=
    Equiv.subtypeEquivRight fun j => by simp
  let E := (Equiv.optionCongr e).trans (Equiv.optionSubtypeNe i)
  rw [← FlowEquations.signedCumulant_comp_equiv μ E]
  congr 1
  funext j
  rcases j with _ | ⟨j, hj⟩
  · change b = Function.update x i b i
    rw [Function.update_self]
  · have hji : j ≠ i := by simpa using hj
    change x j = Function.update x i b j
    rw [Function.update_of_ne hji]

omit [Fintype ι] in
/-- Attaching a site to a singleton gives a two-point function. -/
theorem cumulant_attach_singleton (hp : IsFlowParam ε g lam) (hR : 0 < R)
    (x : ι → Site) (i : ι) (a : Site) :
    signedCumulant (cutLaw ε g lam R 0) (attachSite (fun j : ({i} : Finset ι) => x j) a) =
      twoPoint (cutLaw ε g lam R 0) (x i - a) := by
  let j₀ : ({i} : Finset ι) := ⟨i, mem_singleton_self i⟩
  let e : Fin 2 → Option ({i} : Finset ι) := ![none, some j₀]
  have he : Function.Bijective e := by
    constructor
    · intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all [e]
    · intro j
      rcases j with _ | ⟨j, hj⟩
      · exact ⟨0, rfl⟩
      · have h : j = i := mem_singleton.1 hj
        subst j
        exact ⟨1, rfl⟩
  rw [← FlowEquations.signedCumulant_comp_equiv _ (Equiv.ofBijective e he),
    FlowRunning.cumulant_pair hp hR, FlowRunning.pairMoment_cut hp hR]
  rfl

end

end Phi44Eps.Proofs.Scaled
