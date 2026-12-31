module

public import Phi44Eps.Statements.S9.Forms
import Phi44Eps.Proofs.S5.GrowingSource.LocalFunctions
import Phi44Eps.Proofs.S9.LogZ.Box
import Phi44Eps.Proofs.S9.LogZ.BoxFlow
import Phi44Eps.Proofs.S9.LogZ.Jet
import Phi44Eps.Proofs.S9.LogZ.Kernel
import Phi44Eps.Proofs.S9.LogZ.Limit
import Phi44Eps.Proofs.S9.LogZ.Majorants
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# The flow equation of `log Z_R` at every source

Paper `paper/phi44eps.tex`, lines 201–206 and 3171: "For `R` in a compact interval the cumulants at a source decay uniformly …, and they converge. So the equations pass to `ℤ³`." The equation holds in every box
(`box_hasDerivAt`). In a compact interval of lengths around `R` the terms of its right side have convergent majorants that do not depend on the box (`exists_trace_majorant`, `exists_drift_majorant`). The laws in
the boxes converge to `E_{r,h}`, and `E_{r,h}` is continuous in `r`. So the right sides converge to a continuous function, which is the derivative on `ℤ³` (`hasDerivAt_of_bounded_limit`).
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace LogZ

open GrowingSource

variable {l : ℕ} {q : Fin l → Field}

/-- The right side of the equation, for the law `μ` and the kernel `K`. -/
private noncomputable def flowSide (K : Site → ℝ) (μ : Measure Field) (q : Fin l → Field) : ℝ :=
  (∑' p, traceTerm K μ q p) / 2 + (∑ I : Finset (Fin l), ∑' p, driftTerm K μ q I p) / 2

section Convergence

variable {ι : Type*} {f : Filter ι} {μ : ι → Measure Field} {ν : Measure Field} {Ks : ι → Site → ℝ} {K : Site → ℝ}

private theorem tendsto_logZDeriv (hμ : ConvergesLocally μ f ν) {n : ℕ} {u : Fin n → Field} (hu : ∀ i, (u i).support.Finite) :
    Tendsto (fun i => logZDeriv (μ i) u) f (𝓝 (logZDeriv ν u)) := tendsto_jointCumulant (fun k => isLocal_fieldPairing (hu k)) hμ

private theorem tendsto_traceTerm (hμ : ConvergesLocally μ f ν) (hK : ∀ z, Tendsto (fun i => Ks i z) f (𝓝 (K z))) (hq : ∀ i, (q i).support.Finite)
    (p : Site × Site) : Tendsto (fun i => traceTerm (Ks i) (μ i) q p) f (𝓝 (traceTerm K ν q p)) :=
  (hK _).mul (tendsto_logZDeriv hμ (forall_snoc (P := fun v => v.support.Finite)
    (forall_snoc (P := fun v => v.support.Finite) hq (finite_support_single p.1)) (finite_support_single p.2)))

private theorem tendsto_driftTerm (hμ : ConvergesLocally μ f ν) (hK : ∀ z, Tendsto (fun i => Ks i z) f (𝓝 (K z))) (hq : ∀ i, (q i).support.Finite)
    (I : Finset (Fin l)) (p : Site × Site) : Tendsto (fun i => driftTerm (Ks i) (μ i) q I p) f (𝓝 (driftTerm K ν q I p)) :=
  ((hK _).mul (tendsto_logZDeriv hμ (forall_snoc (P := fun v => v.support.Finite) (fun _ => hq _) (finite_support_single p.1)))).mul
    (tendsto_logZDeriv hμ (forall_snoc (P := fun v => v.support.Finite) (fun _ => hq _) (finite_support_single p.2)))

private theorem tendsto_flowSide (hμ : ConvergesLocally μ f ν) (hK : ∀ z, Tendsto (fun i => Ks i z) f (𝓝 (K z))) (hq : ∀ i, (q i).support.Finite)
    {M : Site × Site → ℝ} (hM : Summable M) (hb : ∀ᶠ i in f, ∀ p, |traceTerm (Ks i) (μ i) q p| ≤ M p)
    {M' : Finset (Fin l) → Site × Site → ℝ} (hM' : ∀ I, Summable (M' I)) (hb' : ∀ I, ∀ᶠ i in f, ∀ p, |driftTerm (Ks i) (μ i) q I p| ≤ M' I p) :
    Tendsto (fun i => flowSide (Ks i) (μ i) q) f (𝓝 (flowSide K ν q)) :=
  ((tendsto_tsum_of_dominated_convergence hM (tendsto_traceTerm hμ hK hq) hb).div_const 2).add
    ((tendsto_finsetSum _ fun I _ => tendsto_tsum_of_dominated_convergence (hM' I) (tendsto_driftTerm hμ hK hq I) (hb' I)).div_const 2)

private theorem abs_flowSide_le {M : Site × Site → ℝ} (hM : Summable M) (hb : ∀ p, |traceTerm K ν q p| ≤ M p)
    {M' : Finset (Fin l) → Site × Site → ℝ} (hM' : ∀ I, Summable (M' I)) (hb' : ∀ I p, |driftTerm K ν q I p| ≤ M' I p) :
    |flowSide K ν q| ≤ (∑' p, M p) / 2 + (∑ I, ∑' p, M' I p) / 2 := by
  have h1 : |∑' p, traceTerm K ν q p| ≤ ∑' p, M p := by
    rw [← Real.norm_eq_abs]
    exact tsum_of_norm_bounded hM.hasSum hb
  have h2 : |∑ I, ∑' p, driftTerm K ν q I p| ≤ ∑ I, ∑' p, M' I p :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun I _ => by
      rw [← Real.norm_eq_abs]
      exact tsum_of_norm_bounded (hM' I).hasSum (hb' I))
  refine (abs_add_le _ _).trans ?_
  rw [abs_div, abs_div, abs_two]
  linarith

end Convergence

end LogZ

open LogZ

/-- **The flow equation of `log Z_R` at every source** (lines 201–206 and 3171). -/
theorem logZFlow : Phi44Eps.LogZFlow.Stmt := by
  intro ε hε g lam R hgb hR hχ l hl h hh q hq
  obtain ⟨u, v, hu, huR, hRv, c, hc, D, hD, H⟩ := exists_interval hε hgb hR hχ
  obtain ⟨k, hk, A, hA, hKb⟩ := exists_rateKernel_le ε hu (huR.trans hRv).le
  obtain ⟨M, hM, hMb⟩ := exists_trace_majorant hc hD hk hA hl hq
  obtain ⟨a, ha⟩ := id hh
  choose M' hM' hMb' using exists_drift_majorant hc hD hk hA hl hq a
  have hpos {r : ℝ} (hr : r ∈ Set.Icc u v) : 0 < r := hu.trans_le hr.1
  set J : ℝ → Site → ℝ := fun r => interactionKernel ε lam (cutKernel ε r) with hJ
  -- the laws in boxes converge
  have hbox {r : ℝ} (hr : r ∈ Set.Icc u v) : ConvergesLocally (fun n => boxLaw g (-lam) (J r) (box n) h) atTop (cutLaw ε g lam r h) :=
    (cutLaw_exists hε hgb (hpos hr) (H r hr).1 hh).1.2
  have hbt {r : ℝ} (hr : r ∈ Set.Icc u v) (n : ℕ) := hMb g (-lam) (J r) (box n) h (H r hr).2 (rateKernel ε r) (hKb r hr)
  have hbd (I : Finset (Fin l)) {r : ℝ} (hr : r ∈ Set.Icc u v) (n : ℕ) := hMb' I g (-lam) (J r) (box n) h (H r hr).2 ha (rateKernel ε r) (hKb r hr)
  -- the bounds on `ℤ³`
  have hLt {r : ℝ} (hr : r ∈ Set.Icc u v) (p : Site × Site) : |traceTerm (rateKernel ε r) (cutLaw ε g lam r h) q p| ≤ M p :=
    le_of_tendsto' (tendsto_traceTerm (hbox hr) (fun _ => tendsto_const_nhds) hq p).abs fun n => hbt hr n p
  have hLd (I : Finset (Fin l)) {r : ℝ} (hr : r ∈ Set.Icc u v) (p : Site × Site) : |driftTerm (rateKernel ε r) (cutLaw ε g lam r h) q I p| ≤ M' I p :=
    le_of_tendsto' (tendsto_driftTerm (hbox hr) (fun _ => tendsto_const_nhds) hq I p).abs fun n => hbd I hr n p
  have hRI : R ∈ Set.Icc u v := ⟨huR.le, hRv.le⟩
  -- the equation
  have key : HasDerivAt (fun r => logZDeriv (cutLaw ε g lam r h) q) (flowSide (rateKernel ε R) (cutLaw ε g lam R h) q) R := by
    refine hasDerivAt_of_bounded_limit (u := u) (v := v) (F := fun n r => logZDeriv (boxLaw g (-lam) (J r) (box n) h) q)
      (f := fun n r => flowSide (rateKernel ε r) (boxLaw g (-lam) (J r) (box n) h) q) (φ := fun r => flowSide (rateKernel ε r) (cutLaw ε g lam r h) q)
      (fun n r hr => box_hasDerivAt hgb (fun z => hasDerivAt_interactionKernel hε lam (hpos hr) z) (box n) h hl hq)
      (fun n r hr => abs_flowSide_le hM (hbt hr n) hM' fun I => hbd I hr n) (fun r hr => tendsto_logZDeriv (hbox hr) hq)
      (fun r hr => tendsto_flowSide (hbox hr) (fun _ => tendsto_const_nhds) hq hM (.of_forall (hbt hr)) hM' fun I => .of_forall (hbd I hr))
      (fun r hr => ?_) ⟨huR, hRv⟩
    have hconv : ConvergesLocally (fun s => cutLaw ε g lam s h) (𝓝[Set.Icc u v] r) (cutLaw ε g lam r h) := fun s F hF hb => by
      obtain ⟨h1, h2, h3⟩ := convergesLocally_length hε hgb (hpos hr) (H r hr).1 hh s F hF hb
      exact ⟨h1, h2.filter_mono nhdsWithin_le_nhds, h3.mono_left nhdsWithin_le_nhds⟩
    exact tendsto_flowSide hconv (fun z => (continuousAt_rateKernel ε (hpos hr) z).tendsto.mono_left nhdsWithin_le_nhds) hq hM
      (eventually_mem_nhdsWithin.mono fun s hs => hLt hs) hM' fun I => eventually_mem_nhdsWithin.mono fun s hs => hLd I hs
  -- the kernel `Q_R` in place of `R⁻¹ Q_R`
  have hR0 : R * R⁻¹ = 1 := mul_inv_cancel₀ hR.ne'
  refine ⟨((hM.of_norm_bounded (hLt hRI)).mul_left R).congr fun p => ?_, fun I => (((hM' I).of_norm_bounded (hLd I hRI)).mul_left R).congr fun p => ?_, ?_⟩
  · rw [traceTerm, rateKernel, ← mul_assoc, ← mul_assoc, hR0, one_mul]
    rfl
  · rw [driftTerm, rateKernel, ← mul_assoc, ← mul_assoc, ← mul_assoc, hR0, one_mul]
    rfl
  · refine key.congr_deriv ?_
    have e1 : ∑' p, traceTerm (rateKernel ε R) (cutLaw ε g lam R h) q p = R⁻¹ * jetTrace (flowKernel ε R) (logZJet ε g lam R) l h q := by
      rw [jetTrace, ← tsum_mul_left]
      exact tsum_congr fun p => mul_assoc _ _ _
    have e2 : ∑ I, ∑' p, driftTerm (rateKernel ε R) (cutLaw ε g lam R h) q I p =
        R⁻¹ * jetDrift (flowKernel ε R) (logZJet ε g lam R) (logZJet ε g lam R) l h q := by
      rw [jetDrift, mul_sum]
      refine sum_congr rfl fun I _ => ?_
      rw [← tsum_mul_left]
      exact tsum_congr fun p => by
        rw [driftTerm, rateKernel, mul_assoc, mul_assoc, mul_assoc]
        rfl
    rw [flowSide, e1, e2]
    ring

end Phi44Eps.Proofs
