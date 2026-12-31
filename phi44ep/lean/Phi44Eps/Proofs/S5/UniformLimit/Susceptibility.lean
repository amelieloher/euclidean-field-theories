module

public import Phi44Eps.Statements.S5.LimitStatements
import Phi44Eps.Proofs.S5.FreeInequalities.Passage
public import Phi44Eps.Proofs.S5.Limits.Family
import Phi44Eps.Proofs.S5.Limits.Lattice
import Phi44Eps.Proofs.S5.Limits.Parameters
import Phi44Eps.Proofs.S5.Limits.Torus

/-!
# The susceptibility is continuous

Paper `paper/phi44eps.tex`, line 1056. If `χ_R < ∞` at the limit, this is Lemma 5.8(ii). If `χ_R = ∞`, the susceptibilities of the laws `E^{(k)}` tend to infinity: every finite partial sum of
`∑_x G_R(x)` is a lower bound for their lower limit, since the moments of `E^{(k)}` are at least those of the free laws (`LimitFamily.eventually_lt`).
-/

public section

open Finset Filter MeasureTheory
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace UniformLimit

variable {ι : Type} {l : Filter ι} {μ : ι → Measure Field} {εs : ι → ℝ} {gs : ι → ℝ≥0∞} {lams : ι → ℝ} {Rs : ι → ℝ≥0∞} {ε : ℝ} {g : ℝ≥0∞} {lam : ℝ} {R : ℝ≥0∞}

/-- Constant `ε` and `g`, and a convergent family of pairs `(λ, R)`. -/
theorem paramsConverge_const (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) {Q : ι → ℝ × ℝ≥0∞} {q : ℝ × ℝ≥0∞} (hQ : Tendsto Q l (𝓝 q))
    (hev : ∀ᶠ i in l, IsFerroParam g (-(Q i).1) ∧ 0 < (Q i).2) (hq : IsFerroParam g (-q.1) ∧ 0 < q.2) :
    ParamsConverge l (fun _ => ε) (fun _ => g) (fun i => (Q i).1) (fun i => (Q i).2) ε g q.1 q.2 := by
  have h1 : Tendsto (fun i => (Q i).1) l (𝓝 q.1) := (continuous_fst.tendsto q).comp hQ
  refine ⟨hev.mono fun i hi => ⟨hε, hi⟩, ⟨hε, hq⟩, tendsto_const_nhds, tendsto_const_nhds, (continuous_snd.tendsto q).comp hQ, fun _ => h1, fun hg => ?_⟩
  simpa only [hg, ite_true] using h1

/-- The lower limit of the susceptibilities is at least `χ_R`, finite or not. -/
theorem eventually_lt_susceptibility (F : Limits.LimitFamily l μ εs gs lams Rs) (h : ParamsConverge l εs gs lams Rs ε g lam R) {a : ℝ≥0∞} (ha : a < chiTop ε g lam R) :
    ∀ᶠ i in l, a < lawSusceptibility (μ i) := by
  have h2 (ν : Measure Field) (x : Site) : spinMoment ν univ ![0, x] = twoPoint ν x := (FreeInequalities.pairMoment_eq ν 0 x).symm
  -- the terms, cut at their limits, converge
  have hx (x : Site) : Tendsto (fun i => min (ENNReal.ofReal (twoPoint (μ i) x)) (ENNReal.ofReal (twoPoint (cutLawTop ε g lam R 0) x))) l
      (𝓝 (ENNReal.ofReal (twoPoint (cutLawTop ε g lam R 0) x))) := by
    refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => .of_forall fun i => (min_le_right _ _).trans_lt hb⟩
    have hlt : b.toReal < spinMoment (cutLawTop ε g lam R 0) univ ![0, x] := by rw [h2]; exact (ENNReal.lt_ofReal_iff_toReal_lt hb.ne_top).1 hb
    filter_upwards [F.eventually_lt h ![0, x] hlt] with i hi
    rw [h2] at hi
    exact lt_min ((ENNReal.lt_ofReal_iff_toReal_lt hb.ne_top).2 hi) hb
  rw [chiTop_eq_lawSusceptibility, lawSusceptibility, ENNReal.tsum_eq_iSup_sum] at ha
  obtain ⟨s, hs⟩ := lt_iSup_iff.1 ha
  filter_upwards [(tendsto_finsetSum s fun x _ => hx x).eventually_const_lt hs] with i hi
  exact hi.trans_le ((sum_le_sum fun x _ => min_le_left _ _).trans (ENNReal.sum_le_tsum s))

/-- `χ^{(k)} → χ_R` in `[0,∞]`. -/
theorem tendsto_susceptibility (F : Limits.LimitFamily l μ εs gs lams Rs) (h : ParamsConverge l εs gs lams Rs ε g lam R) :
    Tendsto (fun i => lawSusceptibility (μ i)) l (𝓝 (chiTop ε g lam R)) := by
  by_cases hχ : chiTop ε g lam R < ⊤
  · exact F.tendsto_susceptibility h hχ
  · exact tendsto_order.2 ⟨fun a ha => eventually_lt_susceptibility F h ha, fun a ha => absurd (ha.trans_le le_top) hχ⟩

end UniformLimit

open UniformLimit Limits

/-- **The susceptibility is continuous** (line 1056). -/
theorem susceptibilityContinuous : Phi44Eps.SusceptibilityContinuous.Stmt := by
  have key : ∀ (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) (R : ℝ≥0∞) (ι : Type) (l : Filter ι) (εs : ι → ℝ) (gs : ι → ℝ≥0∞) (lams : ι → ℝ) (Rs : ι → ℝ≥0∞),
      ParamsConverge l εs gs lams Rs ε g lam R → Tendsto (fun i => chiTop (εs i) (gs i) (lams i) (Rs i)) l (𝓝 (chiTop ε g lam R)) :=
    fun ε g lam R ι l εs gs lams Rs h => tendsto_susceptibility (limitFamily_lattice h) h
  refine ⟨fun ε g lam R ι l εs gs lams Rs h => ⟨key ε g lam R ι l εs gs lams Rs h, fun Ns _ hN => tendsto_susceptibility (limitFamily_torus h hN) h⟩, ?_⟩
  intro ε hε g q hq
  exact key ε g q.1 q.2 (ℝ × ℝ≥0∞) _ (fun _ => ε) (fun _ => g) Prod.fst Prod.snd
    (paramsConverge_const (Q := id) hε (tendsto_id.mono_left nhdsWithin_le_nhds) (eventually_mem_nhdsWithin.mono fun _ hp => hp) hq)

end Phi44Eps.Proofs
