module

public import Phi44Eps.Proofs.S10.Compare.Flows
public import Phi44Eps.Proofs.S10.Compare.Index
public import Phi44Eps.Proofs.S10.Compare.Moves
import Phi44Eps.Proofs.S10.Compare.Lattice
import Phi44Eps.Proofs.S10.Compare.Motion
import Phi44Eps.Proofs.S10.Compare.Rotate
import Phi44Eps.Proofs.S10.LateLaw.Continuity
import Phi44Eps.Proofs.S10.LatticeOperations.Integrals
import Phi44Eps.Proofs.S7.Bounds.PairMoments
import Phi44Eps.Proofs.S7.Bounds.Profile
import Phi44Eps.Proofs.S7.Loops.Proof
import Phi44Eps.Proofs.S7.Norms.Majorants
import Phi44Eps.Proofs.S7.Norms.Trees
import Phi44Eps.Proofs.S7.Running.Proof
import Phi44Eps.Proofs.S7.Running.Sums
import Phi44Eps.Proofs.S7.Scaled.Flow
import Phi44Eps.Proofs.S7.Scaled.Remainders

/-!
# The data of one law along the lengths

Paper `paper/phi44eps.tex`, lines 1795–1893 and 3716–3738. For a law with `χ_R < ∞` the measures of `lateData` move with dominated weights near `R`, so that their integrals against bounded continuous functions are continuous, and
`Ṗ`, `Ė₄` and `Ė₆` are the derivatives of `P`, `E₄` and `E₆` against the tests of (e.fix.evolution).
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.Compare

open LatticeOps LateFixed NormFlow

variable {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}

/-! ### The numbers -/

theorem y_cont (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) : ContinuousAt (fun r => (lateData ε g lam r).y) R := mass_continuousAt hp hR hχ

theorem x_cont (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) : ContinuousAt (fun r => (lateData ε g lam r).x) R := scaledChi_continuousAt hp hR hχ

theorem g_cont (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) : ContinuousAt (fun r => (lateData ε g lam r).g) R := coupling_continuousAt hp hR hχ

theorem rho_cont (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) : ContinuousAt (fun r => (lateData ε g lam r).rho) R := massLoop_continuousAt hp hR hχ

theorem tau_cont (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) : ContinuousAt (fun r => (lateData ε g lam r).tau) R :=
  (coupling_continuousAt hp hR hχ).mul (couplingLoop_continuousAt hp hR hχ)

/-! ### The measures -/

theorem P_moves (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) : Moves R fun r => (lateData ε g lam r).P := site_moves hR (profile_dominated hp hR hχ)

theorem K_moves (hR : 0 < R) : Moves R fun r => (lateData ε g lam r).K := site_moves hR (kernel_dominated hR)

theorem eta_moves (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) : Moves R fun r => (lateData ε g lam r).eta := site_moves hR (defect_dominated hp hR hχ)

theorem Pdot_moves (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) : Moves R fun r => (lateData ε g lam r).Pdot := by
  have hP := P_moves hp hR hχ
  exact ((((hP.conv (K_moves (ε := ε) (g := g) (lam := lam) hR)).conv hP).sub hP).smul (continuousAt_const.mul (y_cont hp hR hχ))).add (eta_moves hp hR hχ)

theorem E4_moves (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) : Moves R fun r => (lateData ε g lam r).E4 :=
  lattice_moves hR (Dominated.of_lip (quarticRemainder_momentLip hp hR hχ) fun x => one_le_size x.1)

theorem E6_moves (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) : Moves R fun r => (lateData ε g lam r).E6 :=
  lattice_moves hR (Dominated.of_lip (sexticRemainder_momentLip hp hR hχ) fun x => one_le_size x.1)

theorem F4_moves (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) : Moves R fun r => (lateData ε g lam r).F4 := lattice_moves hR (forcing_dominated hp hR hχ)

theorem jumps_moves {m : ℕ} {Q : ℝ → SignedMeasure Space} {μ : ℝ → SignedMeasure (Fin m → Space)} {j : ℝ → ℝ} (hQ : Moves R Q) (hμ : Moves R μ) (hj : ContinuousAt j R) :
    Moves R fun r => jumps (Q r) (j r) (μ r) :=
  (Moves.sum univ (ν := fun i r => signedConv (μ r) ((Q r).map (edgeShift {i})) - μ r) fun i _ => (hμ.conv (hQ.edge {i})).sub hμ).smul hj

theorem law_moves (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) : Moves R fun r => signedConv (lateData ε g lam r).P (lateData ε g lam r).K :=
  (P_moves hp hR hχ).conv (K_moves (ε := ε) (g := g) (lam := lam) hR)

theorem E4dot_moves (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) : Moves R fun r => (lateData ε g lam r).E4dot :=
  ((jumps_moves (law_moves hp hR hχ) (E4_moves hp hR hχ) (continuousAt_const.mul (y_cont hp hR hχ))).add
    ((E4_moves hp hR hχ).smul (continuousAt_const.add (continuousAt_const.mul (rho_cont hp hR hχ))))).add (F4_moves hp hR hχ)

/-! ### The forcing of the sextic remainder -/

private theorem triple {B : Finset (Fin 6)} (hB : B ∈ tripleSplits) : #B + 1 = 4 ∧ #Bᶜ + 1 = 4 := by
  have h3 : #B = 3 := by simpa [tripleSplits] using (mem_filter.1 hB).2.1
  have h4 : #Bᶜ = 3 := by rw [card_compl, h3]; rfl
  exact ⟨by omega, by omega⟩

private theorem quarticTree_reindex {ι κ : Type} [Fintype ι] [Fintype κ] (e : κ ≃ ι) (x : ι → Site) : quarticTree ε g lam R (x ∘ e) = quarticTree ε g lam R x :=
  tsum_congr fun w => e.prod_comp fun i => profileWeight ε g lam R (x i - w)

/-- `F₆` in terms of the other measures. -/
theorem forcing_formula (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) (L : LateData) (hL : L = lateData ε g lam R) :
    Reads R (sexticForcing ε g lam R) ((alphaExp ε * L.y * L.x) • (∑ B ∈ tripleSplits, ((signedJoin (latticeHeatLaw R) B L.M2 L.M2).map pinConfig -
          (36 * L.g ^ 2) • (signedJoin (latticeHeatLaw R) B ((quarticT L.P).map pinConfig) ((quarticT L.P).map pinConfig)).map pinConfig) -
          (1 / 2 : ℝ) • latticeMeasure R (contactShape R (shapeWeight ε g lam R))) -
      (36 * L.x) • (∑ B ∈ tripleSplits, (L.g ^ 2 • (sexticD L.P L.eta B).map pinConfig + (L.g ^ 2 * L.rho - 2 * (L.g * L.tau)) • (sexticT L.P B).map pinConfig))) := by
  subst hL
  set L := lateData ε g lam R with hL
  have hprof : Summable fun x => |profileWeight ε g lam R x| := (profile_dominated hp hR hχ).summable.abs
  have hdef : Summable fun x => |profileDefect ε g lam R x| := (defect_dominated hp hR hχ).summable.abs
  have hsh : IsShapeWeight (shapeWeight ε g lam R : (Fin 4 → Site) → ℝ) := ⟨Present.shapeWeight_shift hp hR, (shape_dominated hp hR hχ (n := 2) (by norm_num) rfl).summable.abs⟩
  have hcon : Reads R (contactShape R (shapeWeight ε g lam R) : (Fin 6 → Site) → ℝ) (latticeMeasure R (contactShape R (shapeWeight ε g lam R))) :=
    ⟨(contact_dominated hp hR hχ (m := 6) (n := 4) (by norm_num) (by norm_num)).summable.abs, rfl⟩
  have hT := reads_quarticT (ε := ε) (g := g) (lam := lam) (R := R) hprof
  refine (((Reads.sub (Reads.sum tripleSplits fun B hB => ?_) (hcon.smul _)).smul _).sub ((Reads.sum tripleSplits fun B _ =>
    ((reads_sexticD hprof hdef B).smul _).add ((reads_sexticT hprof B).smul _)).smul _) |>.congr
      (w := fun x => alphaExp ε * L.y * L.x * (∑ B ∈ tripleSplits, (joinShape R B (shapeWeight ε g lam R) (shapeWeight ε g lam R) x -
        36 * L.g ^ 2 * joinShape R B (quarticTree ε g lam R) (quarticTree ε g lam R) x) - 1 / 2 * contactShape R (shapeWeight ε g lam R) x) -
        36 * L.x * ∑ B ∈ tripleSplits, (L.g ^ 2 * sexticTreeDeriv ε g lam R (profileDefect ε g lam R) B x +
          (L.g ^ 2 * L.rho - 2 * (L.g * L.tau)) * sexticTree ε g lam R B x)) fun x => ?_)
  · obtain ⟨b1, b2⟩ := triple hB
    have h2 := reads_join (R := R) b1 b2 (quarticTree ε g lam R) quarticTree_reindex hT.1
    rw [hT.2.2] at h2
    exact (reads_join b1 b2 (shapeWeight ε g lam R) (fun e x => Present.shapeWeight_reindex e x) hsh).sub (h2.smul _)
  · have e1 : ∑ B ∈ tripleSplits, (L.g ^ 2 * sexticTreeDeriv ε g lam R (profileDefect ε g lam R) B x.1 + (L.g ^ 2 * L.rho - 2 * (L.g * L.tau)) * sexticTree ε g lam R B x.1) =
        runningCoupling ε g lam R ^ 2 * ∑ B ∈ tripleSplits, (sexticTreeDeriv ε g lam R (profileDefect ε g lam R) B x.1 + (massLoop ε g lam R - 2 * couplingLoop ε g lam R) * sexticTree ε g lam R B x.1) := by
      rw [mul_sum]
      refine sum_congr rfl fun B _ => ?_
      change runningCoupling ε g lam R ^ 2 * _ + (runningCoupling ε g lam R ^ 2 * massLoop ε g lam R - 2 * (runningCoupling ε g lam R * (runningCoupling ε g lam R * couplingLoop ε g lam R))) * _ = _
      ring
    rw [e1, sexticForcing]
    change _ = alphaExp ε * runningMass ε g lam R * scaledChi ε g lam R * _ - 36 * scaledChi ε g lam R * _
    rw [neg_add_eq_sub]
    congr 1
    ring

private theorem continuous_pin {m : ℕ} [NeZero m] : Continuous (pinConfig : (Fin m → Space) → Fin m → Space) := continuous_pi fun i => (continuous_apply i).sub (continuous_apply 0)

private theorem Moves.pin {m : ℕ} [NeZero m] {ν : ℝ → SignedMeasure (Fin m → Space)} (h : Moves R ν) : Moves R fun r => (ν r).map pinConfig := h.map continuous_pin continuous_pin.measurable

private theorem pair6_moves (B : Finset (Fin 6)) {η₀ : ℝ → SignedMeasure Space} {η : Fin 6 → ℝ → SignedMeasure Space} (h₀ : Moves R η₀) (h : ∀ i, Moves R (η i)) : Moves R fun r => pair6 B (η₀ r) fun i => η i r := by
  refine (Moves.tree (Fin.cons (α := fun _ => Finset (Fin 6)) Bᶜ fun i => {i}) (η := Fin.cons (α := fun _ => ℝ → SignedMeasure Space) η₀ η) fun e => ?_).congr (Eventually.of_forall fun r => ?_)
  · refine Fin.cases ?_ (fun i => ?_) e
    exacts [h₀, h i]
  · unfold pair6
    congr 1
    funext e
    refine Fin.cases ?_ (fun i => ?_) e <;> simp only [Fin.cons_zero, Fin.cons_succ]

private theorem update_moves {κ : Type*} [DecidableEq κ] {P η : ℝ → SignedMeasure Space} (hP : Moves R P) (hη : Moves R η) (j i : κ) : Moves R fun r => Function.update (fun _ : κ => P r) j (η r) i := by
  by_cases hi : i = j
  · subst hi; simpa only [Function.update_self] using hη
  · simpa only [Function.update_of_ne hi] using hP

theorem F6_moves (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) : Moves R fun r => (lateData ε g lam r).F6 := by
  have hP := P_moves hp hR hχ
  have hη := eta_moves hp hR hχ
  have hy := y_cont hp hR hχ
  have hx := x_cont hp hR hχ
  have hg := g_cont hp hR hχ
  have hM : Moves R fun r => (lateData ε g lam r).M2 := lattice_moves hR (shape_dominated hp hR hχ (n := 2) (by norm_num) rfl)
  have hT : Moves R fun r => quarticT (lateData ε g lam r).P := Moves.tree (fun i : Fin 4 => {i}) (η := fun _ r => (lateData ε g lam r).P) fun _ => hP
  have hC : Moves R fun r => latticeMeasure r (contactShape r (shapeWeight ε g lam r) : (Fin 6 → Site) → ℝ) :=
    lattice_moves hR (contact_dominated hp hR hχ (m := 6) (n := 4) (by norm_num) (by norm_num))
  have hD (B : Finset (Fin 6)) : Moves R fun r => sexticD (lateData ε g lam r).P (lateData ε g lam r).eta B :=
    (pair6_moves B hη (η := fun _ r => (lateData ε g lam r).P) fun _ => hP).add (Moves.sum univ (ν := fun j r => pair6 B (lateData ε g lam r).P (Function.update (fun _ => (lateData ε g lam r).P) j (lateData ε g lam r).eta))
      fun j _ => pair6_moves B hP (η := fun i r => Function.update (fun _ => (lateData ε g lam r).P) j (lateData ε g lam r).eta i) fun i => update_moves hP hη j i)
  have hS (B : Finset (Fin 6)) : Moves R fun r => sexticT (lateData ε g lam r).P B := pair6_moves B hP (η := fun _ r => (lateData ε g lam r).P) fun _ => hP
  have hf : ContinuousAt (fun r => alphaExp ε * (lateData ε g lam r).y * (lateData ε g lam r).x) R := (continuousAt_const.mul hy).mul hx
  have hc : ContinuousAt (fun r => (lateData ε g lam r).g ^ 2 * (lateData ε g lam r).rho - 2 * ((lateData ε g lam r).g * (lateData ε g lam r).tau)) R :=
    ((hg.pow 2).mul (rho_cont hp hR hχ)).sub (continuousAt_const.mul (hg.mul (tau_cont hp hR hχ)))
  have h1 (B : Finset (Fin 6)) : Moves R fun r => (signedJoin (latticeHeatLaw r) B (lateData ε g lam r).M2 (lateData ε g lam r).M2).map pinConfig -
      (36 * (lateData ε g lam r).g ^ 2) • (signedJoin (latticeHeatLaw r) B ((quarticT (lateData ε g lam r).P).map pinConfig) ((quarticT (lateData ε g lam r).P).map pinConfig)).map pinConfig :=
    (Moves.join hR B hM hM).pin.sub ((Moves.join hR B hT.pin hT.pin).pin.smul (continuousAt_const.mul (hg.pow 2)))
  have h2 (B : Finset (Fin 6)) : Moves R fun r => (lateData ε g lam r).g ^ 2 • (sexticD (lateData ε g lam r).P (lateData ε g lam r).eta B).map pinConfig +
      ((lateData ε g lam r).g ^ 2 * (lateData ε g lam r).rho - 2 * ((lateData ε g lam r).g * (lateData ε g lam r).tau)) • (sexticT (lateData ε g lam r).P B).map pinConfig :=
    ((hD B).pin.smul (hg.pow 2)).add ((hS B).pin.smul hc)
  have hx' : ContinuousAt (fun r => 36 * (lateData ε g lam r).x) R := continuousAt_const.mul hx
  refine ((((Moves.sum tripleSplits fun B _ => h1 B).sub (hC.smul (φ := fun _ => 1 / 2) continuousAt_const)).smul hf).sub ((Moves.sum tripleSplits fun B _ => h2 B).smul hx')).congr ?_
  filter_upwards [lt_mem_nhds hR, eventually_finite hp hR hχ] with r hr hr'
  exact (forcing_formula hp hr hr' _ rfl).2

theorem E6dot_moves (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) : Moves R fun r => (lateData ε g lam r).E6dot :=
  ((jumps_moves (law_moves hp hR hχ) (E6_moves hp hR hχ) (continuousAt_const.mul (y_cont hp hR hχ))).add
    ((E6_moves hp hR hχ).smul (continuousAt_const.sub (continuousAt_const.mul (rho_cont hp hR hχ))).neg)).add (F6_moves hp hR hχ)

/-! ### The derivatives -/

theorem P_flows (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) :
    FlowsAt R (fun r => (lateData ε g lam r).P.map displacementConfig) ((lateData ε g lam R).Pdot.map displacementConfig) := by
  have hprof : Summable fun x => |profileWeight ε g lam R x| := (profile_dominated hp hR hχ).summable.abs
  have hdef : Summable fun x => |profileDefect ε g lam R x| := (defect_dominated hp hR hχ).summable.abs
  obtain ⟨c1, c2⟩ := siteMeasure_conv (R := R) hprof (kernel_summable R)
  obtain ⟨c3, c4⟩ := siteMeasure_conv (R := R) c1 hprof
  have hD : Measurable (displacementConfig : Space → Fin 2 → Space) := measurable_displacementConfig
  have h1 := (((reads_displacement (R := R) c3).sub (reads_displacement hprof)).smul (alphaExp ε * runningMass ε g lam R)).add (reads_displacement hdef)
  rw [c4, c2, map_sub_signed _ _ hD, ← map_smul_signed _ _ hD, ← map_add_signed _ _ hD] at h1
  have hm : MomentLip R fun r (x : Fin 2 → Site) => profileWeight ε g lam r (x 1 - x 0) := by
    obtain ⟨c, hc, M, hM, h⟩ := profile_lipFamily hp hR hχ
    have hi : Function.Injective fun x : PinnedFamily Site 2 => x.1 1 - x.1 0 := fun x x' h => by
      have h0 : x.1 0 = 0 := x.2 0 rfl
      have h0' : x'.1 0 = 0 := x'.2 0 rfl
      simp only [h0, h0', sub_zero] at h
      refine Subtype.ext (funext fun i => ?_)
      fin_cases i
      exacts [h0.trans h0'.symm, h]
    have hs (x : PinnedFamily Site 2) : size x.1 ≤ (1 + c⁻¹) * Real.exp (c * siteNorm (x.1 1 - x.1 0)) := by
      have h0 : x.1 0 = 0 := x.2 0 rfl
      refine (size_le_expSize hc x).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (ciSup_le fun i => ?_) hc.le)) (add_nonneg zero_le_one (inv_nonneg.2 hc.le)))
      rw [h0, sub_zero]
      fin_cases i
      · change siteNorm (x.1 0) ≤ _
        rw [h0]
        have hz : siteToSpace 0 = 0 := by
          ext k
          simp [siteToSpace]
        rw [siteNorm, hz, norm_zero]
        exact norm_nonneg _
      · exact le_rfl
    have hc0 : 0 ≤ 1 + c⁻¹ := add_nonneg zero_le_one (inv_nonneg.2 hc.le)
    refine ⟨fun x => (1 + c⁻¹) * M (x.1 1 - x.1 0), (hM.comp_injective hi).mul_left _, ?_⟩
    filter_upwards [h] with r h x
    obtain ⟨h2, h3⟩ := h (x.1 1 - x.1 0)
    constructor
    · refine (mul_le_mul_of_nonneg_left (hs x) (abs_nonneg _)).trans ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left h2 hc0
    · refine (mul_le_mul_of_nonneg_left (hs x) (abs_nonneg _)).trans ?_
      rw [mul_left_comm, mul_left_comm |r - R|]
      exact mul_le_mul_of_nonneg_left h3 hc0
  have h2 := flowsAt_lattice hR hm (D := fun x => alphaExp ε * runningMass ε g lam R * (siteConv (siteConv (profileWeight ε g lam R) (smoothingKernel R)) (profileWeight ε g lam R) (x 1 - x 0) -
    profileWeight ε g lam R (x 1 - x 0)) + profileDefect ε g lam R (x 1 - x 0)) (fun x => (scaledFlow ε g lam R hp hR hχ).2.1 (x 1 - x 0)) h1.1
  rw [h1.2] at h2
  refine h2.congr ?_
  filter_upwards [lt_mem_nhds hR, eventually_finite hp hR hχ] with r hr hr'
  exact (reads_displacement (R := r) (profile_dominated hp hr hr').summable.abs).2.symm

private theorem jump_law (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) :
    (∀ x, 0 ≤ jumpWeight ε g lam R x) ∧ HasSum (jumpWeight ε g lam R) 1 ∧ siteMeasure R (jumpWeight ε g lam R) = signedConv (lateData ε g lam R).P (lateData ε g lam R).K := by
  have h := (runningEquations ε g lam R hp hR hχ).1
  have hK0 := FlowRunning.smoothingKernel_nonneg R
  exact ⟨Present.siteConv_nonneg h.profile.1 hK0, Present.hasSum_siteConv h.profile.1 hK0 h.profile.2 (Present.hasSum_kernel R),
    (siteMeasure_conv (R := R) (profile_dominated hp hR hχ).summable.abs (kernel_summable R)).2⟩

theorem E4_flows (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) (hs : StepMoment (jumpWeight ε g lam R)) :
    FlowsAt R (fun r => (lateData ε g lam r).E4) (lateData ε g lam R).E4dot := by
  obtain ⟨h0, h1, h2⟩ := jump_law hp hR hχ
  have h := flowsAt_jumps hR h0 h1 hs (quarticRemainder_momentLip hp hR hχ) (quarticRemainder_invariant hp hR) (forcing_dominated hp hR hχ).summable.abs (remainderEquations ε g lam R hp hR hχ).2.1
  rw [h2] at h
  exact h

theorem E6_flows (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) (hs : StepMoment (jumpWeight ε g lam R)) :
    FlowsAt R (fun r => (lateData ε g lam r).E6) (lateData ε g lam R).E6dot := by
  obtain ⟨h0, h1, h2⟩ := jump_law hp hR hχ
  have h := flowsAt_jumps (a := alphaExp ε * runningMass ε g lam R) (b := -(6 - 3 * alphaExp ε - 6 * massLoop ε g lam R)) hR h0 h1 hs (sexticRemainder_momentLip hp hR hχ) (sexticRemainder_invariant hp hR) (forcing_formula hp hR hχ _ rfl).1 fun x =>
    ((remainderEquations ε g lam R hp hR hχ).2.2 x).congr_deriv (by rw [jumpGenerator]; ring)
  rw [h2] at h
  exact h

end Phi44Eps.Proofs.Compare
