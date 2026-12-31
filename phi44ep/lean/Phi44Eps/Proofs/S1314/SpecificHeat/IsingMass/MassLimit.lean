module

public import Phi44Eps.Proofs.S1314.SpecificHeat.IsingMass.Split
public import Phi44Eps.Proofs.S9.LogZ.Box
import Phi44Eps.Proofs.S1314.SpecificHeat.IsingMass.BoxIsing
import Phi44Eps.Proofs.S1314.SpecificHeat.IsingMass.BoxPath
import Phi44Eps.Proofs.S5.GrowingSource.LocalFunctions
import Phi44Eps.Proofs.S5.GrowingSource.Main
import Phi44Eps.Proofs.S5.Limits.Parameters
import Phi44Eps.Proofs.S5.SourceLimit.Decay
import Phi44Eps.Proofs.S5.SourceLimit.Main
import Phi44Eps.Proofs.S5.Sources.Box
import Phi44Eps.Proofs.S5.Sources.KernelMoments
import Phi44Eps.Proofs.S7.FiniteFlow.Entry
import Phi44Eps.Proofs.S9.LogZ.BoxFlow
import Phi44Eps.Proofs.S9.LogZ.Cumulants
import Phi44Eps.Proofs.S9.LogZ.Jet
import Phi44Eps.Proofs.S9.LogZ.Limit
import Phi44Eps.Proofs.S9.LogZ.Majorants
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# The parameters near a bare mass, and the passage from boxes to `ℤ³`

Paper `paper/phi44eps.tex`, lines 1056 and 5163. Near a mass `λ` with `χ_R(λ) < ∞` the two-point functions at zero source decay exponentially with the same constants, and the laws `E_{R,h}` are continuous in `λ`. So the
derivatives in `λ` in boxes converge to the derivative on `ℤ³` (`hasDerivAt_lam_of_box`).
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.SpecificHeat.IsingMass

open GrowingSource LogZ

variable {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}

private theorem paramsConverge_lam (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hR : 0 < R) :
    ParamsConverge (𝓝 lam) (fun _ => ε) (fun _ => g) id (fun _ => ENNReal.ofReal R) ε g lam (ENNReal.ofReal R) := by
  refine ⟨?_, ⟨hε, hgb, ENNReal.ofReal_pos.2 hR⟩, tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds, fun _ => tendsto_id, fun hg => ?_⟩
  · by_cases hg : g = ⊤
    · filter_upwards [gt_mem_nhds (neg_pos.1 (hgb.2 hg))] with s hs
      exact ⟨hε, ⟨hgb.1, fun _ => neg_pos.2 hs⟩, ENNReal.ofReal_pos.2 hR⟩
    · exact .of_forall fun s => ⟨hε, ⟨hgb.1, fun h => absurd h hg⟩, ENNReal.ofReal_pos.2 hR⟩
  · simp only [hg, ite_true]
    exact tendsto_id

/-- The laws `E_{R,h}` are continuous in the bare mass. -/
theorem convergesLocally_lam (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) {h : Field} (hh : IsSource h) :
    ConvergesLocally (fun s => cutLaw ε g s R h) (𝓝 lam) (cutLaw ε g lam R h) := by
  obtain ⟨a, ha⟩ := hh
  intro s F hF hb
  have key := sourcedLawsConverge ε g lam (ENNReal.ofReal R) ENNReal.ofReal_lt_top ((chiTop_ofReal ε g lam hR).trans_lt hχ) ℝ (𝓝 lam) _ _ _ _ (paramsConverge_lam hε hgb hR) a 1 s F hF hb
  simp only [cutLawTop_ofReal ε g _ hR, id] at key
  refine ⟨(key.1 h ha).2, ?_, Metric.tendsto_nhds.2 fun η hη => ?_⟩
  · filter_upwards [(key.2 1 one_pos).1] with u hu
    exact (hu h ha).1
  · filter_upwards [(key.2 (η / 2) (half_pos hη)).1] with u hu
    rw [Real.dist_eq]
    exact (hu h ha).2.trans_lt (half_lt_self hη)

/-- **A compact interval of masses around `λ`** on which the susceptibility is finite and the two-point functions decay with the same constants. -/
theorem exists_lam_interval (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) :
    ∃ u v : ℝ, lam ∈ Set.Ioo u v ∧ ∃ c > (0 : ℝ), ∃ D : ℝ, 0 ≤ D ∧ ∀ s ∈ Set.Icc u v,
      cutSusceptibility ε g s R < ⊤ ∧ KernelDecay g (-s) (interactionKernel ε s (cutKernel ε R)) c D := by
  have hχ' : chiTop ε g lam (ENNReal.ofReal R) < ⊤ := (chiTop_ofReal ε g lam hR).trans_lt hχ
  set X := (chiTop ε g lam (ENNReal.ofReal R)).toReal + 1 with hX
  have hχX : chiTop ε g lam (ENNReal.ofReal R) < ENNReal.ofReal X := (ENNReal.lt_ofReal_iff_toReal_lt hχ'.ne).2 (lt_add_one _)
  have hlim : Tendsto (fun s => chiTop ε g s (ENNReal.ofReal R)) (𝓝 lam) (𝓝 (chiTop ε g lam (ENNReal.ofReal R))) :=
    ((freeLawLimitsParameters ε g lam (ENNReal.ofReal R) hχ').1 ℝ (𝓝 lam) _ _ _ _ (paramsConverge_lam hε hgb hR)).2.2.1.2.1
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 ((hlim.eventually_le_const hχX).and (paramsConverge_lam hε hgb hR).1)
  obtain ⟨c, hc, D, hD, _, H⟩ := SourceLimit.exists_pairMoment_decay R X
  refine ⟨lam - δ / 2, lam + δ / 2, ⟨by linarith, by linarith⟩, c, hc, D, hD, fun s hs => ?_⟩
  obtain ⟨h1, -, hgs, hR'⟩ := hball (y := s) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2])
  have eK : cutKernelTop ε (ENNReal.ofReal R) = cutKernel ε R := by simp [cutKernelTop, ENNReal.toReal_ofReal hR.le]
  have hJ := Sources.isInteractionKernel_cut hε s hR'
  have h2 := (H ε hε g s (ENNReal.ofReal R) hgs hR' ENNReal.ofReal_lt_top (ENNReal.toReal_ofReal hR.le).le h1).1
  rw [cutLawTop_ofReal ε g s hR] at h2
  rw [eK] at hJ
  exact ⟨(chiTop_ofReal ε g s hR).symm.trans_lt (h1.trans_lt ENNReal.ofReal_lt_top), hgs, hJ, h2⟩

variable {n : ℕ} {q : Fin n → Field}

/-- `A E[½⟨φ,Kφ⟩] + B E[⟨h,φ⟩ + n]`, through the cumulants with the `⟨q_i,φ⟩`. -/
@[expose] noncomputable def massSide (K : Site → ℝ) (A B : ℝ) (h : Field) (μ : Measure Field) (q : Fin n → Field) : ℝ :=
  A * ((1 / 2) * ∑' p : Site × Site, K (p.1 - p.2) * pairCum μ p.1 p.2 q) + B * (n * logZDeriv μ q + ∑' x, h x * logZDeriv μ (Fin.snoc (α := fun _ => Field) q (Pi.single x 1)))

section Convergence

variable {ι : Type*} {f : Filter ι} {μ : ι → Measure Field} {ν : Measure Field} {K : Site → ℝ}

private theorem tendsto_logZDeriv (hμ : ConvergesLocally μ f ν) {n : ℕ} {u : Fin n → Field} (hu : ∀ i, (u i).support.Finite) :
    Tendsto (fun i => logZDeriv (μ i) u) f (𝓝 (logZDeriv ν u)) := tendsto_jointCumulant (fun k => isLocal_fieldPairing (hu k)) hμ

private theorem tendsto_pairCum (hμ : ConvergesLocally μ f ν) (hq : ∀ i, (q i).support.Finite) (y z : Site) : Tendsto (fun i => pairCum (μ i) y z q) f (𝓝 (pairCum ν y z q)) :=
  tendsto_jointCumulant (F := Fin.cons (α := fun _ => Field → ℝ) (fun φ => φ y * φ z) fun i φ => fieldPairing (q i) φ)
    (Fin.cases ((isLocal_apply y).mul (isLocal_apply z)) fun k => isLocal_fieldPairing (hq k)) hμ

private theorem tendsto_massSide (hμ : ConvergesLocally μ f ν) (hq : ∀ i, (q i).support.Finite) (h : Field) {As Bs : ι → ℝ} {A B : ℝ} (hA : Tendsto As f (𝓝 A)) (hB : Tendsto Bs f (𝓝 B))
    {M : Site × Site → ℝ} (hM : Summable M) (hb : ∀ᶠ i in f, ∀ p : Site × Site, |K (p.1 - p.2) * pairCum (μ i) p.1 p.2 q| ≤ M p)
    {M' : Site → ℝ} (hM' : Summable M') (hb' : ∀ᶠ i in f, ∀ x, |h x * logZDeriv (μ i) (Fin.snoc (α := fun _ => Field) q (Pi.single x 1))| ≤ M' x) :
    Tendsto (fun i => massSide K (As i) (Bs i) h (μ i) q) f (𝓝 (massSide K A B h ν q)) :=
  (hA.mul ((tendsto_tsum_of_dominated_convergence hM (fun p => (tendsto_pairCum hμ hq p.1 p.2).const_mul _) hb).const_mul _)).add
    (hB.mul (((tendsto_logZDeriv hμ hq).const_mul _).add (tendsto_tsum_of_dominated_convergence hM'
      (fun x => (tendsto_logZDeriv hμ (forall_snoc (P := fun v => v.support.Finite) hq (finite_support_single x))).const_mul _) hb')))

private theorem abs_massSide_le {h : Field} {A B a b L : ℝ} (hA : |A| ≤ a) (hB : |B| ≤ b) (hL : |logZDeriv ν q| ≤ L)
    {M : Site × Site → ℝ} (hM : Summable M) (hb : ∀ p : Site × Site, |K (p.1 - p.2) * pairCum ν p.1 p.2 q| ≤ M p)
    {M' : Site → ℝ} (hM' : Summable M') (hb' : ∀ x, |h x * logZDeriv ν (Fin.snoc (α := fun _ => Field) q (Pi.single x 1))| ≤ M' x) :
    |massSide K A B h ν q| ≤ a * ((1 / 2) * ∑' p, M p) + b * (n * L + ∑' x, M' x) := by
  have h1 : |∑' p : Site × Site, K (p.1 - p.2) * pairCum ν p.1 p.2 q| ≤ ∑' p, M p := (Real.norm_eq_abs _).symm.le.trans (tsum_of_norm_bounded hM.hasSum hb)
  have h2 : |∑' x, h x * logZDeriv ν (Fin.snoc (α := fun _ => Field) q (Pi.single x 1))| ≤ ∑' x, M' x := (Real.norm_eq_abs _).symm.le.trans (tsum_of_norm_bounded hM'.hasSum hb')
  have h3 : |(1 / 2) * ∑' p : Site × Site, K (p.1 - p.2) * pairCum ν p.1 p.2 q| ≤ (1 / 2) * ∑' p, M p := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact mul_le_mul_of_nonneg_left h1 (by norm_num)
  have h4 : |(n : ℝ) * logZDeriv ν q + ∑' x, h x * logZDeriv ν (Fin.snoc (α := fun _ => Field) q (Pi.single x 1))| ≤ n * L + ∑' x, M' x := by
    refine (abs_add_le _ _).trans (add_le_add ?_ h2)
    rw [abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg _)
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
  · exact mul_le_mul hA h3 (abs_nonneg _) ((abs_nonneg _).trans hA)
  · exact mul_le_mul hB h4 (abs_nonneg _) ((abs_nonneg _).trans hB)

end Convergence

section Majorants

variable {c D k A : ℝ}

/-- The majorant of the terms with two sites. -/
private theorem exists_pair_majorant (hc : 0 < c) (hD : 0 ≤ D) (hk : 0 < k) (hA : 0 ≤ A) (hn : 1 ≤ n) (hq : ∀ i, (q i).support.Finite) (a : ℝ) :
    ∃ M : Site × Site → ℝ, Summable M ∧ ∀ (g : ℝ≥0∞) (b : ℝ) (J : Site → ℝ) (Λ : Finset Site) (h : Field), KernelDecay g b J c D → HasGrowth a 1 h →
      ∀ K : Site → ℝ, (∀ z, |K z| ≤ A * Real.exp (-(k * siteNorm z))) → ∀ p : Site × Site, |K (p.1 - p.2) * pairCum (boxLaw g b J Λ h) p.1 p.2 q| ≤ M p := by
  obtain ⟨M, hM, hMb⟩ := exists_trace_majorant hc hD hk hA hn hq
  choose M' hM' hMb' using exists_drift_majorant hc hD hk hA hn hq a
  refine ⟨fun p => M p + ∑ I, M' I p, hM.add (summable_sum fun I _ => hM' I), fun g b J Λ h hJ ha K hK p => ?_⟩
  have e : K (p.1 - p.2) * pairCum (boxLaw g b J Λ h) p.1 p.2 q = LogZ.traceTerm K (boxLaw g b J Λ h) q p + ∑ I, LogZ.driftTerm K (boxLaw g b J Λ h) q I p := by
    simp only [pairCum_eq (Sources.hasExpMoments_boxLaw hJ.1.1 b J Λ h) hq, mul_add, mul_sum, LogZ.traceTerm, LogZ.driftTerm, mul_assoc]
  rw [e]
  exact (abs_add_le _ _).trans (add_le_add (hMb g b J Λ h hJ K hK p) ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun I _ => hMb' I g b J Λ h hJ ha K hK p)))

/-- The majorant of the terms with the source. -/
private theorem exists_source_majorant (hc : 0 < c) (hD : 0 ≤ D) (hn : 1 ≤ n) (hq : ∀ i, (q i).support.Finite) (a : ℝ) :
    ∃ M : Site → ℝ, Summable M ∧ ∀ (g : ℝ≥0∞) (b : ℝ) (J : Site → ℝ) (Λ : Finset Site) (h : Field), KernelDecay g b J c D → HasGrowth a 1 h →
      ∀ x : Site, |h x * logZDeriv (boxLaw g b J Λ h) (Fin.snoc (α := fun _ => Field) q (Pi.single x 1))| ≤ M x := by
  obtain ⟨κ, hκ, C, hC, H⟩ := exists_decay_one hc hD hn hq
  refine ⟨fun x => |a| * C * (Real.exp (-(κ * siteNorm x)) * (1 + siteNorm x) ^ 1), (SourceLimit.summable_exp_mul_pow hκ 1).mul_left _, fun g b J Λ h hJ ha x => ?_⟩
  have h0 : 0 ≤ siteNorm x := norm_nonneg _
  have h1 : |h x| ≤ |a| * (1 + siteNorm x) ^ 1 := (ha x).trans (mul_le_mul_of_nonneg_right (le_abs_self a) (by positivity))
  rw [abs_mul]
  refine (mul_le_mul h1 (H g b J Λ h hJ x) (abs_nonneg _) (by positivity)).trans_eq (by ring)

/-- The value is linear in the last direction. -/
private theorem logZDeriv_snoc_sum {μ : Measure Field} (hμ : HasExpMoments μ) {m : ℕ} {u : Fin m → Field} (hu : ∀ i, (u i).support.Finite) {w : Field} (hw : w.support.Finite) :
    logZDeriv μ (Fin.snoc (α := fun _ => Field) u w) = ∑ x : hw.toFinset, w x * logZDeriv μ (Fin.snoc (α := fun _ => Field) u (Pi.single x.1 1)) := by
  have e : fieldPairing w = fun φ => ∑ x : hw.toFinset, w x * fieldPairing (Pi.single x.1 1 : Field) φ := funext fun φ => by
    rw [fieldPairing_eq_support hw, linearSum, ← sum_coe_sort hw.toFinset]
    exact sum_congr rfl fun x _ => by rw [fieldPairing_single]
  simp only [logZDeriv_snoc]
  rw [e]
  refine FiniteFlow.jointCumulant_sum_entry _ _ _ _ fun x B => (isLocal_prod B fun o => ?_).integrable hμ
  rcases o with _ | i
  · exact isLocal_fieldPairing (finite_support_single _)
  · exact isLocal_fieldPairing (hu i)

/-- A bound of a derivative of `log Z`, uniform in the box and in the parameters. -/
private theorem exists_value_bound (hc : 0 < c) (hD : 0 ≤ D) (hn : 1 ≤ n) (hq : ∀ i, (q i).support.Finite) (a : ℝ) :
    ∃ L : ℝ, ∀ (g : ℝ≥0∞) (b : ℝ) (J : Site → ℝ) (Λ : Finset Site) (h : Field), KernelDecay g b J c D → HasGrowth a 1 h → |logZDeriv (boxLaw g b J Λ h) q| ≤ L := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hu (i : Fin m) := hq i.castSucc
  have key : ∃ B : Site → ℝ, ∀ (g : ℝ≥0∞) (b : ℝ) (J : Site → ℝ) (Λ : Finset Site) (h : Field), KernelDecay g b J c D → HasGrowth a 1 h →
      ∀ x : Site, |logZDeriv (boxLaw g b J Λ h) (Fin.snoc (α := fun _ => Field) (fun i : Fin m => q i.castSucc) (Pi.single x 1))| ≤ B x := by
    rcases Nat.eq_zero_or_pos m with hm | hm
    · obtain ⟨C, -, H⟩ := exists_mean_bound hD hc le_rfl a hm fun i : Fin m => q i.castSucc
      exact ⟨_, fun g b J Λ h hJ ha x => H g b J Λ h hJ ha x⟩
    · obtain ⟨κ, -, C, -, H⟩ := exists_decay_one hc hD hm hu
      exact ⟨_, fun g b J Λ h hJ _ x => H g b J Λ h hJ x⟩
  obtain ⟨B, hB⟩ := key
  refine ⟨∑ x : (hq (Fin.last m)).toFinset, |q (Fin.last m) x| * B x, fun g b J Λ h hJ ha => ?_⟩
  have e : q = Fin.snoc (α := fun _ => Field) (fun i : Fin m => q i.castSucc) (q (Fin.last m)) := (Fin.snoc_init_self (α := fun _ => Field) q).symm
  refine (congrArg abs ((congrArg (logZDeriv (boxLaw g b J Λ h)) e).trans (logZDeriv_snoc_sum (Sources.hasExpMoments_boxLaw hJ.1.1 b J Λ h) hu (hq _)))).trans_le ?_
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hB g b J Λ h hJ ha x) (abs_nonneg _)

end Majorants

/-- **From the boxes to `ℤ³`.** If in every box the derivative in `λ` is `massSide K A(λ) B(λ)`, then this holds on `ℤ³`. -/
theorem hasDerivAt_lam_of_box (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) {h : Field} (hh : IsSource h)
    (hn : 1 ≤ n) (hq : ∀ i, (q i).support.Finite) {K : Site → ℝ} {k κ : ℝ} (hk : 0 < k) (hκ : 0 ≤ κ) (hK : ∀ z, |K z| ≤ κ * Real.exp (-(k * siteNorm z))) {A B : ℝ → ℝ}
    (hA : ∀ s, IsFerroParam g (-s) → ContinuousAt A s) (hB : ∀ s, IsFerroParam g (-s) → ContinuousAt B s)
    (hbox : ∀ s, IsFerroParam g (-s) → ∀ Λ : Finset Site, HasDerivAt (fun s => logZDeriv (boxLaw g (-s) (interactionKernel ε s (cutKernel ε R)) Λ h) q)
      (massSide K (A s) (B s) h (boxLaw g (-s) (interactionKernel ε s (cutKernel ε R)) Λ h) q) s) :
    HasDerivAt (fun s => logZDeriv (cutLaw ε g s R h) q) (massSide K (A lam) (B lam) h (cutLaw ε g lam R h) q) lam := by
  obtain ⟨u, v, huv, c, hc, D, hD, H⟩ := exists_lam_interval hε hgb hR hχ
  obtain ⟨a, ha⟩ := id hh
  obtain ⟨M, hM, hMb⟩ := exists_pair_majorant hc hD hk hκ hn hq a
  obtain ⟨M', hM', hMb'⟩ := exists_source_majorant hc hD hn hq a
  obtain ⟨L, hL⟩ := exists_value_bound hc hD hn hq a
  obtain ⟨A₀, hA₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := A) fun s (hs : s ∈ Set.Icc u v) => (hA s (H s hs).2.1).continuousWithinAt
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := B) fun s (hs : s ∈ Set.Icc u v) => (hB s (H s hs).2.1).continuousWithinAt
  have hbx {s : ℝ} (hs : s ∈ Set.Icc u v) : ConvergesLocally (fun m => boxLaw g (-s) (interactionKernel ε s (cutKernel ε R)) (box m) h) atTop (cutLaw ε g s R h) :=
    (cutLaw_exists hε (H s hs).2.1 hR (H s hs).1 hh).1.2
  have hb1 {s : ℝ} (hs : s ∈ Set.Icc u v) (m : ℕ) := hMb g (-s) _ (box m) h (H s hs).2 ha K hK
  have hb2 {s : ℝ} (hs : s ∈ Set.Icc u v) (m : ℕ) := hMb' g (-s) _ (box m) h (H s hs).2 ha
  have hc1 {s : ℝ} (hs : s ∈ Set.Icc u v) (p : Site × Site) : |K (p.1 - p.2) * pairCum (cutLaw ε g s R h) p.1 p.2 q| ≤ M p :=
    le_of_tendsto' ((tendsto_pairCum (hbx hs) hq _ _).const_mul _).abs fun m => hb1 hs m p
  have hc2 {s : ℝ} (hs : s ∈ Set.Icc u v) (x : Site) : |h x * logZDeriv (cutLaw ε g s R h) (Fin.snoc (α := fun _ => Field) q (Pi.single x 1))| ≤ M' x :=
    le_of_tendsto' ((tendsto_logZDeriv (hbx hs) (forall_snoc (P := fun v => v.support.Finite) hq (finite_support_single x))).const_mul _).abs fun m => hb2 hs m x
  refine hasDerivAt_of_bounded_limit (u := u) (v := v) (F := fun m s => logZDeriv (boxLaw g (-s) (interactionKernel ε s (cutKernel ε R)) (box m) h) q)
    (f := fun m s => massSide K (A s) (B s) h (boxLaw g (-s) (interactionKernel ε s (cutKernel ε R)) (box m) h) q) (φ := fun s => massSide K (A s) (B s) h (cutLaw ε g s R h) q)
    (fun m s hs => hbox s (H s hs).2.1 (box m)) (fun m s hs => abs_massSide_le (hA₀ s hs) (hB₀ s hs) (hL g (-s) _ (box m) h (H s hs).2 ha) hM (hb1 hs m) hM' (hb2 hs m))
    (fun s hs => tendsto_logZDeriv (hbx hs) hq)
    (fun s hs => tendsto_massSide (hbx hs) hq h tendsto_const_nhds tendsto_const_nhds hM (.of_forall (hb1 hs)) hM' (.of_forall (hb2 hs))) (fun s hs => ?_) huv
  have hconv : ConvergesLocally (fun t => cutLaw ε g t R h) (𝓝[Set.Icc u v] s) (cutLaw ε g s R h) := fun S F hF hb => by
    obtain ⟨h1, h2, h3⟩ := convergesLocally_lam hε (H s hs).2.1 hR (H s hs).1 hh S F hF hb
    exact ⟨h1, h2.filter_mono nhdsWithin_le_nhds, h3.mono_left nhdsWithin_le_nhds⟩
  exact tendsto_massSide hconv hq h (hA s (H s hs).2.1).continuousWithinAt (hB s (H s hs).2.1).continuousWithinAt hM (eventually_mem_nhdsWithin.mono fun t ht => hc1 ht) hM'
    (eventually_mem_nhdsWithin.mono fun t ht => hc2 ht)

end Phi44Eps.Proofs.SpecificHeat.IsingMass
