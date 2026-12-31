module

public import Phi44.Statements.S9.ExtremalMeasures
public import Phi44.Statements.Foundations.Fnd.GPPS.Magnetisation
import Phi44.Proofs.Foundations.GPPS.Mag.Walk
import Phi44.Proofs.Foundations.GPPS.Mag.Ghost
import Phi44.Proofs.Foundations.GPPS.Mag.ExteriorEscape
import Phi44.Proofs.Foundations.GPPS.Mag.CurrentShift
import Phi44.Proofs.Foundations.GPPS.Mag.Transfer
import all Phi44.Proofs.Foundations.GPPS.Switch.FiniteMass
import all Phi44.Proofs.Foundations.GPPS.Cluster.Weight

/-! # The GPPS magnetisation criterion

GPPS Theorem 1.2, second part. The finite comparison (6.1), source
replacement from Proposition 6.3, and Lemma 6.6 suffice for the
magnetisation predicate used at phi44.tex line 2898.
-/

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace Phi44.Proofs

open Phi44.GPPS GPPSMag GPPSLimit GPPSCluster GPPSPerc

private theorem count_le_degree {n : Current (Option Site)} {e : Edge (Option Site)}
    {x : Site} (hx : some x ∈ e) (hd : ¬ e.IsDiag) :
    n e ≤ degree n (some x) := by
  classical
  by_cases hn : n e = 0
  · simp [hn]
  unfold degree Finsupp.sum
  have hh := Finset.single_le_sum (f := fun f =>
    if some x ∈ f ∧ ¬ f.IsDiag then n f else 0) (fun _ _ => Nat.zero_le _)
    (Finsupp.mem_support_iff.mpr hn)
  rw [ite_eq_left ⟨hx, hd⟩] at hh
  refine hh.trans_eq (Finset.sum_congr rfl fun f _ => ?_)
  dsimp only
  split_ifs <;> rfl

private theorem degree_le_total (d : Current (Option Site)) (x : Site) :
    degree d (some x) ≤ ∑ e ∈ d.support, d e := by
  classical
  unfold degree Finsupp.sum
  apply Finset.sum_le_sum
  intro e _
  dsimp only
  split <;> omega

private theorem block_length {g lam : ℝ} {U : Finset Site} {ghost : Bool}
    {K : Edge (Option Site) → ℝ≥0} {n : Current (Option Site)}
    (hn : currentWeight g lam U ghost K 0 n ≠ 0) (x : Site) :
    (portList U n 0 x).length = degree n (some x) := by
  apply Phi44.Proofs.GPPS.Switch.length_ports
  intro e he z hz
  cases z with
  | none => exact True.intro
  | some z => exact Phi44.Proofs.GPPS.Switch.current_endpoint hn he _ hz

private theorem supported_incident {g lam : ℝ} {U : Finset Site} {η : Field}
    {ghost : Bool} {A : Moment Site} {n : Current (Option Site)}
    (hn : currentWeight g lam U ghost (latticeCoupling U η) A n ≠ 0)
    {z : Site} (hNbr : latticeNeighbours z ⊆ U) {v : Option Site}
    (hcount : n s(some z, v) ≠ 0) : ∃ t ∈ latticeNeighbours z, v = some t := by
  classical
  have hi : s(some z, v) ∈ latticeIncident z := by
    by_contra hb
    have hc := incident_coupling_zero η z hNbr v hb
    have hcut : cutCoupling (latticeCoupling U η) U ghost s(some z, v) = 0 := by
      simp [cutCoupling, hc]
    have hbond : bondWeight (cutCoupling (latticeCoupling U η) U ghost) n = 0 := by
      refine Finsupp.prod_eq_zero_iff.mpr ⟨_, Finsupp.mem_support_iff.mpr hcount, ?_⟩
      split_ifs
      · rfl
      · simp [hcut, zero_pow hcount]
    exact hn (by simp [currentWeight, hbond])
  obtain ⟨t, ht, he⟩ := Finset.mem_image.mp hi
  refine ⟨t, ht, ?_⟩
  rcases Sym2.eq_iff.mp he with he | he
  · exact he.2.symm
  · exact (he.2.trans he.1).symm

private theorem percolation_of_gap (h1 : GPPSCurrentExpansion.Stmt)
    (h2 : GPPSTangledSwitching.Stmt) (h3 : GPPSPositivityOfTanglings.Stmt)
    {g lam : ℝ} (hg : 0 < g) {ρ : TanglingFamily} (hρ : IsTanglingLimit g lam ρ)
    {P : Measure (TangledPair Site)} (hP : IsMixedCurrentLimit g lam ρ P)
    (hm : current_events_measurable) (hMix : IsTangledMixing P)
    (hSup : ∀ᵐ q ∂P, HasLatticeSupport q) {γ ν : Measure Field}
    (hγ : ConvergesLocallyWithMoments (fun r => specification g lam 0 (box r) (plusBoundary r)) γ)
    (hν : IsFreeState g lam ν) {x y : Site} (hne : x ≠ y)
    (hGap : (∫ φ, φ x * φ y ∂ν) < ∫ φ, φ x * φ y ∂γ) :
    0 < P (ReachesInfinity 0) := by
  classical
  obtain ⟨b, hx, hy⟩ := ((eventually_mem_box x).and (eventually_mem_box y)).exists
  let S := box b
  let A := pairMoment x y
  have hA (z : Site) (hz : z ∉ S) : A z = 0 :=
    pairMoment_zero (fun e => hz (e.symm ▸ hx)) (fun e => hz (e.symm ▸ hy))
  obtain ⟨d, hd, hpar⟩ := exists_walk_current hx hy
  let L : ℕ := ∑ e ∈ d.support, d e
  have hEnds (e : Edge (Option Site)) (he : e ∈ d.support) (z : Site) (hz : some z ∈ e) : z ∈ S := by
    obtain ⟨u, hu, v, hv, _, rfl⟩ := hd e he
    rcases Sym2.mem_iff.mp hz with he | he
    · exact Option.some.inj he ▸ hu
    · exact Option.some.inj he ▸ hv
  have hout (z : Site) (hz : z ∉ S) (v : Option Site) : d s(some z, v) = 0 := by
    by_contra h
    exact hz (hEnds _ (Finsupp.mem_support_iff.mpr h) _ (Sym2.mem_mk_left _ _))
  have hdBound (z : Site) : degree d (some z) ≤ L := degree_le_total d z
  have hdeg (z : Site) : A z ≤ degree d (some z) ∧ degree d (some z) % 2 = A z % 2 ∧
      degree d (some z) - A z ≤ (if z ∈ S then 2 * L else 0) := by
    have hpar' : degree d (some z) % 2 = A z % 2 := hpar z
    have hl := hdBound z
    have hA1 : A z ≤ 1 := by
      by_cases hzx : z = x <;> by_cases hzy : z = y
      · exact (hne (hzx.symm.trans hzy)).elim
      all_goals simp [A, pairMoment, hzx, hzy, hne, hne.symm]
    refine ⟨by omega, hpar', ?_⟩
    by_cases hz : z ∈ S
    · simp only [hz, ite_true]
      omega
    · have hzero : degree d (some z) = 0 := by
        unfold degree Finsupp.sum
        refine Finset.sum_eq_zero fun e he => ite_eq_right fun h => hz (hEnds e he z h.1)
      simp [hz, hzero]
  obtain ⟨c, hc, hgap⟩ := eventual_normalized_gap h1 h2 hg hρ hγ hν x y hGap
  obtain ⟨M, hM⟩ := eventual_cutoff_mass h1 hg hρ hγ hν S hA hc hgap
  obtain ⟨κ, hκpos, hκ⟩ := h3 g hg lam (M + L)
  let : IsProbabilityMeasure (singleLaw g lam) := (h1 g hg lam).1
  have hmom := (h1 g hg lam).2.1
  have hmom2 := even_moment_pos hmom 1
  let c₀ : ℝ≥0 := min 1 ⟨singleMoment g lam 2, hmom2.le⟩
  have hc₀ : 0 < c₀ := lt_min zero_lt_one hmom2
  have hc₁ : c₀ ≤ 1 := min_le_left _ _
  have hc₂ : (c₀ : ℝ) ≤ singleMoment g lam 2 := min_le_right (1 : ℝ≥0) _
  let a := (((M + L).factorial : ℝ≥0∞)⁻¹) ^ d.support.card * (c₀ : ℝ≥0∞) ^ (L * S.card)
  have ha : a ≠ 0 := by
    unfold a
    exact mul_ne_zero (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)))
      (pow_ne_zero _ (by exact_mod_cast hc₀.ne'))
  let δ := (a * (κ : ℝ≥0∞) ^ S.card) * ENNReal.ofReal (c / 2)
  have hδ : 0 < δ := by
    unfold δ
    exact ENNReal.mul_pos (mul_ne_zero ha (pow_ne_zero _ (by exact_mod_cast hκpos.ne')))
      (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  apply percolation_of_escape hP hm hSup hMix (box (b + 1)) (b + 1) hδ
  intro s
  filter_upwards [hM, eventually_ge_atTop (b + s + 3)] with r hr hbr
  let U := box r
  let K := latticeCoupling U (plusBoundary r)
  have hSU : S ⊆ U := box_mono (by omega)
  refine (mul_le_mul_right hr (a * (κ : ℝ≥0∞) ^ S.card)).trans
    (transfer_cutoff_sum hρ r hSU d ha (hκ ρ hρ)
      (fun z hz => ⟨hA z hz, hout z hz⟩) (escapeThrough_measurable hm _ _ _) ?_)
  intro U' K' n m hnm hn hmf
  have hloc (z : Site) (hz : z ∈ S) : degree n (some z) + degree m (some z) ≤ M :=
    (Finset.single_le_sum (f := fun t => degree n (some t) + degree m (some t))
      (fun _ _ => Nat.zero_le _) hz).trans hnm
  have hb : a * currentWeight g lam U true K A n ≤ currentWeight g lam U true K 0 (n + d) := by
    apply currentWeight_shift_lower hmom hc₂ hc₁ hSU
    · intro e he
      obtain ⟨u, hu, v, hv, huv, rfl⟩ := hd e he
      have hdiag : ¬ (s(some u, some v) : Edge (Option Site)).IsDiag :=
        fun h => ne_of_mem_latticeNeighbours huv (Option.some.inj (Sym2.mk_isDiag_iff.mp h))
      exact ⟨hdiag, neighbour_cut_ge_one (hSU hu) (hSU hv) huv (plusBoundary r) true,
        Nat.add_le_add ((count_le_degree (Sym2.mem_mk_left _ _) hdiag).trans (by have := hloc u hu; omega))
          ((count_le_degree (Sym2.mem_mk_left _ _) hdiag).trans (hdBound u))⟩
    · intro z
      obtain ⟨h1, h2, h3⟩ := hdeg z
      refine ⟨h1, h2, ?_⟩
      by_cases hz : z ∈ S
      · simpa only [hz, ite_true] using h3
      · simpa only [hz, ite_false, mul_zero] using h3
  have hn' : currentWeight g lam U true K 0 (n + d) ≠ 0 :=
    ((bot_lt_iff_ne_bot.mpr (mul_ne_zero ha hn)).trans_le hb).ne'
  refine ⟨hb, ?_, ?_⟩
  · intro z hz
    rw [block_length hn', block_length hmf, GPPSCluster.degree_add]
    have h := hloc z hz
    have hh := hdBound z
    omega
  · intro τ υ hτ hbad hmat
    apply Set.mem_iInter.mpr
    intro i
    have hpi := sourced_reaches_ghost h2 hg hρ (hSU hx) (hSU hy) hne τ hn hmf hτ hbad
    have hNbr (z : Site) (hz : z ∈ box (b + 1 + (i : ℕ) + 1)) : latticeNeighbours z ⊆ U := by
      intro t ht
      exact box_mono (by omega) (neighbour_box_succ hz ht)
    refine ghost_path_escape (b := b) (s := b + 1 + (i : ℕ)) (by omega) hx hA ?_ ?_ hmat hpi
    · intro z hz c v hcount
      cases c
      · exact supported_incident hn (hNbr z hz) hcount
      · exact supported_incident hmf (hNbr z hz) hcount
    · intro z hz c v
      cases c
      · change n _ = (n + d) _
        rw [Finsupp.add_apply, hout z hz, add_zero]
      · rfl

/-- GPPS Theorem 1.2, second part, in its magnetisation form. -/
public theorem gppsMagnetisation_of (h1 : Phi44.GPPSCurrentExpansion.Stmt)
    (h2 : Phi44.GPPSTangledSwitching.Stmt) (h3 : Phi44.GPPSPositivityOfTanglings.Stmt)
    (h4 : Phi44.GPPSMixedCurrentLimit.Stmt) (h5 : Phi44.GPPSPercolationBoundsFreeCorrelation.Stmt)
    (h6 : Phi44.ExtremalMeasures.Stmt) : Phi44.GPPSMagnetisation.Stmt := by
  intro g hg lam ν hν hSmall γ hγ
  obtain ⟨ρ, hρ⟩ := (h2 g hg lam).2.2.1
  obtain ⟨_, hPlus, hm, hLimit⟩ := h4 g hg lam
  obtain ⟨⟨P, hP⟩, hSupport⟩ := hLimit ρ hρ
  obtain ⟨hMix, hSup, _⟩ := hSupport P hP
  have hγinv := ((h6 g hg lam).2.2.2.1 γ hγ).1
  have hγlim := hPlus γ hγ
  by_contra hne
  let m := ∫ φ, φ 0 ∂γ
  have hm2 : 0 < m * m := mul_self_pos.mpr hne
  have hsmall' : ∃ᶠ y : Site in cofinite,
      |∫ φ, φ 0 * φ y ∂ν| ≤ m * m / 2 := hSmall _ (by positivity)
  have hevent : ∀ᶠ y : Site in cofinite, y ≠ 0 := eventually_cofinite_ne 0
  obtain ⟨y, hfree, hy⟩ := (hsmall'.and_eventually hevent).exists
  have hplus := plus_two_point_lower h1 h2 hg hρ hγlim 0 y
  rw [mean_eq_origin hγinv y] at hplus
  have hGap : (∫ φ, φ 0 * φ y ∂ν) < ∫ φ, φ 0 * φ y ∂γ :=
    ((le_abs_self _).trans hfree).trans_lt ((half_lt_self hm2).trans_le hplus)
  have hperc := percolation_of_gap h1 h2 h3 hg hρ hP hm hMix
    (hSup.mono fun _ h => h.1) hγlim hν hy.symm hGap
  obtain ⟨c, hc, hb⟩ := h5 g hg lam ρ hρ P hP ν hν 0 hperc
  obtain ⟨z, hz⟩ := (hSmall (c / 2) (by positivity)).exists
  exact ((hb z).trans ((le_abs_self _).trans hz)).not_gt (half_lt_self hc)

end Phi44.Proofs
