module

public import SigmaModel.Proofs.Join.Lattice.Drift
public import SigmaModel.Proofs.Join.Lattice.Weights
public import SigmaModel.Proofs.Join.Lattice.Finish
public import SigmaModel.Statements.Join.LocalPaths
public import SigmaModel.Proofs.Join.Walk.Weighted
public import SigmaModel.Proofs.Join.Variation.Bond
public import SigmaModel.Proofs.Join.Cutoff.BoxShells
public import SigmaModel.Proofs.Join.Cutoff.LogCutoff
public import SigmaModel.Proofs.Join.Cutoff.TimeWeight
public import SigmaModel.Proofs.Join.PathCalculus.ShortArcs
public import SigmaModel.Proofs.Join.PathCalculus.Calculus

/-!
# JoinRingOrRelease, L2 (P2:L4158–4368).
Choose the radius using the logarithmic taper, run the weighted walk, and
either release energy or complete the ring by arcs. Adapted from this
project's earlier development.
-/

public section

namespace SigmaModel

open Compact JoinLatticeProof

private theorem ring_initial {p : ℕ} {Q S : Finset (Site p p)} (hS : S ⊆ Q)
    (q : Config (Site p p) 3) (c : Sph 3) (lam ν T pw : ℝ)
    (χ k : Site p p → ℝ)
    (hν : lam * ν ≤ 1 / 4)
    (hcost : lam * Real.sqrt 2 * ∑ x ∈ Q, k x * joinTimeWeight (χ x) T ≤ 1 / 8)
    (hring : Real.sqrt 2 * (S.card * pw * Real.exp (-T)) ≤ 1 / 8)
    (hμ : ∀ x ∈ Q, 0 ≤ lam * k x * joinTimeWeight (χ x) T +
      (if x ∈ S then pw else 0) * Real.exp (-T)) :
    joinPotential Q c q q lam ν T (fun x t =>
      lam * k x * joinTimeWeight (χ x) t +
        (if x ∈ S then pw else 0) * Real.exp (-t)) ≤ 1 / 2 := by
  classical
  let μ : Site p p → ℝ → ℝ := fun x t =>
    lam * k x * joinTimeWeight (χ x) t + (if x ∈ S then pw else 0) * Real.exp (-t)
  change joinPotential Q c q q lam ν T μ ≤ 1 / 2
  unfold joinPotential
  rw [sub_self, zero_add]
  have h1 : ∑ x ∈ Q, μ x T * Real.sqrt (joinDefect c (q x)) ≤
      ∑ x ∈ Q, μ x T * Real.sqrt 2 :=
    Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (sqrt_defect c (q x)).2 (hμ x hx)
  have h2 : ∑ x ∈ Q, μ x T * Real.sqrt 2 =
      lam * Real.sqrt 2 * ∑ x ∈ Q, k x * joinTimeWeight (χ x) T +
        Real.sqrt 2 * (S.card * pw * Real.exp (-T)) := by
    have h3 : ∑ x ∈ Q, (if x ∈ S then pw else 0) * Real.exp (-T) =
        S.card * pw * Real.exp (-T) := by
      rw [← Finset.sum_mul, Finset.sum_ite_mem, Finset.inter_eq_right.2 hS,
        Finset.sum_const, nsmul_eq_mul]
    rw [← h3, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by simp only [μ]; ring
  rw [h2] at h1
  linarith

private theorem ring_end (hs : JoinShortArcs.Stmt) (hc : JoinPathCalculus.Stmt)
    {p : ℕ} {Q₀ Q P S : Finset (Site p p)} (hp : p = 0 ∨ 3 ≤ p)
    (hSP : S ⊆ P) (hPQ : P ⊆ Q₀) (hQ : Q₀ ⊆ Q)
    {q v : Config (Site p p) 3} (c : Sph 3) {L d α ν : ℝ} (hα : 0 < α)
    (hd : 0 < d) (hν : 0 < ν) (hcost : 8 * S.card * d ≤ α / 4)
    {μ : Site p p → ℝ → ℝ}
    (hpath : JoinPath Q₀ P q v L (energyOn 1 Q₀ q + 3 / 4 * α - ν))
    (hE : joinPotential Q₀ c q v α⁻¹ ν 0 μ ≤ 3 / 4)
    (hμ : ∀ x ∈ Q₀, 0 ≤ μ x 0)
    (hweight : ∀ x ∈ S, μ x 0 = Real.pi / d) :
    ∃ w : Config (Site p p) 3,
      JoinPath Q P q w (L + d) (energyOn 1 Q q + α) ∧
      (energyOn 1 Q w ≤ energyOn 1 Q q - ν ∨ ∀ x ∈ S, w x = c) := by
  have hv := path_end hpath
  by_cases hrel : energyOn 1 Q₀ v ≤ energyOn 1 Q₀ q - ν
  · have hwide : JoinPath Q₀ P q v (L + d) (energyOn 1 Q₀ q + α) :=
      (hc p Q₀ P q v v L _ _ _).2.2 hpath (by linarith) (by linarith) P (by rfl)
    refine ⟨v, path_transfer hPQ hQ hwide, Or.inl ?_⟩
    linarith [energy_transfer hPQ hQ hv.2]
  · have hsmall : ∀ x ∈ S, InnerProductGeometry.angle (v x : Amb 3) (c : Amb 3) ≤ d := by
      intro x hx
      exact angle_bound_of_potential hd (hE.trans (by norm_num))
        (mul_nonneg (by positivity) (by linarith [not_le.1 hrel]))
        hμ (hPQ (hSP hx)) (hweight x hx)
    obtain ⟨w, hw, hflat⟩ := finish_to_constant hs hc hp hSP hPQ c hpath hd.le hsmall
      (show energyOn 1 Q₀ q + 3 / 4 * α - ν + 8 * S.card * d ≤
        energyOn 1 Q₀ q + α by linarith)
    exact ⟨w, path_transfer hPQ hQ hw, Or.inr hflat⟩

private theorem ringOrRelease (hw : JoinWeightedPotential.Stmt)
    (hv : JoinBondVariation.Stmt) (hb : JoinBoxShells.Stmt) (hg : JoinBoxGeometry.Stmt)
    (hs : JoinShortArcs.Stmt) (hc : JoinPathCalculus.Stmt) (hl : JoinLogCutoff.Stmt)
    (ht : JoinTimeWeight.Stmt) : JoinRingOrRelease.Stmt := by
  classical
  intro a α ha hα hα1
  obtain ⟨C, hC, hcut⟩ := hl
  have hπ := Real.pi_pos
  have hs22 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  set lam : ℝ := α⁻¹ with hlam
  have hlam0 : 0 < lam := by positivity
  have hla : lam * α = 1 := inv_mul_cancel₀ hα.ne'
  set K : ℝ := 2 ^ 15 * Real.pi / α with hKd
  have hK : 1 ≤ K := by
    rw [hKd, le_div_iff₀ hα]; nlinarith [Real.pi_gt_three]
  obtain ⟨r, har, hT0, hcost⟩ :=
    choose_radius a ha K (lam * C * Real.sqrt 2) (1 / 8) hK (by positivity) (by norm_num)
  set T := Real.log (K * r ^ 2) with hTd
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hexp : Real.exp (-T) = (K * r ^ 2)⁻¹ := by
    rw [Real.exp_neg, Real.exp_log (by positivity)]
  set b := joinCutoffOuter r with hbd
  have hrb : r < b := by rw [hbd, joinCutoffOuter]; nlinarith
  set d : ℝ := α / (256 * r) with hd
  have hd0 : 0 < d := by positivity
  set pw : ℝ := Real.pi / d with hpw
  have hpw0 : 0 < pw := div_pos hπ hd0
  set M : ℕ := (2 * b + 1) ^ 2 with hM
  set U : ℝ := lam * (24 * Real.sqrt 2) * (T + 1) + pw with hU
  have hU0 : 0 ≤ U := by positivity
  obtain ⟨L, hL, H⟩ := hw M T lam U (1 / 2) (3 / 4) hT0 hlam0 hU0 (by norm_num)
  refine ⟨b, L + d, by omega, by positivity, ?_⟩
  intro p hp o Q hQ q c ν hν hνα
  have hp3 : p = 0 ∨ 3 ≤ p := hp.imp id (by omega)
  have hpr : JoinFits p r := hp.imp id (by omega)
  obtain ⟨hχ, hχ1, hχ0, hk0, hsum⟩ := hcut a r ha har p hp o
  set χ := joinCutoff o a r with hχd
  set P := joinAnnulus o a b with hP
  set Q₀ := ball o b with hQ₀
  have hPQ : P ⊆ Q₀ := Finset.sdiff_subset.trans (hg p o _ _ (by omega))
  have hcard : Q₀.card = M := (hb p b hp o).2.1
  have hS : joinRing o r ⊆ P := by
    intro x hx
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hx
    exact Finset.mem_sdiff.2 ⟨hg p o r (b - 1) (by omega) h1,
      fun h => h2 (hg p o a (r - 1) (by omega) h)⟩
  have hScard : (joinRing o r).card = 8 * r := (hb p r hpr o).2.2.1 (by omega)
  let k := joinCutoffCost χ
  let ρ : Site p p → ℝ := fun x => if x ∈ joinRing o r then pw else 0
  let μ : Site p p → ℝ → ℝ := fun x t =>
    lam * k x * joinTimeWeight (χ x) t + ρ x * Real.exp (-t)
  have bnd : ∀ x, 0 ≤ k x ∧ ContDiff ℝ 2 (μ x) ∧
      ∀ t ∈ Set.Icc 0 T, 0 ≤ μ x t ∧ μ x t ≤ U ∧ |deriv (μ x) t| ≤ U ∧
        |deriv (deriv (μ x)) t| ≤ U ∧ deriv (μ x) t = lam * k x - χ x ^ 2 * μ x t := by
    intro x
    have hk := cost_bound χ hχ x
    refine ⟨hk.1, weight_bounds ht (hχ x) (mul_nonneg hlam0.le hk.1)
      (mul_le_mul_of_nonneg_left hk.2 hlam0.le) ?_ ?_ hT0.le ?_⟩
    · simp only [ρ]; split_ifs <;> linarith
    · simp only [ρ]; split_ifs <;> linarith
    · by_cases hx : x ∈ joinRing o r
      · exact Or.inr (hχ1 x hx)
      · exact Or.inl (by simp [ρ, hx])
  have hνlam : lam * ν ≤ 1 / 4 := by
    nlinarith [mul_le_mul_of_nonneg_left hνα hlam0.le]
  have hcost' : lam * Real.sqrt 2 * ∑ x ∈ Q₀, k x * joinTimeWeight (χ x) T ≤ 1 / 8 := by
    have h4 := mul_le_mul_of_nonneg_left (hsum T hT0.le) (by positivity :
      0 ≤ lam * Real.sqrt 2)
    refine h4.trans ?_
    refine le_trans (le_of_eq ?_) hcost
    ring
  have hring : Real.sqrt 2 * ((joinRing o r).card * pw * Real.exp (-T)) ≤ 1 / 8 := by
    rw [hScard]
    have : ((8 * r : ℕ) : ℝ) * pw * Real.exp (-T) = 1 / 16 := by
      rw [hexp, hpw, hd, hKd]
      push_cast
      field_simp
      norm_num
    rw [this]
    linarith
  have hinit := ring_initial (hS.trans hPQ) q c lam ν T pw χ k hνlam hcost' hring
    (fun x _ => ((bnd x).2.2 T ⟨hT0.le, le_rfl⟩).1)
  obtain ⟨v, hvp, hvE⟩ := H p Q₀ P hp3 hPQ hcard.le c χ k μ hχ hχ0
    (fun x _ => bnd x) q (fun v _ => drift_summed hv Q₀ χ hχ hk0 c v) ν hinit
  have hhl : 3 / 4 / lam = 3 / 4 * α := by rw [hlam]; field_simp
  rw [hhl] at hvp
  have hcostS : 8 * ((joinRing o r).card : ℝ) * d ≤ α / 4 := by
    rw [hScard, hd]
    push_cast
    field_simp
    norm_num
  obtain ⟨w, hw, hrelease⟩ := ring_end hs hc hp3 hS hPQ hQ c hα hd0 hν hcostS hvp hvE
    (fun x _ => ((bnd x).2.2 0 ⟨le_rfl, hT0.le⟩).1)
    (fun x hx => by simp [μ, ρ, hx, hpw, (ht (χ x) 0 le_rfl).2.2.2.1])
  refine ⟨w, hw, ?_⟩
  exact hrelease.imp id (fun h => ⟨r, har, hrb, h⟩)

theorem JoinRingOrRelease.proof : JoinRingOrRelease.Stmt :=
  ringOrRelease JoinWeightedPotential.proof JoinBondVariation.proof JoinBoxShells.proof
    JoinBoxGeometry.proof
    JoinShortArcs.proof JoinPathCalculus.proof JoinLogCutoff.proof JoinTimeWeight.proof

end SigmaModel
