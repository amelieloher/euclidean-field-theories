module

public import SigmaModel.Proofs.Join.Lattice.Drift
public import SigmaModel.Proofs.Join.Lattice.Finish
public import SigmaModel.Statements.Join.LocalPaths
public import SigmaModel.Proofs.Join.Walk.Weighted
public import SigmaModel.Proofs.Join.Variation.Bond
public import SigmaModel.Proofs.Join.Cutoff.BoxShells
public import SigmaModel.Proofs.Join.PathCalculus.ShortArcs
public import SigmaModel.Proofs.Join.PathCalculus.Calculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# JoinConstantBoundary, L3 (P2:L4094–4125, L4158–4368).
Contract the interior with a constant ring by the weighted potential walk,
and finish using short arcs. Adapted from this project's
earlier development.
-/

public section

namespace SigmaModel

open Compact JoinLatticeProof

private theorem constantBoundary (hw : JoinWeightedPotential.Stmt) (hv : JoinBondVariation.Stmt)
    (hb : JoinBoxShells.Stmt) (hg : JoinBoxGeometry.Stmt) (hs : JoinShortArcs.Stmt)
    (hc : JoinPathCalculus.Stmt) : JoinConstantBoundary.Stmt := by
  classical
  intro b α hα
  set M : ℕ := (2 * b + 1) ^ 2 with hM
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast Nat.one_le_pow _ _ (by omega)
  set d : ℝ := α / (16 * M) with hd
  have hd0 : 0 < d := by positivity
  set pw : ℝ := Real.pi / d with hpw
  have hpw0 : 0 < pw := div_pos Real.pi_pos hd0
  set I : ℝ := 8 * M with hI
  set lam : ℝ := (I + α / 2)⁻¹ with hlam
  have hI0 : 0 < I := by positivity
  have hlam0 : 0 < lam := by positivity
  have hlam1 : lam * (I + α / 2) = 1 := inv_mul_cancel₀ (by positivity)
  -- choice of T
  obtain ⟨T, hT0, hT⟩ : ∃ T : ℝ, 0 < T ∧ M * pw * 2 * Real.exp (-T) ≤ lam * (α / 4) := by
    have h : Filter.Tendsto (fun T : ℝ => M * pw * 2 * Real.exp (-T)) Filter.atTop (nhds 0) := by
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero).const_mul (M * pw * 2)
    have h2 := (h.eventually (ge_mem_nhds (show (0:ℝ) < lam * (α / 4) by positivity))).and
      (Filter.eventually_gt_atTop (0 : ℝ))
    obtain ⟨T, h3, h4⟩ := h2.exists
    exact ⟨T, h4, h3⟩
  obtain ⟨L, hL, H⟩ := hw M T lam pw (lam * I + lam * (α / 4)) 1 hT0 hlam0 hpw0.le (by nlinarith)
  refine ⟨L + d, by positivity, ?_⟩
  intro r hr hrb p hp o Q hQ q c hq
  have hpr : JoinFits p r := hp.imp id (by omega)
  have hp3 : p = 0 ∨ 3 ≤ p := hp.imp id (by omega)
  set P := ball o (r - 1) with hP
  set Q₀ := ball o b with hQ₀
  have hPQ : P ⊆ Q₀ := hg p o _ _ (by omega)
  have hcard : Q₀.card = M := (hb p b hp o).2.1
  let χ : Site p p → ℝ := fun x => if x ∈ P then 1 else 0
  let μ : Site p p → ℝ → ℝ := fun x t => (if x ∈ P then pw else 0) * Real.exp (-t)
  have dexp : deriv (fun t : ℝ => Real.exp (-t)) = fun t => -Real.exp (-t) := by
    funext t; simpa using ((hasDerivAt_neg t).exp).deriv
  have dμ : ∀ x, deriv (μ x) = fun t => -(μ x t) := by
    intro x; funext t
    have : HasDerivAt (μ x) ((if x ∈ P then pw else 0) * (Real.exp (-t) * -1)) t :=
      ((hasDerivAt_neg t).exp).const_mul _
    rw [this.deriv]; simp only [μ]; ring
  have bμ : ∀ x, ∀ t ∈ Set.Icc 0 T, 0 ≤ μ x t ∧ μ x t ≤ pw := by
    intro x t ht
    have e1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [ht.1])
    have e0 := Real.exp_pos (-t)
    simp only [μ]; split_ifs
    · constructor
      · positivity
      · nlinarith
    · simp [hpw0.le]
  obtain ⟨v, hvp, hvE⟩ := H p Q₀ P hp3 hPQ hcard.le c χ (fun _ => 0) μ
    (fun x => by simp only [χ]; split_ifs <;> simp) (fun x hx => by simp [χ, hx])
    (fun x _ => by
      refine ⟨le_rfl, contDiff_const.mul (Real.contDiff_exp.comp contDiff_neg), fun t ht => ?_⟩
      obtain ⟨h0, h1⟩ := bμ x t ht
      refine ⟨h0, h1, ?_, ?_, ?_⟩
      · rw [dμ]; simpa [abs_of_nonneg h0] using h1
      · have : deriv (deriv (μ x)) t = μ x t := by
          rw [dμ, deriv.fun_neg, dμ]; simp
        rw [this, abs_of_nonneg h0]; exact h1
      · rw [dμ]; simp only [χ, μ]; split_ifs <;> simp)
    q
    (fun v hvq => by
      simpa using constantBoundary_drift hv hb hr hpr o Q₀ q v c hq hvq)
    I
    (by
      unfold joinPotential
      have : ∑ x ∈ Q₀, μ x T * Real.sqrt (joinDefect c (q x)) ≤ M * pw * 2 * Real.exp (-T) := by
        refine (Finset.sum_le_card_nsmul _ _ (pw * 2 * Real.exp (-T)) fun x _ => ?_).trans ?_
        · have hσ := defect_bounds c (q x)
          have h2 : Real.sqrt (joinDefect c (q x)) ≤ 2 := by
            rw [Real.sqrt_le_left (by norm_num)]; linarith
          have h0 := Real.sqrt_nonneg (joinDefect c (q x))
          have e0 := Real.exp_pos (-T)
          simp only [μ]; split_ifs
          · have : 0 < pw * Real.exp (-T) := by positivity
            nlinarith
          · simp only [zero_mul]; positivity
        · rw [hcard, nsmul_eq_mul]; exact le_of_eq (by ring)
      rw [sub_self, zero_add]; linarith)
  -- end of the walk
  have hvQ : JoinPath Q₀ P q v L (energyOn 1 Q₀ q + α / 2) := by
    refine (hc p Q₀ P q v v L L _ _).2.2 hvp le_rfl ?_ P (by rfl)
    have : (1:ℝ) / lam = I + α / 2 := by rw [hlam, one_div, inv_inv]
    rw [this]; linarith
  have hsmall : ∀ x ∈ P, InnerProductGeometry.angle (v x : Amb 3) (c : Amb 3) ≤ d := by
    intro x hx
    have hE0 := (energy_bounds Q₀ v).1
    have hE1 := (energy_bounds Q₀ q).2
    rw [hcard] at hE1
    have hfirst : 0 ≤ lam * (energyOn 1 Q₀ v - energyOn 1 Q₀ q + I) :=
      mul_nonneg hlam0.le (by linarith)
    exact angle_bound_of_potential hd0 hvE hfirst
      (fun y _ => (bμ y 0 ⟨le_rfl, hT0.le⟩).1) (hPQ hx) (by simp [μ, hx, hpw])
  have hcost : 8 * (P.card : ℝ) * d ≤ α / 2 := by
    have h1 : (P.card : ℝ) ≤ M := by exact_mod_cast hcard ▸ Finset.card_le_card hPQ
    have h2 : 8 * M * d = α / 2 := by rw [hd]; field_simp; ring
    calc
      8 * (P.card : ℝ) * d ≤ 8 * M * d := by gcongr
      _ = α / 2 := h2
  obtain ⟨w, hw, hflat⟩ := finish_to_constant hs hc hp3 (show P ⊆ P by rfl)
    hPQ c hvQ hd0.le hsmall
    (show energyOn 1 Q₀ q + α / 2 + 8 * P.card * d ≤ energyOn 1 Q₀ q + α by linarith)
  refine ⟨w, path_transfer hPQ hQ hw, ?_⟩
  intro x hx
  by_cases hxP : x ∈ P
  · exact hflat x hxP
  · rw [(path_end hw).2 x hxP]; exact hq x (Finset.mem_sdiff.2 ⟨hx, hxP⟩)

theorem JoinConstantBoundary.proof : JoinConstantBoundary.Stmt :=
  constantBoundary JoinWeightedPotential.proof JoinBondVariation.proof JoinBoxShells.proof
    JoinBoxGeometry.proof
    JoinShortArcs.proof JoinPathCalculus.proof

end SigmaModel
