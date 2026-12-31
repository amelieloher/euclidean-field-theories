module

public import SigmaModel.Proofs.Ends.Weights.Match
public import SigmaModel.Proofs.Ends.Weights.Certificate
public import SigmaModel.Proofs.Moves.LocalIncrement.LocalIncrement

/-!
# `CompactReplacementWeights` (P2:L1724–1747, L1769)

The smoothed tests of the replacements. The constants are chosen in the order: the accuracy `s` of
the computed increment (`CompactLocalIncrement`), its reading radius `ρ`, the patch radius `D`, the
smoothing radius `a`, and the derivative bounds. The weight of a square is the zonal average of the
indicator of the sharp test (`Weights/Test.lean`).
-/

public section

open SigmaModel.Compact SigmaModel.Replace Set

namespace SigmaModel

namespace CompactReplacementWeights

/-- The computed increment can be made as accurate as required. -/
private theorem exists_accuracy {C agr ε : ℝ} (hC : 0 < C) (hagr : 0 < agr) (hε : 0 < ε)
    (s₀ kf : ℕ) : ∃ s, s₀ ≤ s ∧ C * (2 * (kf : ℝ) + 1) ^ 2 * Real.exp (-agr * s) ≤ ε := by
  have hM : 0 < C * (2 * (kf : ℝ) + 1) ^ 2 := by positivity
  have h1 : Real.exp (-agr) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hε hM) h1
  refine ⟨max s₀ k, le_max_left _ _, ?_⟩
  have h2 : Real.exp (-agr * (max s₀ k : ℕ)) ≤ ε / (C * (2 * (kf : ℝ) + 1) ^ 2) := by
    rw [mul_comm, Real.exp_nat_mul]
    exact (pow_le_pow_of_le_one (Real.exp_pos _).le h1.le (le_max_right _ _)).trans hk.le
  have h3 := (le_div_iff₀ hM).mp h2
  linarith

variable {R : ℕ} [NeZero R] {d : Tests} {U : Config (Site R R) 3 → ℝ} {C c agr Cw dstar a : ℝ}
  {s kf ρ Dsw D : ℕ} {Δ : Finset (Site R R) → Config (Site R R) 3 → Config (Site R R) 3 → ℝ}

/-- The smoothed weights of one torus have the required properties. -/
private theorem weights_spec (S : Setting d U C c agr s kf ρ Δ) (h : Radius d Cw dstar C kf ρ a)
    (hsmall : (8 * d.T) ^ (1 / p) < d.τ / 32) (hCw : 0 < Cw) (hds : 0 < dstar)
    (hsum : ∀ x : Site R R,
      (∑ e : Bond R, Real.exp (-d.rate * bondDistance x e)) ≤ Cw * d.rate⁻¹ ^ 2)
    (M : Dims d kf ρ Dsw D) (hR : 3 ≤ R) {B : ℕ → ℝ}
    (hB : ∀ (y : Site R R) (r : ℕ), r ≤ kf → ∀ (high : Bool) (m : ℕ),
      MeasurableSet (sharpSet d Cw dstar ρ Dsw Δ high y r) →
      (∀ P Q, P ∘ patchSites y D r = Q ∘ patchSites y D r →
        (P ∈ sharpSet d Cw dstar ρ Dsw Δ high y r ↔ Q ∈ sharpSet d Cw dstar ρ Dsw Δ high y r)) →
      smoothBound (weight a (sharpSet d Cw dstar ρ Dsw Δ high y r)) m (B m)) :
    ReplacementWeights d U Cw dstar B kf D Dsw (squareWeight d Cw dstar a ρ Dsw Δ) := by
  intro high y r hr
  have hτ : 0 < d.τ := S.valid.2.2.2.2.1
  have hK : MeasurableSet (sharpSet d Cw dstar ρ Dsw Δ high y r) :=
    (isClosed_sharpSet hτ rfl S.inc high y hr).measurableSet
  have hread := sharpSet_reads (d := d) (Cw := Cw) (dstar := dstar) (Dsw := Dsw) S.inc hτ hR M hr
    high y
  refine ⟨⟨fun z => ⟨weight_nonneg h.pos h.le_one _ z, weight_le_one h.pos h.le_one hK z⟩,
    fun z z' h1 h2 => squareWeight_local S.inc hτ hR M hr h.pos h.le_one high y z z' h1 h2,
    fun g z => ?_, fun m => hB y r hr high m hK hread⟩, fun q q' hacc => ?_,
    fun q q' hcl hoff => ?_⟩
  · refine weight_rot (by norm_num) h.pos h.le_one hK (fun g P => ⟨fun hP => ?_, fun hP => ?_⟩)
      g z
    · have e : rotConfig g.symm (rotConfig g P) = P := by
        funext x
        exact Subtype.ext (g.symm_apply_apply _)
      exact e ▸ sharpSet_rot hτ rfl S.inc high y hr g.symm _ hP
    · exact sharpSet_rot hτ rfl S.inc high y hr g P hP
  · exact weight_eq_one (by norm_num) h.pos h.le_one _ fun P hP =>
      mem_sharpSet_of_accepted S h hsmall hCw hr hacc P hP
  · obtain ⟨P, hPm, hP⟩ := near_of_mem_closure (by norm_num) h.pos h.le_one hcl
    exact certificate_of_near S h hCw hds hR hsum hr hoff hPm hP

end CompactReplacementWeights

open CompactReplacementWeights in
/-- The smoothed tests of the replacements, P2:L1724–1730, L1740–1747, L1769. -/
theorem CompactReplacementWeights.proof : CompactReplacementWeights.Stmt := by
  intro C c agr hC hc hagr d hd hsmall _ Cw dstar hCw hds hsum s₀ kf Dsw
  obtain ⟨κ, -, hinc⟩ := CompactLocalIncrement.proof
  have hτ : 0 < d.τ := hd.2.2.2.2.1
  have hτ1 : d.τ < 1 := hd.2.2.2.2.2.1
  have hδ : 0 < d.δ := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨s, hs, herr⟩ := exists_accuracy (ε := d.δ ^ 20 / 16) hC hagr (by positivity) s₀ kf
  set ρ := κ * (s + kf + 1) with hρ
  set D := 2 * kf + ρ + Dsw + d.rcut + 3 with hD
  have M : Dims d kf ρ Dsw D := ⟨by omega, by omega⟩
  obtain ⟨a, ha⟩ := exists_radius hd hCw hds hC kf ρ
  choose E hE hjet using fun m => exists_weight_smoothBound (n := 3) (by norm_num) m
  set N := (2 * D + 1) ^ 2 + (2 * kf + 1) ^ 2 with hN
  let B : ℕ → ℝ := fun m => E m * (1 + N) ^ m / a ^ m
  -- the derivative bounds do not depend on the torus
  have hB : ∀ (R : ℕ) [NeZero R]
      (Δ : Finset (Site R R) → Config (Site R R) 3 → Config (Site R R) 3 → ℝ) (y : Site R R)
      (r : ℕ), r ≤ kf → ∀ (high : Bool) (m : ℕ),
      MeasurableSet (sharpSet d Cw dstar ρ Dsw Δ high y r) →
      (∀ P Q, P ∘ patchSites y D r = Q ∘ patchSites y D r →
        (P ∈ sharpSet d Cw dstar ρ Dsw Δ high y r ↔ Q ∈ sharpSet d Cw dstar ρ Dsw Δ high y r)) →
      smoothBound (weight a (sharpSet d Cw dstar ρ Dsw Δ high y r)) m (B m) := by
    intro R _ Δ y r hr high m hK hread
    refine hjet m _ _ (patchSites y D r) (patchSites_injective y D r) _ hK hread a ha.pos
      ha.le_one N ?_
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
    have h1 := card_ball_le y D
    have h2 := card_ball_le y r
    have h3 : (2 * r + 1) ^ 2 ≤ (2 * kf + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  refine ⟨B, D, by omega, fun R' _ hR' U' hU' hMM hsym => ?_⟩
  obtain ⟨Δ', hΔ', heq, hagr', hsmaller⟩ := hinc 3 le_rfl C c agr d.τ hC hc hagr hτ hτ1 s₀ s kf
    hs R' (by omega) U' hU' hMM hsym
  have hR'3 : 3 ≤ R' := by omega
  have S' : Setting d U' C c agr s kf ρ Δ' := ⟨hd, hC, hU', hΔ', herr⟩
  refine ⟨squareWeight d Cw dstar a ρ Dsw Δ',
    weights_spec S' ha hsmall hCw hds (hsum R' hR'3) M hR'3 (hB R' Δ'),
    fun A A' S m hm hDS high r hr y hy z z' hz =>
      squareWeight_match hΔ' hΔ' hτ M hR' hR' ha.pos ha.le_one hagr' m hm hDS high hr y hy z z' hz,
    fun σ hσ high y r hr z =>
      squareWeight_symmetry hΔ' hτ hR'3 M hr ha.pos ha.le_one hσ (heq σ hσ) high y z,
    fun R _ hR hRR U hU hUU hUU' => ?_⟩
  obtain ⟨Δ, hΔ, hagr, hcross⟩ := hsmaller R (by omega) hRR U hU hUU hUU'
  have hR3 : 3 ≤ R := by omega
  have SU : Setting d U C c agr s kf ρ Δ := ⟨hd, hC, hU, hΔ, herr⟩
  exact ⟨squareWeight d Cw dstar a ρ Dsw Δ,
    weights_spec SU ha hsmall hCw hds (hsum R hR3) M hR3 (hB R Δ),
    fun A A' S m hm hDS high r hr y hy z z' hz =>
      squareWeight_match hΔ hΔ hτ M hR hR ha.pos ha.le_one hagr m hm hDS high hr y hy z z' hz,
    fun A A' S m hm hDS high r hr y hy z z' hz =>
      squareWeight_match hΔ hΔ' hτ M hR hR' ha.pos ha.le_one hcross m hm hDS high hr y hy z z' hz⟩

end SigmaModel
