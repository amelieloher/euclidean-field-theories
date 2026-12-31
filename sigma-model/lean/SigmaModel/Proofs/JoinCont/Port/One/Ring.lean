module

public import SigmaModel.Statements.JoinCont.PathAssembly
public import SigmaModel.Statements.JoinCont.Collar
import SigmaModel.Proofs.JoinCont.Port.One.Exterior

/-! # `JoinContCollarCost`, `JoinContRingOrRelease`, `JoinContCrudeRing`
C2 (P2:L4158–4219, referee item 4). The collar cost from its compression and
normalization parts, and the two ring statements from the collar cost, the parameter choice
and the potential walk. The open inputs are hypotheses by name.

-/

public section

open MeasureTheory Set

namespace SigmaModel

namespace JoinContCollarCost

/-- The norm of a point in polar coordinates. -/
theorem norm_joinPolar (ρ θ : ℝ) : ‖joinPolar ρ θ‖ = Real.exp ρ := by
  simp [joinPolar, norm_smul, EuclideanSpace.norm_eq]

/-- The radius of the middle circle of a band inside an annulus lies above the inner one. -/
theorem lt_exp_of_band_subset {ρ s a b : ℝ} (hs : 0 < s)
    (h : joinContBand ρ s ⊆ joinContAnnulus a b) : a < Real.exp ρ := by
  have hm : joinPolar ρ 0 ∈ joinContBand ρ s := by
    refine ⟨?_, ?_⟩
    · rw [norm_joinPolar]
      exact Real.exp_lt_exp.2 (by linarith)
    · rw [norm_joinPolar]
      exact Real.exp_lt_exp.2 (by linarith)
  have h' := (h hm).1
  rwa [norm_joinPolar] at h'

/-- Widen the support and the height of a homotopy. -/
theorem widen {R H H' : ℝ} {S S' : Set E2} {v w : JoinContField} {p : ℝ → JoinContField}
    (h : JoinContHomotopy R S H v w p) (hS : S ⊆ S') (hH : H ≤ H') :
    JoinContHomotopy R S' H' v w p :=
  (joinContHomotopyCalculus R S H v w p h).2.2.2.2 S' H' hS hH

end JoinContCollarCost

open JoinContCollarCost

/-- The collar cost from the compression and the normalization of the collar. -/
theorem JoinContCollarCost.proof_of (h1 : JoinContCompressCollar.Stmt)
    (h2 : JoinContNormalizeCollar.Stmt) : JoinContCollarCost.Stmt := by
  obtain ⟨C, hC, h1⟩ := h1
  obtain ⟨D, hD, h2⟩ := h2
  refine ⟨C + D, by positivity, ?_⟩
  intro R ρ s B ε hs hs' hB hε hε' hR v c hv hd ht hb
  obtain ⟨w, p, hp, hw⟩ := h1 R ρ s B hs hs' hB hR v hv ht hb
  have hθ : ∀ θ, w (joinPolar ρ θ) = v (joinPolar ρ θ) :=
    hw ρ ⟨by linarith, by linarith⟩
  have ha : ∀ θ, joinAngularDeriv w ρ θ = joinAngularDeriv v ρ θ := by
    intro θ
    unfold joinAngularDeriv
    simp only [hθ]
  obtain ⟨q, u, hq, hu⟩ := h2 R ρ s B ε hs hs' hB hε hε' hR w c
    (joinContHomotopyCalculus _ _ _ _ _ _ hp).1
    (fun u hu θ => by rw [hw u hu, hθ])
    (by unfold joinTraceDefect at hd ⊢; simpa only [ha, hθ] using hd)
    (by unfold joinTraceEnergy at ht ⊢; simpa only [ha] using ht)
  have n1 : 0 ≤ s * B := by positivity
  have n2 : 0 ≤ ε ^ 2 / s := by positivity
  have c1 : 0 ≤ C * (ε ^ 2 / s) := mul_nonneg hC.le n2
  have d1 : 0 ≤ D * (s * B) := mul_nonneg hD.le n1
  have d2 : 0 ≤ D * (ε ^ 2 / s) := mul_nonneg hD.le n2
  have c2 : 0 ≤ C * (s * B) := mul_nonneg hC.le n1
  have hE := (joinContHomotopyCalculus _ _ _ _ _ _ hp).2.1
  have P := widen (S' := joinContBand ρ s)
    (H' := joinContEnergy v (joinContDisk R) + (C + D) * (s * B + ε ^ 2 / s))
    hp Subset.rfl (by nlinarith)
  have Q := widen (S' := joinContBand ρ s)
    (H' := joinContEnergy v (joinContDisk R) + (C + D) * (s * B + ε ^ 2 / s))
    hq Subset.rfl (by nlinarith)
  obtain ⟨p', hp'⟩ := joinContHomotopyTrans _ _ _ _ _ _ _ _ P Q
  exact ⟨p', u, hp', hu⟩

/-- Ring-or-release from the collar cost, the ring parameters and the potential walk. -/
theorem JoinContRingOrRelease.proof_of (hc : JoinContCollarCost.Stmt)
    (hp : JoinContRingParameters.Stmt) (hw : JoinContPotentialWalk.Stmt) :
    JoinContRingOrRelease.Stmt := by
  intro G α a hG hα hα1 ha
  obtain ⟨C, hC, hc⟩ := hc
  obtain ⟨b, r, B, s, A, t, χ, har, hrb, hB, hs, hs', hA, ht, hχ, hcost, hpar⟩ :=
    hp (max C 1) G α a (le_max_right _ _) hG hα hα1 ha
  have hr0 : 0 < r := by linarith
  have hrb' : r < b := by nlinarith [Real.add_one_lt_exp (one_ne_zero (α := ℝ))]
  refine ⟨b, by linarith, ?_⟩
  intro R hR v hv hG' c ν hν hν'
  obtain ⟨ρ, hband, hρ, hχ1, hpot⟩ := hpar R hR v hv hG' c ν hν hν'
  obtain ⟨w, p, hpath, hcase⟩ := hw R a b r α ν A ρ s B t ha har hrb' hR hα hν (by linarith) hs
    hB ht hρ v c χ hv hχ hχ1 hpot
  rcases hcase with hrel | ⟨_, hd, htr, hbd⟩
  · exact ⟨w, p, hpath, Or.inl hrel⟩
  · have hA0 : 0 < A := by linarith
    obtain ⟨q, u, hq, hu⟩ := hc R ρ s B (1 / A) hs hs' hB (by positivity)
      (one_div_le_one_div_of_le (by norm_num) hA) (by linarith) w c
      (joinContHomotopyCalculus _ _ _ _ _ _ hpath).1 hd htr hbd
    have n : 0 ≤ s * B + (1 / A) ^ 2 / s := by positivity
    have n' := mul_le_mul_of_nonneg_right (le_max_left C 1) n
    obtain ⟨p', hp'⟩ := joinContHomotopyTrans _ _ _ _ _ _ _ _ hpath
      (widen (S' := joinContAnnulus a b) (H' := joinContEnergy v (joinContDisk R) + α)
        hq hband (by linarith))
    exact ⟨u, p', hp', Or.inr ⟨Real.exp ρ, lt_exp_of_band_subset hs hband,
      (Real.exp_lt_exp.2 (by linarith)).trans hρ, hu⟩⟩

open JoinContAnnulusTransfer in
/-- The crude ring from the collar cost, the crude parameters and the potential walk. -/
theorem JoinContCrudeRing.proof_of (hc : JoinContCollarCost.Stmt)
    (hp : JoinContCrudeParameters.Stmt) (hw : JoinContPotentialWalk.Stmt) :
    JoinContCrudeRing.Stmt := by
  intro a G ha hG
  obtain ⟨C, hC, hc⟩ := hc
  obtain ⟨F, ν, B, s, A, t, χ, hF, hν, hνF, hB, hs, hs', hA, ht, hχ, hcost, hpar⟩ :=
    hp (max C 1) G a (le_max_right _ _) hG ha
  refine ⟨F, hF, ?_⟩
  intro R hR v hv hG' c
  obtain ⟨hann, hpar⟩ := hpar R hR v hv hG'
  obtain ⟨ρ, hband, hρ, hχ1, hpot⟩ := hpar c
  have ha0 : 0 < a := by linarith
  have e1 : a < Real.exp 1 * a := by nlinarith [Real.add_one_lt_exp (one_ne_zero (α := ℝ))]
  have e2 : Real.exp 1 * a < Real.exp 4 * a :=
    mul_lt_mul_of_pos_right (Real.exp_lt_exp.2 (by norm_num)) ha0
  obtain ⟨w, p, hpath, hcase⟩ := hw R a (Real.exp 4 * a) (Real.exp 1 * a) F ν A ρ s B t ha e1 e2
    hR hF hν (by linarith) hs hB ht hρ v c χ hv hχ hχ1 hpot
  have hsub : joinContAnnulus a (Real.exp 4 * a) ⊆ joinContDisk R := by
    intro x hx
    simp only [joinContDisk, Metric.mem_closedBall, dist_zero_right]
    linarith [hx.2]
  rcases hcase with hrel | ⟨_, hd, htr, hbd⟩
  · exfalso
    have calc_w := joinContHomotopyCalculus _ _ _ _ _ _ hpath
    have h := joinCont_energy_split hv calc_w.1 (isOpen_annulus _ _).measurableSet
      (volume_frontier_annulus a _) calc_w.2.2.1
      (T := joinContDisk R) Metric.isClosed_closedBall.measurableSet
      (Metric.closedBall_subset_closedBall (by linarith) : joinContDisk R ⊆ joinContDisk (R + 1))
    rw [inter_eq_right.2 hsub] at h
    linarith [joinCont_energy_nonneg w (joinContAnnulus a (Real.exp 4 * a))]
  · have hA0 : 0 < A := by linarith
    obtain ⟨q, u, hq, hu⟩ := hc R ρ s B (1 / A) hs hs' hB (by positivity)
      (one_div_le_one_div_of_le (by norm_num) hA) (by linarith) w c
      (joinContHomotopyCalculus _ _ _ _ _ _ hpath).1 hd htr hbd
    have n : 0 ≤ s * B + (1 / A) ^ 2 / s := by positivity
    have n' := mul_le_mul_of_nonneg_right (le_max_left C 1) n
    obtain ⟨p', hp'⟩ := joinContHomotopyTrans _ _ _ _ _ _ _ _ hpath
      (widen (S' := joinContAnnulus a (Real.exp 4 * a))
        (H' := joinContEnergy v (joinContDisk R) + F) hq hband (by linarith))
    exact ⟨u, p', Real.exp ρ, lt_exp_of_band_subset hs hband,
      (Real.exp_lt_exp.2 (by linarith)).trans hρ, hp', hu⟩

end SigmaModel
