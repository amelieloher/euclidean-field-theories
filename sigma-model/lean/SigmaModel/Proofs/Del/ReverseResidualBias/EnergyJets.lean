module

public import SigmaModel.Defs.Stiff.Input
public import SigmaModel.Proofs.Pred.Incoming.QuadraticRegular
public import SigmaModel.Proofs.Compact.MinimumMatch.Smooth
public import SigmaModel.Proofs.Stiff.RegularAgreement.Quadratic
public import SigmaModel.Proofs.Stiff.RegularFieldControl.Noise

/-!
# First jets of the incoming energy for the transported density

P2:L3829–3832. The first jet is bounded on the chart. The difference of
first jets at matched fine spins decays exponentially with the matching
radius, by the remainder locality and the quadratic tail estimate.
-/

public section

open SigmaModel.Compact SigmaModel.Pred SigmaModel.Stiff SigmaModel.Hist
open scoped Topology

namespace SigmaModel.DelReverseResidualBias

private theorem first_jet_split {R n : ℕ} [NeZero R] {τ : ℝ}
    (U : Config (Site R R) n → ℝ) (K : Matrix (Site R R) (Site R R) ℝ)
    (hU : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension U) (ambientChart (chart τ)))
    {q : Config (Site R R) n} (hq : q ∈ chart τ) (I : Fin 1 → Site R R) (v : Fin 1 → Amb n) :
    jet U q I v = jet (spinQuadratic K) q I v + jet (remainder K U) q I v := by
  let x := fun z => (q z : Amb n)
  have hdiff : DifferentiableAt ℝ (normalizedExtension U) x := by
    refine (hU.contDiffAt
      ((CompactLocalCentres.isOpen_ambientChart _ (CompactLocalCentres.isOpen_chart _)).mem_nhds
        (CompactLocalCentres.ambientChart_coe _ q hq))).differentiableAt (by simp)
  have hquad : DifferentiableAt ℝ (normalizedExtension (spinQuadratic K)) x :=
    (RegularAgreement.contDiffAt_quadratic K q 1).differentiableAt (by simp)
  have hrem : normalizedExtension (remainder K U) =
      normalizedExtension U - normalizedExtension (spinQuadratic K) := by
    funext z
    simp only [Pi.sub_apply, normalizedExtension]
    by_cases hz : ∀ x, z x ≠ 0
    · simp only [dite_eq_left hz, remainder]
    · simp only [dite_eq_right hz, sub_zero]
  unfold jet
  simp only [iteratedFDeriv_one_apply]
  rw [hrem, fderiv_sub hdiff hquad, sub_apply]
  ring

/-- Uniform size and locality of the incoming first derivatives, including the
quadratic part (P2:L3829). -/
theorem incoming_first_jet_bounds (n : ℕ) {c B rate M' bpower : ℝ} (hB : 0 < B)
    (hrate : 0 < rate) (M : ℕ → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℕ) [NeZero R] (τ b : ℝ)
      (U : Config (Site R R) n → ℝ) (K : Matrix (Site R R) (Site R R) ℝ),
      IsQuadratic c B rate K → StepRegular τ rate b M M' bpower U K →
      (∀ q ∈ chart τ, ∀ (I : Fin 1 → Site R R) (v : Fin 1 → Amb n),
        (∀ j, ‖v j‖ ≤ 1) → |jet U q I v| ≤ C) ∧
      (∀ q ∈ chart τ, ∀ q' ∈ chart τ, ∀ (I : Fin 1 → Site R R) (v : Fin 1 → Amb n),
        (∀ j, ‖v j‖ ≤ 1) → ∀ l, (∀ y, siteDist y (I 0) ≤ l → q y = q' y) →
          |jet U q I v - jet U q' I v| ≤ C * Real.exp (-rate * l)) := by
  obtain ⟨D, hD, hQuad⟩ := PredIncoming.quadratic_jet_estimates n hrate hB
  refine ⟨D + |M 4| + |M'|, by positivity, ?_⟩
  intro R _ τ b U K hK hreg
  obtain ⟨hquad, hquadloc⟩ := hQuad R K hK.2.2.2
  have hs (q : Config (Site R R) n) (hq : q ∈ chart τ) (I : Fin 1 → Site R R)
      (v : Fin 1 → Amb n) := first_jet_split U K hreg.1 hq I v
  constructor
  · intro q hq I v hv
    rw [hs q hq I v]
    have ha := hquad q 1 le_rfl (by decide) I v hv
    have hb := (hreg.2.2.2 1 le_rfl (by decide) I v hv q hq).1
    have hf : Real.exp (-rate * diameter I) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hrate.le) (Nat.cast_nonneg _))
    have hb' : |jet (remainder K U) q I v| ≤ |M 4| := by
      refine hb.trans ?_
      change M 4 * _ ≤ _
      exact (mul_le_mul (le_abs_self _) hf (Real.exp_nonneg _) (abs_nonneg _)).trans_eq
        (mul_one _)
    have ha' := ha.trans ((mul_le_mul_of_nonneg_left hf hD.le).trans_eq (mul_one _))
    exact (abs_add_le _ _).trans (by linarith [abs_nonneg M'])
  · intro q hq q' hq' I v hv l hagree
    rw [hs q hq I v, hs q' hq' I v]
    rw [show jet (spinQuadratic K) q I v + jet (remainder K U) q I v -
        (jet (spinQuadratic K) q' I v + jet (remainder K U) q' I v) =
        (jet (spinQuadratic K) q I v - jet (spinQuadratic K) q' I v) +
        (jet (remainder K U) q I v - jet (remainder K U) q' I v) by ring]
    have hqa := hquadloc q q' 1 (by decide) I v hv 0 l hagree
    have hra := (hreg.2.2.2 1 le_rfl (by decide) I v hv q hq).2 q' hq' 0 l hagree
    simp only [show (1 : ℕ) < 8 by decide, ite_true] at hra
    refine (abs_add_le _ _).trans ((add_le_add hqa hra).trans ?_)
    rw [mul_comm (Real.exp _) M', ← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith [le_abs_self M', abs_nonneg (M 4)])
      (Real.exp_nonneg _)

/-- The empty-history energy has bounded fine first jets, with exponentially
decaying differences when two states match in a block neighbourhood. -/
theorem empty_energy_first_jet_bounds (p : PassProfile 1 2) (n : ℕ) {c B rate M' power : ℝ}
    (hB : 0 < B) (hrate : 0 < rate) (M : ℕ → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℝ → ℝ), IsBump φ → ∀ (g : Grid), g.Legal → 10 ≤ g.L →
      ∀ τ b (U : Config g.X n → ℝ) (K : Matrix g.X g.X ℝ),
      IsQuadratic c B rate K → StepRegular τ rate b M M' power U K →
      (∀ q : Config g.X n, q ∈ chart τ → ∀ Z, 1/2 < ‖g.mean φ q Z‖) →
      ∀ r r' : State g.X g.Y n, r.1 ∈ chart τ → r'.1 ∈ chart τ →
        ∀ (x : g.X) (v : Amb n), ‖v‖ ≤ 1 →
        let f : State g.X g.Y n → ℝ := fun s => U s.1 + g.Wzero φ s.1 s.2
        |jointJet f r ![.inl x] ![v]| ≤ C ∧
        ∀ l : ℕ, (∀ z, siteDist (blockLabel g z) (g.index x) ≤ l →
            joinState r z = joinState r' z) →
          |jointJet f r ![.inl x] ![v] - jointJet f r' ![.inl x] ![v]| ≤
            C * Real.exp (-rate * l) := by
  obtain ⟨D, hD, hU⟩ := incoming_first_jet_bounds n (c := c) (M' := M') (bpower := power)
    hB hrate M
  obtain ⟨N, hN, hNoise⟩ := RegularFieldControl.noise_jet_bound p n
  refine ⟨2 * (D + N + 1) * Real.exp (2 * rate), by positivity, ?_⟩
  intro φ hφ g hg hL τ b U K hK hreg hm r r' hr hr' x v hv f
  obtain ⟨hsize, hdiff⟩ := hU g.fine τ b U K hK hreg
  have hv' (i : Fin 1) : ‖(![v] : Fin 1 → Amb n) i‖ ≤ 1 := by
    fin_cases i
    exact hv
  have hm' (q : Config g.X n) (hq : q ∈ chart τ) (Z : g.Y) : g.mean φ q Z ≠ 0 :=
    norm_ne_zero_iff.mp (by linarith [hm q hq Z])
  have href (s : State g.X g.Y n) : CompactHistoryInput.refPart U s ![Sum.inl x] ![v] =
      jet U s.1 ![x] ![v] := by
    unfold CompactHistoryInput.refPart jet
    refine congrArg _ (funext fun j => funext fun y => ?_)
    fin_cases j
    simp only [CompactHistoryInput.dirs, Pi.single_apply]
    change (if (Sum.inl y : g.X ⊕ g.Y) = .inl x then v else 0) = (if y = x then v else 0)
    simp only [Sum.inl.injEq]
  have hsplit (s : State g.X g.Y n) (hs : s.1 ∈ chart τ) :
      jointJet f s ![.inl x] ![v] =
        jet U s.1 ![x] ![v] +
          CompactHistoryInput.blockSum φ (RegularFieldControl.noiseTests p τ) s ![.inl x] ![v] := by
    rw [RegularFieldControl.jointJet_noise_energy p hreg.1 hm' s hs, href]
  have hpart (s : State g.X g.Y n) (hs : s.1 ∈ chart τ) :
      |jointJet f s ![.inl x] ![v]| ≤ D + N := by
    rw [hsplit s hs]
    refine (abs_add_le _ _).trans (add_le_add (hsize s.1 hs _ _ hv') ?_)
    refine (hNoise g hg hL φ hφ s (hm s.1 hs) τ ![.inl x] ![v]
      (by decide) (by decide) hv').trans ?_
    exact (mul_le_mul_of_nonneg_left
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg _))) hN).trans_eq (mul_one _)
  have hC : D + N ≤ 2 * (D + N + 1) := by linarith
  have hexp : 1 ≤ Real.exp (2 * rate) := Real.one_le_exp (by positivity)
  refine ⟨(hpart r hr).trans (hC.trans (le_mul_of_one_le_right (by positivity) hexp)), ?_⟩
  intro l hag
  by_cases hl : 2 ≤ l
  · have hQ : ∀ y : g.X, siteDist y x ≤ l - 2 → r.1 y = r'.1 y := by
      intro y hy
      have hL1 : 1 ≤ g.L := by omega
      have hy' := hy.trans (Nat.le_mul_of_pos_left _ (by omega : 0 < g.L))
      have hb := CompactHistoryInput.index_dist_of_fine hg hy'
      exact hag (.inl y) (by change siteDist (g.index y) (g.index x) ≤ l; omega)
    have hW := RegularFieldControl.noise_jet_agrees (φ := φ) (τ := τ) p
      (hm' r.1 hr) (hm' r'.1 hr') ![Sum.inl x] ![v] 0 (by
        intro z hz
        refine hag z ?_
        change blockLabel g z = g.index x at hz
        simp [hz, siteDist])
    rw [hsplit r hr, hsplit r' hr', hW, add_sub_add_right_eq_sub]
    refine (hdiff r.1 hr r'.1 hr' ![x] ![v] hv' (l-2) hQ).trans ?_
    rw [Nat.cast_sub hl, Nat.cast_ofNat, show -rate * ((l : ℝ)-2) = 2*rate + -rate*l by ring,
      Real.exp_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)) (Real.exp_nonneg _)
  · have he : 1 ≤ Real.exp (2 * rate) * Real.exp (-rate * l) := by
      rw [← Real.exp_add]
      have hl' : (l : ℝ) ≤ 2 := by exact_mod_cast (show l ≤ 2 by omega)
      exact Real.one_le_exp (by nlinarith [mul_le_mul_of_nonneg_left hl' hrate.le])
    refine (abs_sub _ _).trans ((add_le_add (hpart r hr) (hpart r' hr')).trans ?_)
    rw [mul_assoc]
    exact (show D + N + (D + N) ≤ 2 * (D + N + 1) by linarith).trans
      (le_mul_of_one_le_right (by positivity) he)

end SigmaModel.DelReverseResidualBias
