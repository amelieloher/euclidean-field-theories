module

public import SigmaModel.Proofs.Obs.Isometry.MapConstruction
public import SigmaModel.Proofs.Obs.Isometry.DefectComparison

/-!
# Uniform scalar roots and fixed-side differences (Isometry, L999–L1006).
-/

public section
namespace SigmaModel.ObsIsometry

open ObsFold ObsEdgeLift

structure ScalarFamily {A : ℕ → ℝ} {F : FormClass} {p : PreliminaryFamily F}
    {a B : ℝ} (d : DefectFamily A p a B) (lam : ℝ) where
  rate : ℝ
  bound : ℝ
  rate_pos : 0 < rate
  bound_pos : 0 < bound
  data : ∀ first s, d.N / (s.g.side : ℝ)^2 ≤ 1/2 →
    FormDistLe (scalarRoot (d.a₂ lam first s)) 0 rate bound ∧
    (∀ z, scalarRoot (d.a₂ lam first s) (-z) = scalarRoot (d.a₂ lam first s) z) ∧
    kerMul (convKer (scalarRoot (d.a₂ lam first s)))
      (convKer (scalarRoot (d.a₂ lam first s))) = convKer (d.a₂ lam first s)
  turn : ∀ first s, d.N / (s.g.side : ℝ)^2 ≤ 1/2 →
    ∀ z, scalarRoot (d.a₂ lam first s) (quarterTurn z) =
      scalarRoot (d.a₂ lam first s) z
  swap : ∀ first s s', MirrorInput s s' → d.N / (s.g.side : ℝ)^2 ≤ 1/2 →
    d.N / (s'.g.side : ℝ)^2 ≤ 1/2 →
    ∀ z, scalarRoot (d.a₂ lam first s') (swapAxes z) =
      scalarRoot (d.a₂ lam first s) z

theorem exists_scalar_family {A : ℕ → ℝ} {F : FormClass} {p : PreliminaryFamily F}
    {a B : ℝ} (d : DefectFamily A p a B) {lam : ℝ} (ha : 0 ≤ a)
    (hl : 2*d.M + 2 ≤ lam) : Nonempty (ScalarFamily d lam) := by
  have hM := d.M_pos
  have hN := d.N_pos
  have hlam : 0 ≤ lam := by linarith
  let M := d.M + lam + lam * d.N
  have hM₀ : 0 < M := by dsimp [M]; positivity
  obtain ⟨b, C, hb, hC, h⟩ := scalar_root_properties d.b M 1 d.b_pos hM₀ (by norm_num)
  have hdata first s hs := h (d.a₂ lam first s) (d.a₂_bound hlam first s)
    (d.a₂_even ha lam first s) (d.a₂_positive hl first s hs)
  have hR (first : Bool) (s : StepInput A p a B) (hs : d.N / (s.g.side : ℝ)^2 ≤ 1/2) :
      (positiveRoot (scalarCoef (d.a₂ lam first s))).DistLe 0 b (2*C) := by
    rw [scalarRoot_coef]
    simpa only [show scalarCoef 0 = 0 from by funext z i j; simp [scalarCoef]]
      using scalarCoef_dist (hdata first s hs).1
  refine ⟨⟨b, C, hb, hC, hdata, ?_, ?_⟩⟩
  · intro first s hs
    exact scalarRoot_turn d.b_pos hM₀ (by norm_num : (0:ℝ)<1) hb
      (d.a₂_bound hlam first s) (hR first s hs) (d.a₂_even ha lam first s)
      (d.a₂_positive hl first s hs) (d.a₂_turn lam first s)
  · intro first s s' hm hs hs'
    exact scalarRoot_swap d.b_pos hM₀ (by norm_num : (0:ℝ)<1) hb
      (d.a₂_bound hlam first s) (d.a₂_bound hlam first s') (hR first s hs)
      (hR first s' hs') (d.a₂_even ha lam first s) (d.a₂_even ha lam first s')
      (d.a₂_positive hl first s hs) (d.a₂_positive hl first s' hs')
      (d.a₂_swap lam first hm)

theorem scalar_family_comparison {A : ℕ → ℝ} {F : FormClass} {p : PreliminaryFamily F}
    {a B : ℝ} (d : DefectFamily A p a B) {lam : ℝ} (ha : 0 < a) (hB : 0 < B)
    (hl : 2*d.M+2 ≤ lam) {L : ℝ} (hL : 0 ≤ L) (ell : ℕ) (hell : 0 < ell) :
    ∃ b K : ℝ, 0 < b ∧ 0 < K ∧
      ∀ (s s' : StepInput A p a B) (t : ℝ),
        s.g = s'.g → s.g.side = ell → 0 ≤ t →
        d.N / (s.g.side : ℝ)^2 ≤ 1/2 → d.N / (s'.g.side : ℝ)^2 ≤ 1/2 →
        FormDistLe s.κ s'.κ F.rate t → FormDistLe s.κ' s'.κ' F.rate t →
        KernelLe (fun e f : EdgeOf Lattice => s.g.centreDist e.1 f.1 / s.g.side)
          a (s.T - s'.T) (L*t) (L*t) →
        FormDistLe (scalarRoot (d.a₂ lam false s)) (scalarRoot (d.a₂ lam false s')) b (K*t) := by
  let r := min a p.c
  have hr : 0 < r := lt_min ha p.c_pos
  obtain ⟨M, hM, hpair⟩ := step_pair_budget (A := A) p hr
    (min_le_left _ _) (min_le_right _ _) hB hL ell hell
  let N := 3*M^3 + 4*M^4 + 5*M^5 + 4*M^4
  have hN₁ : 0 ≤ 3*M^3 + 4*M^4 + 5*M^5 := by positivity
  have hN₂ : 0 ≤ 4*M^4 := by positivity
  have hN : 0 ≤ N := add_nonneg hN₁ hN₂
  obtain ⟨b, C, hb, hC, hbD, hdef⟩ := d.comparison hr hN ell hell
  have hlam : 0 ≤ lam := by linarith [d.M_pos]
  have hM₀ := d.M_pos
  have hN₀ := d.N_pos
  let Q := d.M + lam + lam*d.N
  have hQ : 0 < Q := by dsimp [Q]; positivity
  obtain ⟨b', K, hb', hK, hd⟩ := scalar_root_difference b Q 1 hb hQ (by norm_num)
  refine ⟨b', K*(C+lam*C), hb', by positivity, ?_⟩
  intro s s' t hg he ht hs hs' hκ hκ' hT
  have hp := defect_comparison (hpair s s' t hg he ht hκ hκ' hT)
  have h₁ := ObsEnergy.kernel_mono hp.1
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hN₂) ht)
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hN₂) ht)
  have h₂ := ObsEnergy.kernel_mono hp.2
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hN₁) ht)
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hN₁) ht)
  obtain ⟨hA, hV⟩ := hdef s s' t hg he ht ha.le h₁ h₂
  have hδ : FormDistLe (lam • deltaCoef) (lam • deltaCoef) b 0 := by
    intro S; simp
  have h := form_dist_add (form_dist_add hA hδ) (form_dist_scale hV (-lam))
  have hD : FormDistLe (d.a₂ lam false s) (d.a₂ lam false s') b ((C+lam*C)*t) := by
    have hh (u : StepInput A p a B) :
        d.acoef u + lam • deltaCoef + (-lam) • d.vcoef u = d.a₂ lam false u := by
      funext z
      simp only [DefectFamily.a₂, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Bool.false_eq_true, ite_false]
      ring
    rw [hh s, hh s', abs_neg, abs_of_nonneg hlam, add_zero] at h
    convert h using 1
    ring
  have hres := hd _ _ (form_dist_mono (d.a₂_bound hlam false s) hbD le_rfl)
    (form_dist_mono (d.a₂_bound hlam false s') hbD le_rfl)
    (d.a₂_even ha.le lam false s) (d.a₂_even ha.le lam false s')
    (d.a₂_positive hl false s hs) (d.a₂_positive hl false s' hs') _ hD
  simpa only [mul_assoc] using hres

end SigmaModel.ObsIsometry
