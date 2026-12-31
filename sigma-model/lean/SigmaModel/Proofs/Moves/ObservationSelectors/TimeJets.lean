module

public import SigmaModel.Proofs.Moves.ObservationSelectors.Flow
public import SigmaModel.Proofs.Moves.PenaltyJets.LocalJetOperator
public import SigmaModel.Proofs.Compact.LocalCentres.Pullback
public import SigmaModel.Proofs.Hist.Smooth.Jets
public import SigmaModel.Proofs.Lift.FlatScore.JetBounds

/-!
# Uniform time derivatives for CompactObservationSelectors
P2:L1594–1598, L1732–1734.

Only the sites on which the spatial cutoff is nonzero contribute to the time derivatives.
-/

public section

open Filter Set SigmaModel.Compact SigmaModel.MovesInitialSelectors
open SigmaModel.LiftFlatScore SigmaModel.MovesMixture

namespace SigmaModel.CompactObservationSelectors

noncomputable section

private theorem freeze_jet {X : Type*} [Fintype X] [DecidableEq X] {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {m : ℕ} {F : (X → V) → W} {s : Set (X → V)} (hs : IsOpen s)
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F s) {q : X → V} (hq : q ∈ s)
    (A : Finset X) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ j, 1 ≤ j → j ≤ m → ∀ (I : Fin j → X) (v : Fin j → V), (∀ i, ‖v i‖ ≤ 1) →
      ‖iteratedFDeriv ℝ j F q (fun i => Pi.single (I i) (v i))‖ ≤ C) :
    JetAt m (fun v => F (fun x => if x ∈ A then v x else q x) - F q) q
      (C * (max 1 (A.card : ℝ)) ^ m) := by
  let L : (X → V) →L[ℝ] (X → V) :=
    ContinuousLinearMap.pi fun x => if x ∈ A then ContinuousLinearMap.proj x else 0
  let a : X → V := fun x => if x ∈ A then 0 else q x
  have he (v : X → V) : a + L v = fun x => if x ∈ A then v x else q x := by
    funext x
    by_cases hx : x ∈ A <;> simp [a, L, hx]
  have heq : a + L q = q := by rw [he]; simp
  have hcont : ContDiffAt ℝ (⊤ : ℕ∞) (fun v => F (a + L v)) q := by
    apply ContDiffAt.comp (g := F) q
    · rw [heq]
      exact hF.contDiffAt (hs.mem_nhds hq)
    · exact contDiffAt_const.add L.contDiff.contDiffAt
  have hfd (j : ℕ) (hj : 1 ≤ j) (hjm : j ≤ m) :
      ‖iteratedFDeriv ℝ j (fun v => F (a + L v)) q‖ ≤ C * (A.card : ℝ) ^ j := by
    have hcomp := PenaltyJets.iteratedFDeriv_comp_affine_of_isOpen hs hF L a q
      (by rw [heq]; exact hq) j
    rw [heq] at hcomp
    refine CompactLocalJetOperatorBound.norm_le_of_single
      (T := iteratedFDeriv ℝ j (fun v => F (a + L v)) q) A L ?_ ?_ hC ?_
    · intro v
      funext x
      rw [Finset.sum_apply, Finset.sum_pi_single]
      by_cases hx : x ∈ A <;> simp [L, hx]
    · have hl (v : X → V) : L (L v) = L v := by
        funext x
        by_cases hx : x ∈ A <;> simp [L, hx]
      rw [hcomp]
      ext v
      simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, hl]
    · intro I v hv
      rw [hcomp, ContinuousMultilinearMap.compContinuousLinearMap_apply]
      have hL (i : Fin j) : L (Pi.single (I i) (v i)) =
          Pi.single (I i) (if I i ∈ A then v i else 0) := by
        funext x
        by_cases hx : x = I i
        · subst x
          by_cases hi : I i ∈ A <;> simp [L, hi]
        · by_cases hx' : x ∈ A <;> simp [L, hx', hx]
      simp only [hL]
      exact h j hj hjm I _ fun i => by
        split_ifs <;> simp [hv i]
  simp only [← he]
  refine ⟨(hcont.sub contDiffAt_const).of_le (by simp), fun j hj => ?_⟩
  rcases Nat.eq_zero_or_pos j with rfl | hp
  · rw [norm_iteratedFDeriv_zero, heq, sub_self, norm_zero]
    positivity
  · change ‖iteratedFDeriv ℝ j ((fun v => F (a + L v)) - fun _ => F q) q‖ ≤ _
    rw [iteratedFDeriv_sub_apply (hcont.of_le (by simp)) contDiffAt_const,
      iteratedFDeriv_const_of_ne hp.ne']
    simp only [Pi.zero_apply, sub_zero]
    refine (hfd j hp hj).trans (mul_le_mul_of_nonneg_left ?_ hC)
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_max_right _ _) _).trans
      (pow_le_pow_right₀ (le_max_left _ _) hj)

/-- Projected-flow time jets on a fixed compact time interval. -/
theorem projectedFlow_time_jet (n m : ℕ) (hn : 3 ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (η : ℝ) (z q : Sph n), 0 ≤ η → η ≤ 1 →
      ∀ t : ℝ, |t| ≤ 1 → JetAt m (fun u => projectedFlow η u z q) t C := by
  let F := flowFamily hn 2
  let K := F.K ×ˢ Metric.sphere (0 : Amb n) 1
  have hK : IsCompact K := F.compact.prod (isCompact_sphere _ _)
  have hKV : K ⊆ F.V := by
    rintro ⟨p, v⟩ ⟨hp, hv⟩
    let q : Sph n := ⟨v, hv⟩
    exact F.mapsTo_V hp q
  obtain ⟨C, hC, hCj⟩ := JetAt.compact (r := m) hK fun p hp =>
    (F.smooth.contDiffAt (F.isOpen_V.mem_nhds (hKV hp))).of_le (by simp)
  refine ⟨C, zero_le_one.trans hC, fun η z q hη hη' t ht => ?_⟩
  let L : ℝ →L[ℝ] (ℝ × Amb n) × Amb n :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (((η, 0), 0) : (ℝ × Amb n) × Amb n)
  let a : (ℝ × Amb n) × Amb n := ((0, z), q)
  have ha (u : ℝ) : a + L u = ((η * u, (z : Amb n)), (q : Amb n)) := by
    simp [a, L, mul_comm]
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
    simp [L, Prod.norm_def, abs_of_nonneg hη, mul_comm, mul_le_of_le_one_left
      (abs_nonneg u) hη']
  have hp (u : ℝ) (hu : |η * u| ≤ 2) : a + L u ∈ K := by
    rw [ha]
    exact ⟨flowFamily_mem hn hu z, q.2⟩
  have ht₁ : |η * t| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hη]
    exact (mul_le_of_le_one_left (abs_nonneg t) hη').trans ht
  have hc : Continuous (fun u : ℝ => |η * u|) := (continuous_const.mul continuous_id).abs
  have he : ∀ᶠ u in nhds t, projectedFlow η u z q = F.G (a + L u) := by
    filter_upwards [hc.continuousAt.eventually_lt continuousAt_const
      (show |η * t| < 2 from ht₁.trans_lt (by norm_num))]
      with u hu
    have hmem : (η * u, (z : Amb n)) ∈ F.K := flowFamily_mem hn hu.le z
    rw [ha, F.G_spin hmem, flowFamily_g, flowSphere_coe]
    exact projectedFlow_scale _ _ _ _
  have hmain := JetAt.affine L a (hCj _ (hp t (ht₁.trans (by norm_num))))
  rw [max_eq_left hL, one_pow, mul_one] at hmain
  exact hmain.congr he

/-- An upper bound for all site jets on the chart gives a time-derivative bound for a projected
flow with finite support. Only third-order regularity is read from the energy. -/
theorem flow_time_third (n : ℕ) (hn : 3 ≤ n) (N : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    ∃ D : ℝ, 0 < D ∧ ∀ (R : ℕ) [NeZero R] (τ : ℝ)
      (F : Config (Site R R) n → ℝ),
      ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension F) (ambientChart (chart τ)) →
      (∀ q ∈ chart τ, ∀ j, 1 ≤ j → j ≤ 3 →
        ∀ (I : Fin j → Site R R) (v : Fin j → Amb n), (∀ i, ‖v i‖ ≤ 1) →
          |jet F q I v| ≤ C) →
      ∀ (A : Finset (Site R R)), A.card ≤ N → ∀ (η : Site R R → ℝ),
        (∀ x, 0 ≤ η x ∧ η x ≤ 1) → (∀ x ∉ A, η x = 0) →
      ∀ (z : Sph n) (q : Config (Site R R) n) (t : ℝ), |t| ≤ 1 →
      fineFlow hn η z t q ∈ chart τ →
      let f := fun u => normalizedExtension F (fun x => projectedFlow (η x) u z (q x))
      ContDiffAt ℝ 3 f t ∧ |deriv (deriv (deriv f)) t| ≤ D := by
  obtain ⟨J, hJ, hJets⟩ := projectedFlow_time_jet n 3 hn
  let D := 1 + (3 : ℕ).factorial * (C * (max 1 (N : ℝ)) ^ 3) * (max 1 J) ^ 3
  refine ⟨D, by positivity, fun R _ τ F hF hjets A hA η hη hη₀ z q t ht hq => ?_⟩
  intro f
  let q' := fineFlow hn η z t q
  let Q : ℝ → Site R R → Amb n := fun u x => projectedFlow (η x) u z (q x)
  have hq' : Q t = fun x => (q' x : Amb n) :=
    funext fun x => (fineFlow_isProjected hn η z q t x).symm
  have hQ (x : Site R R) := hJets (η x) z (q x) (hη x).1 (hη x).2 t ht
  have hQt : JetAt 3 Q t J := by
    have hs : ContDiffAt ℝ 3 Q t := contDiffAt_pi.mpr fun x => (hQ x).smooth
    exact ⟨hs, fun j hj => HistoryRuleSmooth.norm_iteratedFDeriv_pi_le hJ
      (hs.of_le (by exact_mod_cast hj)) fun x => (hQ x).norm_le j hj⟩
  have hG := freeze_jet (CompactLocalCentres.isOpen_ambientChart _
    (CompactLocalCentres.isOpen_chart τ)) hF
    (CompactLocalCentres.ambientChart_coe _ q' hq) A hC
    (fun j hj hj' I v hv => by simpa [jet, Real.norm_eq_abs] using hjets q' hq j hj hj' I v hv)
  have hG' : JetAt 3 (fun v => normalizedExtension F
        (fun x => if x ∈ A then v x else Q t x) - normalizedExtension F (Q t)) (Q t)
        (C * max 1 (A.card : ℝ) ^ 3) := by
    simpa only [hq'] using hG
  have hcomp := hQt.comp hG'
  have he : (fun u => f u - f t) = (fun v => normalizedExtension F
        (fun x => if x ∈ A then v x else Q t x) - normalizedExtension F (Q t)) ∘ Q := by
    funext u
    change normalizedExtension F (Q u) - normalizedExtension F (Q t) = _
    congr 2
    funext x
    by_cases hx : x ∈ A
    · simp [hx]
    · simp [Q, hx, hη₀ x hx, projectedFlow]
  rw [← he] at hcomp
  have hs : ContDiffAt ℝ 3 f t := by
    have h := hcomp.smooth.add (contDiffAt_const (c := f t))
    simpa only [sub_add_cancel, Nat.cast_ofNat] using h
  have hnorm := hcomp.norm_le 3 le_rfl
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv] at hnorm
  have hc : iteratedDeriv 3 (fun u => f u - f t) = deriv (deriv (deriv f)) := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ,
      show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, deriv_sub_const_fun]
  rw [hc, Real.norm_eq_abs] at hnorm
  have h3 : |deriv (deriv (deriv f)) t| ≤
      (3 : ℕ).factorial * (C * max 1 (A.card : ℝ) ^ 3) * max 1 J ^ 3 := hnorm
  have hcard : (A.card : ℝ) ≤ N := by exact_mod_cast hA
  have hpow : max 1 (A.card : ℝ) ^ 3 ≤ max 1 (N : ℝ) ^ 3 :=
    pow_le_pow_left₀ (le_trans zero_le_one (le_max_left _ _)) (max_le_max_left _ hcard) _
  refine ⟨hs, h3.trans ?_⟩
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hpow hC) (Nat.cast_nonneg _)) (by positivity)).trans
    (le_add_of_nonneg_left zero_le_one)

end
end SigmaModel.CompactObservationSelectors


