module

public import SigmaModel.Proofs.Moves.ObservationSelectors.ComputedIncrement
public import SigmaModel.Proofs.Moves.ObservationSelectors.EnergyVariation
public import SigmaModel.Proofs.Moves.ObservationSelectors.Perturbation

/-!
# Accuracy of a perturbed local increment for CompactObservationSelectors
P2:L1726–1738.

The computed increment at a nearby read field differs from the true increment
by the retraction error and a term linear in the number of perturbed sites.
-/

public section

open Set SigmaModel.Compact SigmaModel.MovesInitialSelectors

namespace SigmaModel.CompactObservationSelectors

noncomputable section

variable {R n : ℕ} [NeZero R]

theorem computedSpinIncrement_congr {d : Tests} {C agr : ℝ} {s l r : ℕ}
    {U : Config (Site R R) n → ℝ}
    {Δ : Finset (Site R R) → Config (Site R R) n → Config (Site R R) n → ℝ}
    (hΔ : LocalIncrement d.τ C agr s l r U Δ)
    {A : Finset (Site R R)} {y : Site R R} (hA : A ⊆ ball y l)
    (hR : 3 ≤ R) (hr : 1 ≤ r) {q q' v v' : Config (Site R R) n}
    (hq : ∀ x ∉ A, q x = q' x) (hv : ∀ x ∉ A, v x = v' x)
    (h : ∀ x ∈ neighbourhood A r, q x = v x ∧ q' x = v' x) :
    computedSpinIncrement d A r (Δ A) q q' = computedSpinIncrement d A r (Δ A) v v' := by
  unfold computedSpinIncrement
  rw [guardedIncrement_congr hΔ hA hq hv h]
  unfold penaltyIncrement
  apply congrArg (fun u : ℝ => guardedIncrement d.τ A r (Δ A) (v, v') + d.ζ * u)
  refine Finset.sum_congr rfl fun e _ => ?_
  have hp : siteDist e.val.1 e.val.tip = 1 := CompactPenaltyRegularity.siteDist_tip hR _
  have h₀ (x : Site R R) (hx : x ∈ A) : x ∈ neighbourhood A r :=
    mem_nbhd.mpr ⟨x, hx, by simp [siteDist]⟩
  have he : e.val.1 ∈ neighbourhood A r ∧ e.val.tip ∈ neighbourhood A r := by
    rcases e.2 with h | h
    · exact ⟨h₀ _ h, mem_nbhd.mpr ⟨_, h, by rw [Bg.PathGeometry.dist_comm, hp]; exact hr⟩⟩
    · exact ⟨mem_nbhd.mpr ⟨_, h, by rwa [hp]⟩, h₀ _ h⟩
  simp only [chord, (h _ he.1).1, (h _ he.2).1, (h _ he.1).2, (h _ he.2).2]

/-- Every flowed spin stays within twice the magnitude of its signed time. -/
theorem fineFlow_displacement {X : Type*} (hn : 3 ≤ n) (η : X → ℝ)
    (hη : ∀ x, 0 ≤ η x ∧ η x ≤ 1) (z : Sph n) (q : Config X n) (t : ℝ) (x : X) :
    ‖(fineFlow hn η z t q x : Amb n) - q x‖ ≤ 2 * |t| := by
  rw [fineFlow_isProjected hn η z q t x, ← PairTrace.projectedFlow_zero (η x) z (q x)]
  have h := projectedFlow_lipschitz (a := η x) (C := 2) (hη x).1 (by linarith [(hη x).2])
    z (q x) t 0
  simpa only [sub_zero] using h

/-- Uniform approximation on nearby read fields guarded by short chords. -/
theorem computedSpinIncrement_near (hn : 3 ≤ n) :
    ∃ K : ℝ, 1 ≤ K ∧
      ∀ (R : ℕ) [NeZero R], 3 ≤ R →
      ∀ (d : Tests) (U : Config (Site R R) n → ℝ) (C agr J : ℝ) (s l r : ℕ),
      0 < d.τ → d.τ < 1 → 1 ≤ r → 0 ≤ J →
      ∀ (Δ : Finset (Site R R) → Config (Site R R) n → Config (Site R R) n → ℝ),
      LocalIncrement d.τ C agr s l r U Δ →
      ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension (spinEnergy d U)) (ambientChart (chart d.τ)) →
      (∀ q ∈ chart d.τ, ∀ (I : Fin 1 → Site R R) (v : Fin 1 → Amb n),
        (∀ i, ‖v i‖ ≤ 1) → |jet (spinEnergy d U) q I v| ≤ J) →
      ∀ (y : Site R R) (A : Finset (Site R R)), A ⊆ ball y l →
      ∀ (η : Site R R → ℝ), (∀ x, 0 ≤ η x ∧ η x ≤ 1) → (∀ x ∉ A, η x = 0) →
      ∀ (q v : Config (Site R R) n), q ∈ chart d.τ →
      ∀ (w : ℝ), 0 ≤ w → K * w ≤ d.τ / 128 →
      let N := neighbourhood A r
      (∀ x ∈ neighbourhood A (r + 1), ‖(v x : Amb n) - q x‖ ≤ w) →
      (∀ e : Bond R, e.1 ∈ neighbourhood A (r + 1) → e.tip ∈ neighbourhood A (r + 1) →
        chord v e ≤ d.τ / 16) →
      ∀ (z : Sph n) (t : ℝ), |t| ≤ d.τ / 64 →
      |computedSpinIncrement d A r (Δ A) v (fineFlow hn η z t v) -
          (spinEnergy d U (fineFlow hn η z t q) - spinEnergy d U q)| ≤
        C * A.card * Real.exp (-agr * s) + 2 * J * N.card * K ^ 2 * w := by
  obtain ⟨Kf, hKf, hf⟩ := flowSphere_lipschitz_uniform hn 1
  obtain ⟨Ke, hKe, he⟩ := chartEnergy_local_lipschitz n
  let K := max Kf Ke
  have hK : 1 ≤ K := hKf.trans (le_max_left _ _)
  refine ⟨K, hK, ?_⟩
  intro R _ hR d U C agr J s l r hτ hτ₁ hr hJ Δ hΔ hE hjet y A hA η hη hcut q v hq
    w hw hwτ N hnear hch z t ht
  let P := splice N q v
  let f (u : ℝ) := fineFlow hn η z u
  have hA₀ : A ⊆ N := fun x hx => mem_nbhd.mpr ⟨x, hx, by simp [siteDist]⟩
  have hN₀ : N ⊆ neighbourhood A (r + 1) := nbhd_mono (Nat.le_succ _)
  have hN₁ : neighbourhood N 1 ⊆ neighbourhood A (r + 1) := by
    intro x hx
    obtain ⟨a, ha, hxa⟩ := mem_nbhd.mp hx
    exact nbhd_of_dist ha hxa
  have hww : w ≤ K * w := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hK hw
  have hP_ch (e : Bond R) (h : e.1 ∈ N ∨ e.tip ∈ N) : chord P e ≤ d.τ / 16 + 2 * w :=
    splice_chord_le hR hw (fun x hx => hnear x (hN₁ hx))
      (fun e h₁ h₂ => hch e (hN₁ h₁) (hN₁ h₂)) e h
  have hP : P ∈ chart d.τ := by
    intro e
    by_cases hh : e.1 ∈ N ∨ e.tip ∈ N
    · exact (hP_ch e hh).trans_lt (by linarith)
    · simpa only [P, splice, (not_or.mp hh).1, (not_or.mp hh).2, ite_false, chord] using hq e
  have hdist (u : ℝ) (hu : |u| ≤ 1) (x : Site R R) :
      ‖(f u P x : Amb n) - f u q x‖ ≤ K * w := by
    by_cases hx : x ∈ N
    · have hηt : |η x * u| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg (hη x).1]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hη x).2).trans hu
      simp only [f, fineFlow_apply]
      refine (hf (η x * u) hηt z (P x) (q x)).trans ?_
      rw [show P x = v x from ite_eq_left hx]
      exact mul_le_mul (le_max_left _ _) (hnear x (hN₀ hx)) (norm_nonneg _) (by linarith)
    · simp only [f, fineFlow_apply, P, splice, hx, ite_false, sub_self, norm_zero]
      positivity
  have hq_ch (e : Bond R) (hh : e.1 ∈ N ∨ e.tip ∈ N) : chord q e ≤ d.τ / 16 + 2 * w := by
    have ha (x : Site R R) (hx : x ∈ N) : x ∈ neighbourhood A (r + 1) := hN₀ hx
    have hb {a b : Site R R} (ha : a ∈ N) (hb : siteDist b a ≤ 1) :
        b ∈ neighbourhood A (r + 1) := nbhd_of_dist ha hb
    have hd : siteDist e.1 e.tip = 1 := CompactPenaltyRegularity.siteDist_tip hR _
    have hd' : siteDist e.tip e.1 = 1 := by rwa [Bg.PathGeometry.dist_comm]
    have hends : e.1 ∈ neighbourhood A (r + 1) ∧ e.tip ∈ neighbourhood A (r + 1) :=
      hh.elim (fun h => ⟨ha _ h, hb h hd'.le⟩) (fun h => ⟨hb h hd.le, ha _ h⟩)
    linarith [(abs_le.mp (abs_chord_sub_le v q e)).1, hch e hends.1 hends.2,
      hnear _ hends.1, hnear _ hends.2]
  have htau (u : ℝ) (hu : |u| ≤ d.τ / 64) : |u| < d.τ / 8 := by linarith
  have hchartP : f t P ∈ chart d.τ := flow_chart_small_time hη hcut hP
    (fun e h => (hP_ch e (h.imp (hA₀ ·) (hA₀ ·))).trans (by linarith)) z (htau t ht)
  have hclose (u : ℝ) (hu : |u| ≤ d.τ / 64) :
      |spinEnergy d U (f u P) - spinEnergy d U (f u q)| ≤ J * N.card * K ^ 2 * w := by
    have hqu : f u q ∈ chart d.τ := flow_chart_small_time hη hcut hq
      (fun e h => (hq_ch e (h.imp (hA₀ ·) (hA₀ ·))).trans (by linarith)) z (htau u hu)
    have hoff (x : Site R R) (hx : x ∉ N) : f u P x = f u q x := by
      simp only [f, fineFlow_apply, P, splice, hx, ite_false]
    have hch' (e : Bond R) (hh : e.1 ∈ N ∨ e.tip ∈ N) : chord (f u q) e ≤ d.τ / 2 := by
      linarith [(abs_le.mp (abs_chord_sub_le (f u q) q e)).2, hq_ch e hh,
        fineFlow_displacement hn η hη z q u e.1, fineFlow_displacement hn η hη z q u e.tip]
    refine (he R d.τ J (spinEnergy d U) hE hjet (f u q) (f u P) N hqu hoff hch' (K * w)
        (by positivity) (by linarith) (by linarith) (hdist u (by linarith))).trans ?_
    calc
      _ ≤ J * N.card * (K * (K * w)) := by
        gcongr
        exact le_max_right _ _
      _ = _ := by ring
  have h₀ := hclose 0 (by rw [abs_zero]; positivity)
  change |spinEnergy d U (fineFlow hn η z 0 P) - spinEnergy d U (fineFlow hn η z 0 q)| ≤ _
    at h₀
  rw [fineFlow_zero] at h₀
  have hfix (q : Config (Site R R) n) (x : Site R R) (hx : x ∉ A) : q x = f t q x :=
    (fineFlow_fixed hn z t q (hcut x hx)).symm
  rw [computedSpinIncrement_congr hΔ hA hR hr (hfix v) (hfix P) (fun x hx => by
    have h : P x = v x := ite_eq_left hx
    exact ⟨h.symm, by simp only [f, fineFlow_apply, h]⟩)]
  have hinc := computedSpinIncrement_error hΔ hA hP hchartP (hfix P)
  refine (abs_sub_le _ (spinEnergy d U (f t P) - spinEnergy d U P) _).trans ?_
  have hp : |(spinEnergy d U (f t P) - spinEnergy d U P) -
      (spinEnergy d U (f t q) - spinEnergy d U q)| ≤ 2 * J * N.card * K ^ 2 * w := by
    rw [show (spinEnergy d U (f t P) - spinEnergy d U P) -
        (spinEnergy d U (f t q) - spinEnergy d U q) =
      (spinEnergy d U (f t P) - spinEnergy d U (f t q)) -
        (spinEnergy d U P - spinEnergy d U q) by ring]
    exact (abs_sub _ _).trans ((add_le_add (hclose t ht) h₀).trans_eq (by ring))
  exact add_le_add hinc hp

end
end SigmaModel.CompactObservationSelectors
