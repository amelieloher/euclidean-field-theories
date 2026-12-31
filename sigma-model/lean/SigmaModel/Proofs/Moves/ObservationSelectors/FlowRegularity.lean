module

public import SigmaModel.Proofs.Moves.ObservationSelectors.Flow
public import SigmaModel.Proofs.Moves.ObservationSelectors.TransportJets
public import SigmaModel.Proofs.Hist.Smooth.Jacobian
public import SigmaModel.Proofs.Moves.Closed.CompactAreaChange
public import SigmaModel.Proofs.Hist.Areas.ProductArea

/-!
# Regularity of the transported paths for CompactObservationSelectors
P2:L1710–1714, L1722.

The compact parameters of the projected flow and the two block means bound the jets.
A bound on the number of fine spins and observations moved bounds the area Jacobian.
-/

public section

open MeasureTheory Set SigmaModel.Compact SigmaModel.MovesInitialSelectors

namespace SigmaModel.CompactObservationSelectors

noncomputable section

variable {n : ℕ}

/-- The fine flow and its observation lift have uniform jets for bounded time and cutoff. -/
theorem observedFlow_smoothBound (M : MeanTransport n) (hn : 3 ≤ n) (m : ℕ)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (g : Grid) (φ : ℝ → ℝ), IsBump φ →
      ∀ (η : g.X → ℝ), (∀ x, 0 ≤ η x ∧ η x ≤ 1) →
      ∀ (z : Sph n) (t : ℝ), |t| ≤ t₀ →
      smoothBound (fun q x => (stateMap (observedFlow M φ hn η z t) q x : Amb n)) m B := by
  obtain ⟨A, hA, hSite⟩ := (flowFamily hn t₀).exists_smoothBound m
  obtain ⟨B, hB, hLift⟩ := lift_smoothBound M m hA
  refine ⟨B, hB, fun g φ hφ η hη z t ht => hLift g φ hφ _ ?_⟩
  let param : g.X ⊕ g.Y → ℝ × Amb n :=
    Sum.elim (fun x => (η x * t, z)) (fun _ => (0, z))
  have hp : ∀ x, param x ∈ (flowFamily hn t₀).K := by
    rintro (x | Y)
    · apply flowFamily_mem hn _ z
      simp only [abs_mul, abs_of_nonneg (hη x).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hη x).2).trans ht
    · exact flowFamily_mem hn (by simpa using ht₀) z
  exact hSite (g.X ⊕ g.Y) _ param hp fun q x => by
    cases x with
    | inl x =>
      change fineFlow hn η z t (q ∘ Sum.inl) x = (flowFamily hn t₀).g (param (.inl x)) (q (.inl x))
      rw [fineFlow_apply, show param (.inl x) = (η x * t, (z : Amb n)) from rfl, flowFamily_g]
      rfl
    | inr Y =>
      change q (.inr Y) = (flowFamily hn t₀).g (param (.inr Y)) (q (.inr Y))
      rw [show param (.inr Y) = (0, (z : Amb n)) from rfl, flowFamily_g, flowSphere_zero]
      rfl

/-- A sphere-product equivalence moving at most N coordinates has a uniform area Jacobian bound
from uniform first derivative bounds in both directions. -/
theorem areaJac_bounds_of_bounded_support (hn : 3 ≤ n) (N : ℕ) (B : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (Z : Type) [Fintype Z] [DecidableEq Z]
      (F : Config Z n ≃ Config Z n) (S : Finset Z), S.card ≤ N →
      (∀ q x, x ∉ S → F q x = q x) → Measurable F → Measurable F.symm →
      smoothBound (fun q x => (F q x : Amb n)) 1 B →
      smoothBound (fun q x => (F.symm q x : Amb n)) 1 B →
      ∀ q, C⁻¹ ≤ areaJac F q ∧ areaJac F q ≤ C ∧
        C⁻¹ ≤ areaJac F.symm q ∧ areaJac F.symm q ≤ C := by
  obtain ⟨C₀, hC₀⟩ := HistoryRuleSmooth.exists_areaJac_jet_bound n 0 N B
  let C := max 1 C₀
  have hC : 1 ≤ C := le_max_left _ _
  have hCp : 0 < C := zero_lt_one.trans_le hC
  refine ⟨C, hC, fun Z _ _ F S hS hfix hf hfi hF hFi q => ?_⟩
  have hFinv (r : Config Z n) (x : Z) (hx : x ∉ S) : F.symm r x = r x := by
    have h := hfix (F.symm r) x hx
    rw [Equiv.apply_symm_apply] at h
    exact h.symm
  have hrF : ContDiffOn ℝ 1 (radialMap F) (ambientChart Set.univ) :=
    (HistoryRuleSmooth.contDiffOn_radial _ hF.1).of_le (by simp)
  have hrFi : ContDiffOn ℝ 1 (radialMap F.symm) (ambientChart Set.univ) :=
    (HistoryRuleSmooth.contDiffOn_radial _ hFi.1).of_le (by simp)
  have hj := (CompactAreaChange.proof Z n hn F hf hfi hrF hrFi).1
  have hji := (CompactAreaChange.proof Z n hn F.symm hfi (by simpa only [Equiv.symm_symm] using hf)
    hrFi (by simpa only [Equiv.symm_symm] using hrF)).1
  have upper (G : Config Z n → Config Z n) (hG : smoothBound (fun r x => (G r x : Amb n)) 1 B)
      (hfixed : ∀ r x, x ∉ S → G r x = r x) (hpos : ∀ r, 0 < areaJac G r) (r : Config Z n) :
      areaJac G r ≤ C := by
    have h := hC₀ Z G S hS hfixed hpos hG.1 hG.2 r
    rw [norm_iteratedFDeriv_zero, CompactLocalCentres.normalizedExtension_coe,
      Real.norm_of_nonneg (hpos r).le] at h
    exact h.trans (le_max_right _ _)
  have h₁ := upper F hF hfix (fun r => (hj r).1)
  have h₂ := upper F.symm hFi hFinv (fun r => (hji r).1)
  refine ⟨(inv_le_iff_one_le_mul₀' hCp).mpr ?_, h₁ q,
    (inv_le_iff_one_le_mul₀' hCp).mpr ?_, h₂ q⟩
  · rw [← (hj q).2]
    exact mul_le_mul_of_nonneg_right (h₂ (F q)) (hj q).1.le
  · have h := (hji q).2
    rw [Equiv.symm_symm] at h
    rw [← h]
    exact mul_le_mul_of_nonneg_right (h₁ (F.symm q)) (hji q).1.le

/-- The observation component is smooth in the path time. -/
theorem observedFlow_time_smooth (M : MeanTransport n) (φ : ℝ → ℝ) (hn : 3 ≤ n)
    {g : Grid} (η : g.X → ℝ) (z : Sph n) (t₀ : ℝ) (r : Config g.X n × Config g.Y n)
    (x : g.X ⊕ g.Y) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t =>
      (joinState (observedFlow M φ hn η z (t₀ * t) r) x : Amb n)) := by
  have hs (x : g.X) : ContDiff ℝ (⊤ : ℕ∞) (fun t =>
      (fineFlow hn η z (t₀ * t) r.1 x : Amb n)) := by
    rw [show (fun t => (fineFlow hn η z (t₀ * t) r.1 x : Amb n)) =
      (fun t => projectedFlow (η x) (t₀ * t) z (r.1 x)) from
      funext fun t => fineFlow_isProjected hn η z r.1 (t₀ * t) x]
    exact (contDiff_projectedFlow (η x) z (r.1 x)).comp (contDiff_const.mul contDiff_id)
  cases x with
  | inl x => exact hs x
  | inr Y =>
    have hm : ContDiff ℝ (⊤ : ℕ∞) (fun t =>
        g.mean φ (fineFlow hn η z (t₀ * t) r.1) Y) := by
      unfold Grid.mean
      exact ContDiff.sum fun x _ => (hs x).const_smul _
    simp only [joinState, observedFlow, MeanTransport.lift_apply,
      Sum.elim_inr, MeanTransport.carry_apply, MeanTransport.spin_coe]
    exact (M.smooth.comp (contDiff_const.prodMk hm)).clm_apply contDiff_const

/-- The time-Lipschitz bound of the lifted flow is uniform in the period. -/
theorem observedFlow_time_lipschitz (M : MeanTransport n) (hn : 3 ≤ n)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (g : Grid) (φ : ℝ → ℝ), IsBump φ →
      ∀ (η : g.X → ℝ), (∀ x, 0 ≤ η x ∧ η x ≤ 1) →
      ∀ (z : Sph n) (r : Config g.X n × Config g.Y n) (s t : ℝ) (x : g.X ⊕ g.Y),
        ‖(joinState (observedFlow M φ hn η z (t₀ * s) r) x : Amb n) -
          (joinState (observedFlow M φ hn η z (t₀ * t) r) x : Amb n)‖ ≤ B * |s - t| := by
  let F : (Amb n × Amb n) × Amb n → Amb n := fun v => M.T v.1 v.2
  have hF : ContDiff ℝ (⊤ : ℕ∞) F := (M.smooth.comp contDiff_fst).clm_apply contDiff_snd
  let K := Metric.closedBall (0 : (Amb n × Amb n) × Amb n) 1
  obtain ⟨D, hD, hjet⟩ := LiftFlatScore.JetAt.compact (r := 1) (isCompact_closedBall _ _)
    (fun x (_ : x ∈ K) => (hF.contDiffAt (x := x)).of_le (by simp))
  have hFder : ∀ x ∈ K, ‖fderiv ℝ F x‖ ≤ D := by
    intro x hx
    simpa only [norm_iteratedFDeriv_one] using (hjet x hx).norm_le 1 le_rfl
  have hLip : ∀ x ∈ K, ∀ y ∈ K, ‖F x - F y‖ ≤ D * ‖x - y‖ := by
    have hd := hF.differentiable (by simp)
    exact fun x hx y hy => (convex_closedBall _ _).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun u _ => (hd u).hasFDerivAt.hasFDerivWithinAt) hFder hy hx
  refine ⟨D * (2 * t₀), by positivity, fun g φ hφ η hη z r s t x => ?_⟩
  let q (v : ℝ) := fineFlow hn η z (t₀ * v) r.1
  have hspin (x : g.X) : ‖(q s x : Amb n) - q t x‖ ≤ 2 * t₀ * |s - t| := by
    unfold q
    rw [fineFlow_isProjected hn η z r.1 (t₀ * s) x,
      fineFlow_isProjected hn η z r.1 (t₀ * t) x]
    have h := projectedFlow_lipschitz (C := 2) (hη x).1 (by linarith [(hη x).2])
      z (r.1 x) (t₀ * s) (t₀ * t)
    rwa [← mul_sub, abs_mul, abs_of_nonneg ht₀, ← mul_assoc] at h
  cases x with
  | inl x =>
    refine (hspin x).trans ?_
    rw [mul_assoc D]
    exact le_mul_of_one_le_left (by positivity) hD
  | inr Y =>
    let W (u : ℝ) := ((g.mean φ r.1 Y, g.mean φ (q u) Y), (r.2 Y : Amb n))
    have hW (u : ℝ) : W u ∈ K := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hm (q : Config g.X n) : ‖g.mean φ q Y‖ ≤ 1 := by
        unfold Grid.mean
        calc
          _ ≤ ∑ x, ‖g.Q φ Y x • (q x : Amb n)‖ := norm_sum_le _ _
          _ = ∑ x, g.Q φ Y x := Finset.sum_congr rfl fun x _ => by
            rw [norm_smul, Real.norm_of_nonneg (CompactMargins.Q_nonneg g hφ Y x),
              norm_eq_of_mem_sphere, mul_one]
          _ ≤ 1 := by
            simp only [Grid.Q, ← Finset.sum_div]
            by_cases h : ∑ x : g.X, g.raw φ Y x = 0 <;> simp [h]
      exact max_le (max_le (hm _) (hm _)) (norm_eq_of_mem_sphere _).le
    have hv : ‖W s - W t‖ ≤ 2 * t₀ * |s - t| := by
      simp only [W, Prod.sub_def, Prod.norm_def, sub_self, norm_zero, max_le_iff]
      exact ⟨⟨by positivity, MeanTransport.mean_displacement φ hφ _ _ _ (by positivity) hspin⟩,
        by positivity⟩
    change ‖F (W s) - F (W t)‖ ≤ _
    rw [mul_assoc D]
    exact (hLip _ (hW s) _ (hW t)).trans
      (mul_le_mul_of_nonneg_left hv (zero_le_one.trans hD))

/-- Area bounds for the observation lift depend on the number of fine spins in the cutoff. -/
theorem observedFlow_areaJac (M : MeanTransport n) (hn : 3 ≤ n) (N : ℕ)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (g : Grid) (φ : ℝ → ℝ), IsBump φ →
      ∀ (η : g.X → ℝ), (∀ x, 0 ≤ η x ∧ η x ≤ 1) →
      ∀ (A : Finset g.X), A.card ≤ N → (∀ x ∉ A, η x = 0) →
      ∀ (z : Sph n) (t : ℝ), |t| ≤ t₀ → ∀ q,
        B⁻¹ ≤ areaJac (stateMap (observedFlow M φ hn η z t)) q ∧
        areaJac (stateMap (observedFlow M φ hn η z t)) q ≤ B := by
  obtain ⟨D, -, hsm⟩ := observedFlow_smoothBound M hn 1 ht₀
  obtain ⟨B, hB, hjac⟩ := areaJac_bounds_of_bounded_support hn (2 * N) D
  refine ⟨B, hB, fun g φ hφ η hη A hA hfix z t ht q => ?_⟩
  let S : Finset (g.X ⊕ g.Y) := A.image Sum.inl ∪ (A.image g.index).image Sum.inr
  let T := HistoryRuleAreas.stateEquiv (observedFlow M φ hn η z t)
  have hT : ∀ v, T v = stateMap (observedFlow M φ hn η z t) v :=
    HistoryRuleAreas.stateEquiv_apply _
  have hTi : ∀ v, T.symm v = stateMap (observedFlow M φ hn η z (-t)) v := by
    intro v
    rw [HistoryRuleAreas.stateEquiv_symm_apply, observedFlow_neg]
  have hF : smoothBound (fun q x => (T q x : Amb n)) 1 D := by
    simp only [hT]
    exact hsm g φ hφ η hη z t ht
  have hFi : smoothBound (fun q x => (T.symm q x : Amb n)) 1 D := by
    simp only [hTi]
    exact hsm g φ hφ η hη z (-t) (by rwa [abs_neg])
  have hFmeas : Measurable T := HistoryRuleAreas.measurable_of_continuousOn_radialMap
    (HistoryRuleSmooth.contDiffOn_radial _ hF.1).continuousOn
  have hFimeas : Measurable T.symm := HistoryRuleAreas.measurable_of_continuousOn_radialMap
    (HistoryRuleSmooth.contDiffOn_radial _ hFi.1).continuousOn
  have hS : S.card ≤ 2 * N := by
    have hf : (A.image (Sum.inl : g.X → g.X ⊕ g.Y)).card ≤ A.card := Finset.card_image_le
    have ho : ((A.image g.index).image (Sum.inr : g.Y → g.X ⊕ g.Y)).card ≤ A.card :=
      Finset.card_image_le.trans Finset.card_image_le
    have hu := Finset.card_union_le (A.image (Sum.inl : g.X → g.X ⊕ g.Y))
      ((A.image g.index).image Sum.inr)
    change S.card ≤ (A.image Sum.inl).card + ((A.image g.index).image Sum.inr).card at hu
    omega
  have hfixed (v : Config (g.X ⊕ g.Y) n) (x : g.X ⊕ g.Y) (hx : x ∉ S) : T v x = v x := by
    rw [hT]
    cases x with
    | inl x =>
      have hx' : x ∉ A := fun h => hx (Finset.mem_union_left _ (Finset.mem_image_of_mem _ h))
      exact fineFlow_fixed hn z t _ (hfix x hx')
    | inr Y =>
      have hY : Y ∉ A.image g.index :=
        fun h => hx (Finset.mem_union_right _ (Finset.mem_image_of_mem _ h))
      exact M.lift_fixed φ _ (fun q x hx =>
        fineFlow_fixed hn z t q (hfix x (fun h => hx (Finset.mem_image_of_mem _ h))))
        (splitState v) hY
  have h := hjac _ T S hS hfixed hFmeas hFimeas hF hFi q
  have hfun : (T : Config (g.X ⊕ g.Y) n → Config (g.X ⊕ g.Y) n) =
      stateMap (observedFlow M φ hn η z t) := funext hT
  rw [hfun] at h
  exact ⟨h.1, h.2.1⟩

end
end SigmaModel.CompactObservationSelectors
