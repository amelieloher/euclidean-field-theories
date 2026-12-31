module

public import SigmaModel.Proofs.Moves.ObservationSelectors.Candidate
public import SigmaModel.Proofs.Moves.ObservationSelectors.FlowRegularity

/-!
# Smooth maps of the spin candidates for CompactObservationSelectors
P2:L1710–1714, L1722.

Both time directions are represented by the same family at opposite times.
-/

public section

open SigmaModel.Compact SigmaModel.MovesMixture

namespace SigmaModel.CompactObservationSelectors

noncomputable section

/-- Uniform bounds for the candidate's maps, independent of the choice of its weight. -/
theorem flowCandidate_regular {n : ℕ} (M : MeanTransport n) (hn : 3 ≤ n) (N : ℕ)
    {Tmax : ℝ} (hTmax : 0 ≤ Tmax) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (g : Grid) (φ : ℝ → ℝ), IsBump φ →
      ∀ (η : g.X → ℝ), (∀ x, 0 ≤ η x ∧ η x ≤ 1) →
      ∀ (A : Finset g.X), A.card ≤ N → (∀ x ∉ A, η x = 0) →
      ∀ (t₀ : ℝ), 0 ≤ t₀ → t₀ ≤ Tmax →
      ∀ (w : State g n × Sph n → ℝ) (centre : g.Y) (moving patch : Finset g.Y),
        A.image g.index ⊆ moving →
        let rule := flowCandidate M φ hn η t₀ w centre moving patch
        rule.SmoothMaps C ∧ rule.PathMaps C := by
  obtain ⟨D, hD, hjac⟩ := observedFlow_areaJac M hn N hTmax
  obtain ⟨K, hK, hjet⟩ := observedFlow_smoothBound M hn 10 hTmax
  obtain ⟨L, hL, hspeed⟩ := observedFlow_time_lipschitz M hn hTmax
  let C := D + K + L
  have hDC : D ≤ C := by dsimp [C]; linarith
  have hKC : K ≤ C := by dsimp [C]; linarith
  have hLC : L ≤ C := by dsimp [C]; linarith
  have hC := hD.trans hDC
  refine ⟨C, hC, fun g φ hφ η hη A hA hfix t₀ ht₀ ht₀' w centre moving patch hmov => ?_⟩
  intro rule
  let map := fun z t => observedFlow M φ hn η z t
  have hmaps (z : Sph n) (t : ℝ) (ht : |t| ≤ Tmax) :
      smoothBound (fun q x => (stateMap (map z t) q x : Amb n)) 10 C :=
    smoothBound_of_le (hjet g φ hφ η hη z t ht) hKC
  have hj (z : Sph n) (t : ℝ) (ht : |t| ≤ Tmax) (q : Config (g.X ⊕ g.Y) n) :
      C⁻¹ ≤ areaJac (stateMap (map z t)) q ∧ areaJac (stateMap (map z t)) q ≤ C := by
    obtain ⟨h₁, h₂⟩ := hjac g φ hφ η hη A hA hfix z t ht q
    exact ⟨(inv_anti₀ (zero_lt_one.trans_le hD) hDC).trans h₁, h₂.trans hDC⟩
  have ht (u : ℝ) (h₀ : 0 ≤ u) (h₁ : u ≤ 1) : |t₀ * u| ≤ Tmax := by
    rw [abs_of_nonneg (mul_nonneg ht₀ h₀)]
    exact (mul_le_of_le_one_right ht₀ h₁).trans ht₀'
  have htp : |t₀| ≤ Tmax := by rwa [abs_of_nonneg ht₀]
  have htm : |(-t₀)| ≤ Tmax := by rwa [abs_neg]
  have hmap (z : Sph n) : rule.map z = map z t₀ := flowCandidate_map z
  have hinv (z : Sph n) : (rule.map z).symm = map z (-t₀) := flowCandidate_inv z
  have htmap (z : Sph n) (t : ℝ) (q : State g n) : rule.path z t q = map z (t₀ * t) q :=
    flowCandidate_path z t q
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro (z : Sph n)
    dsimp only
    rw [hinv z, hmap z]
    exact ⟨hmaps z t₀ htp, hmaps z (-t₀) htm, fun q =>
      ⟨(hj z t₀ htp q).1, (hj z t₀ htp q).2, (hj z (-t₀) htm q).1, (hj z (-t₀) htm q).2⟩⟩
  · intro m
    obtain ⟨B, -, h⟩ := observedFlow_smoothBound M hn m hTmax
    refine ⟨B, fun (z : Sph n) => ?_⟩
    rw [hinv z, hmap z]
    exact ⟨h g φ hφ η hη z t₀ htp, h g φ hφ η hη z (-t₀) htm⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro (z : Sph n) q
      rw [htmap, htmap, mul_zero, mul_one, hmap]
      dsimp only [map]
      rw [observedFlow_zero]
      exact ⟨rfl, rfl⟩
    · intro (z : Sph n) t ht₁ ht₂
      let f := fineFlow hn η z (t₀ * t)
      let a := fun q => M.carry φ q (f q)
      have he : triangular f a = map z (t₀ * t) := rfl
      have hei : (triangular f a).symm = map z (-(t₀ * t)) := by
        rw [he]
        dsimp only [map]
        rw [observedFlow_neg]
      have hs : ∀ x, g.index x ∉ moving → η x = 0 :=
        fun x hx => hfix x (fun h => hx (hmov (Finset.mem_image_of_mem _ h)))
      refine ⟨f, a, fun r => ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
      · rw [he, htmap]
      · rw [hei, htmap, mul_neg]
      · intro x hx
        rw [htmap]
        exact fineFlow_fixed hn z _ _ (hs x hx)
      · intro Y hY
        rw [htmap]
        exact M.lift_fixed φ f (fun q x hx => fineFlow_fixed hn z _ q (hs x hx)) r hY
      · rw [he]
        exact observedFlow_blockwise M φ hn η z (t₀ * t)
      · rw [hei]
        exact observedFlow_blockwise M φ hn η z (-(t₀ * t))
      · rw [he]
        exact HistoryRuleSmooth.contDiffOn_radial _ (hmaps z _ (ht t ht₁ ht₂)).1
      · rw [hei]
        exact HistoryRuleSmooth.contDiffOn_radial _ (hmaps z _ (by simpa using ht t ht₁ ht₂)).1
      · rw [hei]
        exact fun q => (hj z _ (by simpa using ht t ht₁ ht₂) q).2
    · intro (z : Sph n) r x
      simp only [htmap]
      exact observedFlow_time_smooth M φ hn η z t₀ r x
    · intro (z : Sph n) r s t hs hs' ht₁ ht₂ x
      simp only [htmap]
      by_cases hT : Tmax = 0
      · have hz : t₀ = 0 := by linarith
        simp only [hz, zero_mul, sub_self, norm_zero]
        positivity
      · have hp := lt_of_le_of_ne hTmax (Ne.symm hT)
        have h := hspeed g φ hφ η hη z r (t₀ / Tmax * s) (t₀ / Tmax * t) x
        have he (u : ℝ) : Tmax * (t₀ / Tmax * u) = t₀ * u := by
          rw [← mul_assoc, mul_comm Tmax, div_mul_cancel₀ _ hT]
        rw [he, he, ← mul_sub, abs_mul, abs_of_nonneg (div_nonneg ht₀ hTmax)] at h
        refine h.trans ?_
        rw [← mul_assoc L]
        exact mul_le_mul_of_nonneg_right
          ((mul_le_of_le_one_right hL ((div_le_one hp).mpr ht₀')).trans hLC) (abs_nonneg _)

end
end SigmaModel.CompactObservationSelectors

