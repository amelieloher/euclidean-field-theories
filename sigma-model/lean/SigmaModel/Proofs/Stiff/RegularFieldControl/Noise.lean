module

public import SigmaModel.Proofs.Stiff.HistoryInput.Jets
public import SigmaModel.Proofs.Compact.Profiles.PassProfile
public import SigmaModel.Proofs.Compact.Quartic.Geometry
public import SigmaModel.Statements.Stiff.RegularJets

/-!
# The block noise term for RegularFieldControl

P2:L2443, L2465–2471. The observation energy with zero penalty is the incoming
term plus the squared noise chord, whose jets only read one block.
-/

public section

namespace SigmaModel.RegularFieldControl

open Compact Hist Stiff CompactHistoryInput

noncomputable section

/-- A test record used only to instantiate the history jet formulas with zero penalty. -/
def noiseTests (p : PassProfile 1 2) (τ : ℝ) : Tests :=
  ⟨p, 0, 0, 0, τ, 1, 0, 0, 0, 0, 1, 0, 0,
    by simpa only [mul_one] using p, p, by simpa only [mul_one] using p, 0⟩

/-- On the small fine chart the normalized mean is read away from zero. -/
theorem mean_norm_gt_half {g : Grid} {n : ℕ} (hg : g.Legal) (hL : 10 ≤ g.L)
    {φ : ℝ → ℝ} (hφ : IsBump φ) {τ : ℝ} (hτ : 0 ≤ τ) (hsmall : (2 * g.L : ℝ) * τ < 1 / 2)
    (q : Config g.X n) (hq : q ∈ chart τ) (Y : g.Y) :
    1 / 2 < ‖g.mean φ q Y‖ := by
  obtain ⟨x, hx⟩ : ∃ x : g.X, g.index x = Y := by
    by_contra! hn
    have hs := CompactMargins.Q_sum g hg hL hφ Y
    have hz : (∑ x, g.Q φ Y x) = 0 :=
      Finset.sum_eq_zero fun x _ => CompactMargins.Q_zero_of_outside g φ Y x (hn x)
    rw [hz] at hs
    exact zero_ne_one hs
  have hb : ‖g.mean φ q Y - (q x : Amb n)‖ ≤ (2 * g.L : ℝ) * τ := by
    apply CompactMargins.mean_sub_le hg hL hφ q Y (q x : Amb n)
    intro y hy
    have hd : (siteDist y x : ℝ) ≤ 2 * g.L := by
      exact_mod_cast CompactMargins.block_diameter g hg (hy.trans hx.symm)
    have hpath := CompactQuartic.chord_distance q (fun e => (hq e).le) y x
    rw [norm_sub_rev] at hpath
    exact hpath.trans (mul_le_mul_of_nonneg_right hd hτ)
  have hd := norm_sub_norm_le (q x : Amb n) (g.mean φ q Y)
  rw [CompactMinimumTools.norm_unitSpin, norm_sub_rev] at hd
  linarith

variable {g : Grid} {n : ℕ} {φ : ℝ → ℝ} {τ : ℝ}

private theorem noise_energy_eq (p : PassProfile 1 2) (U : Config g.X n → ℝ)
    (r : State g.X g.Y n) :
    U r.1 + g.Wzero φ r.1 r.2 = g.Aincoming φ (noiseTests p τ) U r := by
  simp [Grid.Aincoming, Tests.V, Grid.Nzero, noiseTests]

/-- The incoming energy plus the squared noise chord is smooth on the joint chart. -/
theorem smooth_noise_energy (p : PassProfile 1 2) {U : Config g.X n → ℝ}
    (hU : ContDiffOn ℝ (↑(⊤ : ℕ∞)) (normalizedExtension U) (ambientChart (chart τ)))
    (hmean : ∀ q : Config g.X n, q ∈ chart τ → ∀ Y, g.mean φ q Y ≠ 0) :
    SmoothOn (fun r : State g.X g.Y n => U r.1 + g.Wzero φ r.1 r.2)
      (chart τ ×ˢ chart (4 * τ)) := by
  let t := noiseTests p τ
  let Q : (g.X ⊕ g.Y → Amb n) →L[ℝ] (g.X → Amb n) :=
    ContinuousLinearMap.pi fun x => ContinuousLinearMap.proj (Sum.inl x)
  let O : Set (g.X ⊕ g.Y → Amb n) := ambientChart (splitState ⁻¹' (chart τ ×ˢ chart (4 * τ)))
  have hmap : Set.MapsTo Q O (ambientChart (chart τ)) := by
    intro w hw
    exact ⟨fun x => hw.1 (Sum.inl x), hw.2.1⟩
  have hblock (Y : g.Y) : ContDiffOn ℝ (↑(⊤ : ℕ∞)) (blockTerm φ t Y) O := by
    apply (block_contDiffOn (Sum.inr Y) Sum.inl (g.Q φ Y) (blockFn_contDiff t)).mono
    intro w hw
    refine ⟨⟨hw.1 _, fun x _ => hw.1 _⟩, ?_⟩
    have hq : (fun x => unitSpin (w (Sum.inl x)) (hw.1 _)) ∈ chart τ := hw.2.1
    exact hmean _ hq Y
  have hsm : ContDiffOn ℝ (↑(⊤ : ℕ∞))
      (fun w => normalizedExtension U (Q w) +
        (∑ e : Bond g.fine, bondTerm t e w) + ∑ Y : g.Y, blockTerm φ t Y w) O :=
    ((hU.comp Q.contDiff.contDiffOn hmap).add (ContDiffOn.sum fun e _ w hw =>
      (bondTerm_contDiffAt t e hw.1).contDiffWithinAt)).add (ContDiffOn.sum fun Y _ => hblock Y)
  apply hsm.congr
  intro w hw
  exact energy_split φ t U _ (fun r _ => noise_energy_eq (τ := τ) p U r) hmean w
    ⟨hw.1, hw.2.1⟩

/-- The joint derivative is the fine-field derivative plus the local block derivatives. -/
theorem jointJet_noise_energy (p : PassProfile 1 2) {U : Config g.X n → ℝ}
    (hU : ContDiffOn ℝ (↑(⊤ : ℕ∞)) (normalizedExtension U) (ambientChart (chart τ)))
    (hmean : ∀ q : Config g.X n, q ∈ chart τ → ∀ Y, g.mean φ q Y ≠ 0)
    (r : State g.X g.Y n) (hr : r.1 ∈ chart τ) {m : ℕ}
    (I : Fin m → g.X ⊕ g.Y) (v : Fin m → Amb n) :
    jointJet (fun r => U r.1 + g.Wzero φ r.1 r.2) r I v =
      refPart U r I v + blockSum φ (noiseTests p τ) r I v := by
  have hb (e : Bond g.fine) : bondTerm (n := n) (noiseTests p τ) e = 0 := by
    funext w
    simp [bondTerm, angle, bondFn, noiseTests]
  have hz : bondSum (noiseTests p τ) r I v = 0 := by
    simp [bondSum, hb]
  rw [jointJet_split φ (noiseTests p τ) U _ (fun s _ => noise_energy_eq (τ := τ) p U s)
    hmean hU r hr, hz, add_zero]

/-- The noise jet has the same block bound at every chart radius. -/
theorem noise_jet_bound (p : PassProfile 1 2) (n : ℕ) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ (g : Grid), g.Legal → 10 ≤ g.L →
      ∀ φ, IsBump φ → ∀ (r : State g.X g.Y n), (∀ Y, 1 / 2 < ‖g.mean φ r.1 Y‖) →
        ∀ (τ : ℝ) {m : ℕ} (I : Fin m → g.X ⊕ g.Y) (v : Fin m → Amb n),
          1 ≤ m → m ≤ 9 → (∀ i, ‖v i‖ ≤ 1) →
            |blockSum φ (noiseTests p τ) r I v| ≤
              N * Real.exp (-(diameter (blockLabel g ∘ I) : ℝ)) := by
  obtain ⟨N, hN, h⟩ := block_bound (noiseTests p 0) n
  refine ⟨N, hN, fun g hg hL φ hφ r hr τ m I v hm hm9 hv => ?_⟩
  exact blockSum_bound hg hL hφ (noiseTests p 0) h hN r hr I v hm hm9 hv

/-- Only the block of the selected label can contribute to the noise jet. -/
theorem noise_jet_agrees (p : PassProfile 1 2) {r r' : State g.X g.Y n}
    (hmean : ∀ Y, g.mean φ r.1 Y ≠ 0) (hmean' : ∀ Y, g.mean φ r'.1 Y ≠ 0)
    {m : ℕ} (I : Fin m → g.X ⊕ g.Y) (v : Fin m → Amb n) (i : Fin m)
    (hag : ∀ k, blockLabel g k = blockLabel g (I i) → joinState r k = joinState r' k) :
    blockSum φ (noiseTests p τ) r I v = blockSum φ (noiseTests p τ) r' I v := by
  apply Finset.sum_congr rfl
  intro Y _
  by_cases hY : blockLabel g (I i) = Y
  · refine block_jet_congr φ _ Y (hmean Y) (hmean' Y) (fun k hk => hag k ?_) m _
    exact hk.trans hY.symm
  · rw [block_jet_zero φ _ Y r (hmean Y) I v (j := i) hY,
      block_jet_zero φ _ Y r' (hmean' Y) I v (j := i) hY]

end
end SigmaModel.RegularFieldControl
