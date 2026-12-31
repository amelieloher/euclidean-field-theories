module

public import SigmaModel.Proofs.JoinCont.Port.Two.PathSupport
public import SigmaModel.Proofs.JoinCont.Port.One.Exterior
public import SigmaModel.Statements.JoinCont.Ring

/-! # `JoinContExteriorStages`
Iterate annular deformations by reserving a buffer for unit-disk energy tests
(P2:L4158–4160, L4500–4519, C5).

-/

public section

open Set

namespace SigmaModel

namespace JoinContExteriorStages

open MeasureTheory

private theorem annulus_mono {a b a' b' : ℝ} (h : a' ≤ a) (h' : b ≤ b') :
    joinContAnnulus a b ⊆ joinContAnnulus a' b' := fun _ hx => ⟨h.trans_lt hx.1, hx.2.trans_le h'⟩

/-- The iteration, with the hypothesis on the annulus that is still untouched. -/
private theorem iterate_releases (hr : JoinContRingOrRelease.Stmt)
    {l G δ : ℝ} (hl : 0 ≤ l) (hG : 1 ≤ G) (hδ : 0 < δ) (hδ' : δ ≤ 1) (m : ℕ) :
    ∀ a : ℝ, l + 1 < a → ∃ R : ℝ, a + 1 < R ∧
      ∀ v w : JoinContField, JoinContRegular R v → JoinContRegular R w →
      (∀ z ∈ joinContAnnulus a R, joinContEnergy v (Metric.closedBall z 1) ≤ G) →
      Set.EqOn v w (joinContDisk l)ᶜ →
      ∀ c : Sph 3, ∃ (v' w' : JoinContField) (p p' : ℝ → JoinContField),
        JoinContHomotopy R (joinContAnnulus a R)
          (joinContEnergy v (joinContDisk R) + δ) v v' p ∧
        JoinContHomotopy R (joinContAnnulus a R)
          (joinContEnergy w (joinContDisk R) + δ) w w' p' ∧
        Set.EqOn v' w' (joinContDisk l)ᶜ ∧
        ((∃ r, a < r ∧ r < R ∧ JoinContCollar v' r c ∧ JoinContCollar w' r c) ∨
          (joinContEnergy v' (joinContDisk R) ≤ joinContEnergy v (joinContDisk R) -
            m * (δ / 4) ∧
          joinContEnergy w' (joinContDisk R) ≤ joinContEnergy w (joinContDisk R) -
            m * (δ / 4))) := by
  induction m with
  | zero =>
    intro a ha
    refine ⟨a + 2, by linarith, fun v w hv hw _ heq _ => ⟨v, w, fun _ => v, fun _ => w,
      joinContHomotopyConst hv (by linarith), joinContHomotopyConst hw (by linarith),
      heq, Or.inr ⟨by simp, by simp⟩⟩⟩
  | succ m ih =>
    intro a ha
    obtain ⟨b, hab, hr⟩ := hr G δ a hG hδ hδ' (by linarith)
    obtain ⟨R, hR, ih⟩ := ih (b + 1) (by linarith)
    refine ⟨R, by linarith, fun v w hv hw hvG heq c => ?_⟩
    obtain ⟨v₁, p, hp, hcase⟩ := hr R (by linarith) v hv
      (fun z hz => hvG z ⟨hz.1, by linarith [hz.2]⟩) c (δ / 4) (by linarith) le_rfl
    obtain ⟨w₁, p', hp', heq₁, hE⟩ :=
      JoinContAnnulusTransfer.proof R l a b _ hl (by linarith) hab (by linarith) v w v₁ p hw heq hp
    have hs : joinContAnnulus a b ⊆ joinContAnnulus a R := annulus_mono le_rfl (by linarith)
    rw [show joinContEnergy v (joinContDisk R) + δ - joinContEnergy v (joinContDisk R) +
      joinContEnergy w (joinContDisk R) = joinContEnergy w (joinContDisk R) + δ by ring] at hp'
    rcases hcase with hrel | ⟨r, har, hrb, hcol⟩
    · obtain ⟨hv₁, -, hfixed, -⟩ := joinContHomotopyCalculus _ _ _ _ _ _ hp
      have hw₁ := (joinContHomotopyCalculus _ _ _ _ _ _ hp').1
      have hvG' : ∀ z ∈ joinContAnnulus (b + 1) R,
          joinContEnergy v₁ (Metric.closedBall z 1) ≤ G := by
        intro z hz
        refine le_trans (le_of_eq ?_) (hvG z ⟨by linarith [hz.1], hz.2⟩)
        refine setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet fun x hx => ?_
        refine joinCont_density_congr (U := {x | b < ‖x‖})
          (isOpen_lt continuous_const continuous_norm) ?_ ?_
        · exact fun y hy => hfixed fun hy' => absurd hy'.2 (not_lt.2 hy.le)
        · have hx' : ‖z - x‖ ≤ 1 := by simpa [dist_eq_norm, norm_sub_rev] using hx
          have := norm_le_norm_add_norm_sub' z x
          simp only [Set.mem_ofPred_eq]; linarith [hz.1]
      obtain ⟨v', w', q, q', hq, hq', heq', hcase⟩ := ih v₁ w₁ hv₁ hw₁ hvG' heq₁ c
      have hs' : joinContAnnulus (b + 1) R ⊆ joinContAnnulus a R :=
        annulus_mono (by linarith) le_rfl
      obtain ⟨pFinal, hpFinal⟩ := joinContHomotopyTrans _ _ _ _ _ _ _ _
        (widen_homotopy hp hs le_rfl) (widen_homotopy hq hs' (by linarith))
      obtain ⟨qFinal, hqFinal⟩ := joinContHomotopyTrans _ _ _ _ _ _ _ _
        (widen_homotopy hp' hs le_rfl) (widen_homotopy hq' hs' (by linarith))
      refine ⟨v', w', pFinal, qFinal, hpFinal, hqFinal, heq', ?_⟩
      rcases hcase with ⟨r, h1, h2, h3⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨r, by linarith, h2, h3⟩
      · right; push_cast; constructor <;> linarith
    · exact ⟨v₁, w₁, p, p', widen_homotopy hp hs le_rfl, widen_homotopy hp' hs le_rfl, heq₁,
        Or.inl ⟨r, har, by linarith, hcol, collar_transfer (by linarith) heq₁ hcol⟩⟩

/-- Iterate the annular ring-or-release construction with a unit-disk buffer. -/
theorem proof_of (hr : JoinContRingOrRelease.Stmt) :
    JoinContExteriorStages.Stmt := by
  intro l a G δ hl ha hG hδ hδ' m
  obtain ⟨R, hR, h⟩ := iterate_releases hr hl hG hδ hδ' m a ha
  exact ⟨R, hR, fun v w hv hw hvG _ heq => h v w hv hw (fun z hz => hvG z (by
    simp only [joinContDisk, Metric.mem_closedBall, dist_zero_right]; exact hz.2.le)) heq⟩

end JoinContExteriorStages
end SigmaModel
