module

public import SigmaModel.Proofs.Step.WindowRetained.RotationFactorTail
public import SigmaModel.Proofs.Step.WindowRetained.OriginTailSums

/-! Uniform polynomial jets for the finite ordinary first and repeated sums,
LowWindowRetainedBound, L2028–L2034. -/

public section

namespace SigmaModel.WindowRetained

open Classical Finset LiftFlatScore

theorem origin_physical_tail (n : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (X : StepOn ℝ n Lattice Lattice) (B P : Finset Lattice) (Y : Lattice)
      (L : Finset (StepLabel Lattice Lattice)) (Z : X.free B ∅ × Fin n → ℝ)
      (T t : ℝ) (r : ℕ) (δ κ : ℝ),
      RetainedReadGeometry X r δ κ → PhysicalTermScale X B T → CutoffPathScale X T t →
      C ≤ T → ‖Z‖ ≤ T → 0 < X.u' → P ⊆ B →
      (∀ a, a ∈ L ↔ a.order < 6 ∧ X.supp a ⊆ P) →
      (∀ V : Config Lattice n, (∀ e ∈ Periods.plane.bondsIn P,
        ‖Periods.plane.diff V e‖ < 4*X.u') →
        ∀ m ≤ 8, ∀ A : Fin m → Lattice → Skew n,
        (∀ i x v, ‖Matrix.toEuclideanLin (A i x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
          X.u'*(1+(Periods.plane.graphDist x Y:ℝ))^8*‖v‖) →
        ∀ y ∈ B, LiftFlatScore.JetAt 8
          (fun z => (constantExtension P Y (rotateSpins A z V) y : Amb n)) 0 T) →
      ∀ o j, let E := Periods.plane.bondsIn P
        let D := 9*T^280000
        let Q := 15*T^6
        Periods.plane.SmoothLe 8 X.u' Y E (originFirst X B P Y L o j · Z) (D*Q) ∧
        Periods.plane.SmoothLe 8 X.u' Y E (originRepeat X B P Y L o · Z)
          ((2*D+(9:ℝ)^11*(Nat.factorial 8:ℝ)*D^2)*Q^2) := by
  obtain ⟨C,hC,h⟩ := factor_smooth_tail n
  refine ⟨C,hC,?_⟩
  intro X B P Y L Z T t r δ κ hg hs hcut hCT hZ hu hPB hL hpath o j E D Q
  have hT : 1 ≤ T := by linarith [hs.large]
  have hlabel (i : Fin 2) (a : StepLabel Lattice Lattice) (ha : a ∈ originLabels L o i) :
      Periods.plane.SmoothLe 8 X.u' Y E
        (fun V => X.factor (X.calmState B (constantExtension P Y V) Z) a)
        (D*labelCharge X a) ∧
      Periods.plane.SmoothLe 8 X.u' Y E
        (fun V => X.factor (X.calmState B (constantExtension P Y V) Z) (repeatedLabel a))
        (D*labelCharge X a^2) := by
    obtain ⟨ha',k,hk,R,rfl⟩ := mem_filter.mp ha
    have hk' := (ordinaryKinds_mem i k).mp hk
    have hk'' : k.order = 2 ∨ (k.order = 4 ∧ k ≠ .smooth) := by
      by_cases hi : i = 0
      · subst i
        exact Or.inl hk'.1
      · have hi' : i = 1 := by omega
        subst i
        exact Or.inr hk'
    have hh := h X B P Y Z T t k o R r δ κ hg hs hcut hCT hZ
      (((hL _).mp ha').2.trans hPB) hk'' hpath
    exact hh
  have hcounts (i : Fin 2) : ∑ a ∈ originLabels L o i, labelCharge X a ≤ Q := by
    obtain ⟨A,hA⟩ := hg.grid
    have hPcard : (P.card:ℝ) ≤ T := (by exact_mod_cast card_le_card hPB :
      (P.card:ℝ) ≤ B.card).trans hs.block_card
    have hsite : ((X.sites P).card:ℝ) ≤ T := (by
      exact_mod_cast card_le_card (ExpMarginals.sites_mono X hPB) :
      ((X.sites P).card:ℝ) ≤ (X.sites B).card).trans hs.site_card
    exact origin_charge_bound X hA.lawful hg.coarse P o i T hT hPcard hsite hs.charge L hL
  exact ⟨origin_first_tail_sum X B P Y L Z o j D Q (by dsimp [D]; positivity)
      (hcounts j) (fun a ha => (hlabel j a ha).1),
    origin_repeat_tail_sum X B P Y L Z o D Q (by dsimp [D]; positivity)
      (by dsimp [Q]; positivity) hu (hcounts 0) (hlabel 0)⟩

end SigmaModel.WindowRetained
