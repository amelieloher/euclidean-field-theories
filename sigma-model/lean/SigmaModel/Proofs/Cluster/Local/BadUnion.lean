module

public import SigmaModel.Proofs.Cluster.Chains.Distance
public import SigmaModel.Proofs.Cluster.Grid.LabelAction
public import SigmaModel.Proofs.Cluster.Selection.CornerGeometry

/-!
# ScreenBadUnion
The number of local label pairs and the witness equivalence at L6157.

-/

public section

namespace SigmaModel

variable {a b : ℕ}

private theorem arcAt_congr_on_corners {t w : ℕ} (o : Site t w) (S : ℕ)
    (g h : ScreenLabels (Site a b)) (x : Site t w)
    (hc : ∀ z ∈ screenCorners (screenOwner a b o S x), g z = h z) :
    screenArcAt o S g x = screenArcAt o S h x := by
  have h0 := hc (screenOwner a b o S x) (by simp [screenCorners])
  have h1 := hc (screenOwner a b o S x + (1, 0)) (by simp [screenCorners])
  have h2 := hc (screenOwner a b o S x + (0, 1)) (by simp [screenCorners])
  simp only [screenArcAt, h0, h1, h2]

private theorem arcAt_self_mul_star {t w : ℕ} (o : Site t w) (S : ℕ)
    (g : ScreenLabels (Site a b)) (x : Site t w) :
    screenArcAt o S g x * star (screenArcAt o S g x) = 1 := by
  have hu : ‖screenArcAt o S g x‖ = 1 := by
    unfold screenArcAt
    dsimp only
    split <;> exact (ScreenLabelAction.proof.1 _ _).2.2 _
  rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hu, mul_one]
  exact Quaternion.coe_one

private theorem relativeArc_local [NeZero a] [NeZero b] {t w : ℕ}
    (o : Site t w) (S : ℕ) (v : Site a b) (old new : ScreenLabels (Site a b))
    (h : screenAgreesOff (screenUnitBall v) old new) (x : Site t w) :
    screenRelativeArc o S (fun z => if siteMaxDist v z ≤ 2 then old z else 0)
      (fun z => if siteMaxDist v z ≤ 2 then new z else 0) x = screenRelativeArc o S old new x := by
  unfold screenRelativeArc
  by_cases hx : ∃ z ∈ screenCorners (screenOwner a b o S x), z ∈ screenUnitBall v
  · obtain ⟨z, hz, hzb⟩ := hx
    have h2 : ∀ y ∈ screenCorners (screenOwner a b o S x), siteMaxDist v y ≤ 2 := fun y hy => by
      have hzy := (ScreenChains.mem_unitBall_iff z y).mp
        (ScreenSelection.corner_mem_unitBall hz hy)
      have hvz := (ScreenChains.mem_unitBall_iff v z).mp hzb
      exact (ScreenChains.maxDist_triangle v z y).trans (by omega)
    have e1 := arcAt_congr_on_corners o S (fun z => if siteMaxDist v z ≤ 2 then new z else 0) new x
      fun y hy => by simp [h2 y hy]
    have e2 := arcAt_congr_on_corners o S (fun z => if siteMaxDist v z ≤ 2 then old z else 0) old x
      fun y hy => by simp [h2 y hy]
    rw [e1, e2]
  · push Not at hx
    rw [arcAt_congr_on_corners o S new old x fun y hy => (h y (hx y hy)).symm, arcAt_self_mul_star,
      arcAt_congr_on_corners o S (fun z => if siteMaxDist v z ≤ 2 then new z else 0)
        (fun z => if siteMaxDist v z ≤ 2 then old z else 0) x fun y hy => by
          simp only [h y (hx y hy)], arcAt_self_mul_star]

theorem ScreenBadUnion.proof : ScreenBadUnion.Stmt := by
  classical
  intro n a b t w S _ _ _ _ hn _ β ε o v
  have hmem (p : ScreenLabels (Site a b) × ScreenLabels (Site a b)) :
      p ∈ screenLocalPairs v ↔ screenAgreesOff (screenUnitBall v) p.1 p.2 ∧
        ∀ z, 2 < siteMaxDist v z → p.1 z = 0 ∧ p.2 z = 0 := by
    simp [screenLocalPairs]
  refine ⟨?_, fun η q => ⟨?_, ?_⟩⟩
  · let B2 := Finset.univ.filter fun z : Site a b => siteMaxDist v z ≤ 2
    let B1 := screenUnitBall v
    let φ : ScreenLabels (Site a b) × ScreenLabels (Site a b) → (B2 → ZMod 4) × (B1 → ZMod 4) :=
      fun p => (fun z => p.1 z, fun z => p.2 z)
    have hinj : Set.InjOn φ (↑(screenLocalPairs v) : Set _) := by
      intro p hp p' hp' he
      obtain ⟨h1, h2⟩ := (hmem p).mp hp
      obtain ⟨h1', h2'⟩ := (hmem p').mp hp'
      have e1 : p.1 = p'.1 := by
        funext z
        by_cases hz : siteMaxDist v z ≤ 2
        · exact congrFun (congrArg Prod.fst he) ⟨z, by simp [B2, hz]⟩
        · rw [(h2 z (not_le.mp hz)).1, (h2' z (not_le.mp hz)).1]
      refine Prod.ext e1 ?_
      funext z
      by_cases hz : z ∈ B1
      · exact congrFun (congrArg Prod.snd he) ⟨z, hz⟩
      · rw [← h1 z hz, ← h1' z hz, e1]
    have h3 := Finset.card_le_card_of_injOn (t := Finset.univ) φ (fun _ _ => Finset.mem_univ _) hinj
    refine h3.trans ?_
    have c2 : B2.card ≤ 25 := ScreenChains.ball_card v 2
    have c1 : B1.card ≤ 9 := ScreenChains.ball_card v 1
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, ZMod.card,
      Fintype.card_coe, Fintype.card_coe, ← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  · rintro ⟨old, new, h, hε⟩
    refine ⟨(fun z => if siteMaxDist v z ≤ 2 then old z else 0,
      fun z => if siteMaxDist v z ≤ 2 then new z else 0), (hmem _).mpr ⟨?_, ?_⟩, ?_⟩
    · intro z hz
      simp only [h z hz]
    · intro z hz
      simp [not_le.mpr hz]
    · have hc : ∀ G : Finset (Site t w), screenChanged hn o S G
          (fun z => if siteMaxDist v z ≤ 2 then old z else 0)
          (fun z => if siteMaxDist v z ≤ 2 then new z else 0) q =
            screenChanged hn o S G old new q := by
        intro G; funext x
        unfold screenChanged
        rw [relativeArc_local o S v old new h x]
      have he : screenLocalRatio hn β o S (screenBox S (screenVertex o S v)) η q
          (fun z => if siteMaxDist v z ≤ 2 then old z else 0)
          (fun z => if siteMaxDist v z ≤ 2 then new z else 0) =
          screenLocalRatio hn β o S (screenBox S (screenVertex o S v)) η q old new := by
        unfold screenLocalRatio
        dsimp only
        rw [hc]
      change ε / 2 < |screenLocalRatio hn β o S (screenBox S (screenVertex o S v)) η q
        (fun z => if siteMaxDist v z ≤ 2 then old z else 0)
        (fun z => if siteMaxDist v z ≤ 2 then new z else 0)|
      exact he.symm ▸ hε
  · rintro ⟨p, hp, hε⟩
    exact ⟨p.1, p.2, ((hmem p).mp hp).1, hε⟩

end SigmaModel
