module

public import SigmaModel.Proofs.Loc.Near.SiteChanges

/-! Comparison with the signed cover for `LocDerivativeNear` (L2884–L2895,
L2975–L2988, L3004). -/

public section

namespace SigmaModel.LocNear

open Classical in
theorem cover_changes (hfill : LocRegionFilling.Stmt) (hdiff : LocCoverDifference.Stmt)
    (n : ℕ) (hn : 3 ≤ n) (C E C_M P : ℝ)
    (hC : 0 ≤ C) (hE : 1 ≤ E) (hCM : 0 < C_M) (hP : E + 10 < P) :
    ∃ ε c C' b₀ : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 0 < c ∧ 0 < C' ∧ 1 < b₀ ∧
      ∀ (b u ω : ℝ) (t w M l : ℕ) [NeZero t] [NeZero w],
        b₀ ≤ b → 0 < u → (Real.sqrt b)⁻¹ ≤ u → 1 ≤ M → (M : ℝ) ≤ C_M * Real.log b ^ 2 →
        b ^ (P + 4) ≤ (min t w : ℝ) → b ^ (P + 3) ≤ (l : ℝ) →
        ω ≤ Real.exp (-(Real.log b) ^ 100) →
        3 ≤ t → 3 ≤ w → 1 ≤ ⌈b ^ 2⌉₊ → 4 ≤ ε * u * ⌈b ^ 2⌉₊ →
        1 ≤ (min t w : ℝ) * ε * u →
        let T := Periods.square t w
        ∀ (K : StepRules) (i : ℕ) (V : WeightFamily ℝ n (Site t w))
          (F : TermFamily ℝ n (Site t w)) (U : Config (Site t w) n → ℝ),
        V.IsRegular T M u 64 ω →
        LocSiteOscillation C E b U (fun z => locExponent T K i b u F false 0 z z) →
        (∃ c₀, ∀ z, T.coverSum V u z =
          Real.exp (c₀ - U z - locExponent T K i b u F false 0 z z)) →
        0 < K.geom.rStar →
        ∀ (base : Config (Site t w) n) (S : Finset (Site t w)),
        (∀ e : EdgeOf (Site t w), e.1 ∈ S ∨ T.tip e ∈ S → ‖T.diff base e‖ ≤ u / 2) →
        (∀ x ∈ S, ∀ e ∈ locMarks T base ε u,
          l ≤ min (T.graphDist x e.1) (T.graphDist x (T.tip e))) →
        (∀ x ∈ S, locSparseAt T (locMarks T base ε u) b P l x) →
        ∀ q : Config (Site t w) n, LocRegionNear base q ε u → (∀ x ∉ S, q x = base x) →
        |(U q + locExponent T K i b u F false 0 base q) -
          (U base + locExponent T K i b u F false 0 base base)| ≤
          S.card * (C' * Real.exp (-c * l / (M : ℝ) ^ 2)) := by
  obtain ⟨ε₀, hε₀, hfill⟩ := hfill n hn
  let ε := min ε₀ 1
  have hε : 0 < ε := lt_min hε₀ zero_lt_one
  have hε1 : ε ≤ 1 := min_le_right _ _
  obtain ⟨c, C', b₀, hc, hC', hb₀, hdiff⟩ :=
    hdiff n hn C E C_M ε hC hE hCM hε hε1 P hP
  refine ⟨ε, c, C', b₀, hε, hε1, hc, hC', hb₀, ?_⟩
  intro b u ω t w M l _ _ hb hu hg hM hM' hside hl hω ht hw hm hm' htu T K i V F U
    hV hosc hcover hR base S hshort hmarks hsparse q hnear hfixed
  obtain ⟨fill, hf, hout⟩ := hfill t w ⌈b ^ 2⌉₊ ht hw hm ε u hε
    (min_le_left _ _) hε1 hu hm' htu base
  let err := C' * Real.exp (-c * l / (M : ℝ) ^ 2)
  refine frozen_cover_change T K i b u ε err F V S base q U hu.le hε1 hR hshort
    hcover (fun x hx p v hp hpv => ?_) hnear hfixed
  have hpv' : LocRegionNear base
      (@Function.update (Site t w) (fun _ => Sph n) instDecidableEqProd p x v) ε u := by
    have hdec : (instDecidableEqProd : DecidableEq (Site t w)) = Classical.decEq _ :=
      Subsingleton.elim _ _
    rwa [hdec]
  let f := fun z : Config (Site t w) n => locExponent T K i b u F false 0 z z
  have hbase := hdiff b u ω t w M l hb hu hg hM hM' hside hl hω
    V hV U f hosc hcover base fill
    (fun a ha => (hf a ha).2) (fun p hp a ha => (hout p hp).1 a ha)
  have h := (hbase x (hsparse x hx) p v hp hpv').1 (hmarks x hx)
  have heq : @Function.update (Site t w) (fun _ => Sph n) instDecidableEqProd p x v =
      @Function.update (Site t w) (fun _ => Sph n) (Classical.decEq _) p x v := by
    rw [show (instDecidableEqProd : DecidableEq (Site t w)) = Classical.decEq _ from
      Subsingleton.elim _ _]
  change |Real.log ((Periods.square t w).coverSum V u
    (@Function.update (Site t w) (fun _ => Sph n) instDecidableEqProd p x v)) -
      Real.log ((Periods.square t w).coverSum V u p)| ≤ err at h
  rwa [heq] at h

end SigmaModel.LocNear
