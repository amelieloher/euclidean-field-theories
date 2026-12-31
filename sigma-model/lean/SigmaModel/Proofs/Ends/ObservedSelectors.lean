module

public import SigmaModel.Proofs.Ends.ObservedFacts

/-!
# p.cpt.moves (n=3, observation stage, P2:L1651–1754)
All selector clauses on one grid.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact SigmaModel.Replace

namespace SigmaModel

noncomputable section

open Bg.PathGeometry Replace.Compare

/-- Candidates near a patch: squares with a kind and a radius, and noises. -/
abbrev ObservedIndex {g : Grid} (A : Finset g.Y) (ρ kf : ℕ) :=
  (Bool × Fin (kf + 1) × {x : g.X // g.index x ∈ neighbourhood A ρ}) ⊕ neighbourhood A ρ

theorem observedIndex_card {g : Grid} (hg : g.Legal) {A : Finset g.Y} {c : g.Y} {k₀ : ℕ}
    (hA : A ⊆ ball c k₀) (ρ kf : ℕ) :
    Fintype.card (ObservedIndex A ρ kf) ≤
      (2 * ((kf + 1) * (g.L + 1) ^ 2) + 1) * (2 * (2 * k₀ + ρ) + 1) ^ 2 := by
  classical
  have h : (neighbourhood A ρ).card ≤ (2 * (2 * k₀ + ρ) + 1) ^ 2 := by
    refine (Finset.card_le_card fun x hx => ?_).trans (ends_ball_card_le c (2 * k₀ + ρ))
    obtain ⟨y, hy, hdist⟩ := mem_nbhd.mp hx
    rw [Bg.PathGeometry.dist_comm] at hdist
    have h1 := siteDist_of_mem_ball (hA hy)
    have := dist_triangle c y x
    exact mem_ball_of_siteDist (by omega)
  have h2 : Fintype.card {x : g.X // g.index x ∈ neighbourhood A ρ} ≤
      (g.L + 1) ^ 2 * (neighbourhood A ρ).card := by
    rw [Fintype.card_subtype]
    refine Finset.card_le_mul_card_image_of_maps_to (f := g.index)
      (fun x hx => (Finset.mem_filter.mp hx).2) _ fun Y _ => ?_
    refine (Finset.card_le_card fun x hx => ?_).trans
      (CompactMinimumComparison.block_card_bound g hg Y)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
    Fintype.card_coe]
  calc _ ≤ 2 * ((kf + 1) * ((g.L + 1) ^ 2 * (neighbourhood A ρ).card)) +
        (neighbourhood A ρ).card := by gcongr
    _ = (2 * ((kf + 1) * (g.L + 1) ^ 2) + 1) * (neighbourhood A ρ).card := by ring
    _ ≤ _ := by gcongr

def observedFamily {g : Grid}
    (F : g.X → ℕ → (Config (g.X ⊕ g.X) 3 → ℝ) → MoveRule g.X g.Y g.Y g.index id 3)
    (N : g.Y → MoveRule g.X g.Y g.Y g.index id 3)
    (w : Bool → g.X → ℕ → Config (g.X ⊕ g.X) 3 → ℝ) (A : Finset g.Y) (ρ kf : ℕ) :
    ObservedIndex A ρ kf → MoveRule g.X g.Y g.Y g.index id 3
  | .inl i => F i.2.2.val i.2.1 (w i.1 i.2.2.val i.2.1)
  | .inr Y => N Y.val

theorem rulesAgree_endpoints {X Y X' Y' : Type*} {R R' n : ℕ} [NeZero R] [NeZero R']
    {block : X → Site R R} {obs : Y → Site R R} {block' : X' → Site R' R'} {obs' : Y' → Site R' R'}
    {A : Finset (Site R R)} {A' : Finset (Site R' R')} {s : ℕ} {m : Match A A' s}
    {P : RulePatchMap block obs block' obs' m} {j : MoveRule X Y (Site R R) block obs n}
    {j' : MoveRule X' Y' (Site R' R') block' obs' n} (h : P.rulesAgree j j' true) :
    P.rulesAgree j j' false := by
  obtain ⟨h1, h2, h3, h4, e, h5, h6, h7⟩ := h
  exact ⟨h1, h2, h3, h4, e, h5, h6, fun r r' hr => ⟨(h7 r r' hr).1, fun mark =>
    ⟨((h7 r r' hr).2 mark).1, ((h7 r r' hr).2 mark).2.1, ((h7 r r' hr).2 mark).2.2.1, by simp⟩⟩⟩

theorem ruleCarried_endpoints {X Y : Type*} {R n : ℕ} [NeZero R] {block : X → Site R R}
    {obs : Y → Site R R} {σ : Site R R ≃ Site R R} {f : X ≃ X} {h : Y ≃ Y}
    {j j' : MoveRule X Y (Site R R) block obs n} (hj : RuleCarried σ f h true j j') :
    RuleCarried σ f h false j j' := by
  obtain ⟨h1, h2, e, h3, h4, h5⟩ := hj
  exact ⟨h1, h2, e, h3, h4, fun r => ⟨(h5 r).1, fun mark =>
    ⟨((h5 r).2 mark).1, ((h5 r).2 mark).2.1, by simp⟩⟩⟩

/-- Properties of the constructor for squares on one grid. -/
def SquareProps (φ : ℝ → ℝ) (d : Tests) (g : Grid) (Bw : ℕ → ℝ) (kf D₁ : ℕ) (B₁ m τ₀ : ℝ)
    (F : g.X → ℕ → (Config (g.X ⊕ g.X) 3 → ℝ) → MoveRule g.X g.Y g.Y g.index id 3) : Prop :=
  ∀ (y : g.X) (r : ℕ), r ≤ kf → ∀ w, SquareWeight w y r D₁ Bw →
    (F y r w).SquareRule w y r B₁ kf D₁ ∧
    (∀ cnoise, g.NoiseMoves φ d (F y r w) cnoise false) ∧
    ∀ (s : Config g.X 3 × Config g.Y 3) (q' : Config g.X 3),
      s.1 ∈ chart (τ₀ / 8) → q' ∈ chart (τ₀ / 8) →
      (∀ z ∉ ball y r, q' z = s.1 z) → w (joinState (s.1, q')) = 1 → m ≤ (F y r w).mass s

/-- Properties of the noise candidates on one grid. -/
def NoiseProps (φ : ℝ → ℝ) (d : Tests) (g : Grid) (B₂ m c : ℝ)
    (N : g.Y → MoveRule g.X g.Y g.Y g.index id 3) : Prop :=
  ∀ Y : g.Y, (N Y).IsCandidate B₂ Y 0 0 ∧ (N Y).PathMaps B₂ ∧ (∀ mark, (N Y).kind mark = .noise) ∧
    (∀ mark t r, ((N Y).path mark t r).1 = r.1) ∧ g.NoiseMoves φ d (N Y) c true ∧
    (∀ U : Config g.X 3 → ℝ, (N Y).Descends (g.Aincoming φ d U) {r | r.1 ∈ chart d.τ} c ∧
      ∀ b, 1 ≤ b → (N Y).PathDescent (g.Aincoming φ d U) {r | r.1 ∈ chart d.τ} b B₂ c) ∧
    ∀ r ∈ g.running φ d, 2 * d.δ ≤ g.noiseChord φ r.1 r.2 Y → m ≤ (N Y).mass r

/-- All selector clauses of one grid. P2:L1684–1754. -/
theorem observedSelectors {a : ObservationMoveInput 3} {φ : ℝ → ℝ} {d : Tests} (hd : d.Valid)
    {cτ : PassProfile (d.τ / 4) (d.τ / 2)} {cm : PassProfile (1 / 4) (1 / 2)}
    (hg : a.g.Legal) {Cw dstar : ℝ} {Bw : ℕ → ℝ} {k₀ kf D₁ Dsw : ℕ} {b : ℝ} (hb : 1 ≤ b)
    (hpatch : ∀ j, (a.g.movePassData φ d cτ cm b 1 a.A a.S a.j₀ a.M).patch j ⊆
      ball (a.g.testCentre j) k₀)
    (hav : LocalAvailability d a.I.U Cw dstar kf)
    {w : Bool → a.g.X → ℕ → Config (a.g.X ⊕ a.g.X) 3 → ℝ}
    (hw : ReplacementWeights d a.I.U Cw dstar Bw kf D₁ Dsw w)
    {B₁ B₂ B m₁ m₂ c τ₀ : ℝ} (hB₁ : 1 ≤ B₁) (hB₂ : 1 ≤ B₂) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hτ₀ : d.τ ≤ τ₀) (hT : (8 * d.T) ^ (1 / p) < d.τ / 32)
    {F : a.g.X → ℕ → (Config (a.g.X ⊕ a.g.X) 3 → ℝ) → MoveRule a.g.X a.g.Y a.g.Y a.g.index id 3}
    {N : a.g.Y → MoveRule a.g.X a.g.Y a.g.Y a.g.index id 3}
    (hF : SquareProps φ d a.g Bw kf D₁ B₁ m₁ τ₀ F) (hN : NoiseProps φ d a.g B₂ m₂ c N)
    {ρ ρ₂ k D : ℕ} (hρ : 4 * kf + Dsw + 2 * k₀ ≤ ρ)
    (hρ₂ : ρ + 2 * D₁ + 2 * kf + 4 * (d.rcut + 1) + 2 * k₀ ≤ ρ₂)
    (hk : 2 * k₀ + ρ + 2 * kf ≤ k) (hD : 2 * k₀ + ρ₂ ≤ D) (hB : B₁ + B₂ ≤ B)
    (hBover : (((4 * (a.g.L + 1) ^ 2 + 6) * (4 * k + 1) ^ 2 : ℕ) : ℝ) ≤ B) :
    a.Selectors φ d cτ cm b B (min (d.δ ^ 20 / 4) c) 0 c
      (min m₁ m₂ / ((2 * ((kf + 1) * (a.g.L + 1) ^ 2) + 1) * (2 * (2 * k₀ + ρ) + 1) ^ 2 : ℕ))
      k k₀ kf D Dsw false (fun j => MoveRule.mixture (a.g.testCentre j)
        (neighbourhood ((a.g.movePassData φ d cτ cm b 1 a.A a.S a.j₀ a.M).patch j) ρ₂)
        (observedFamily F N w ((a.g.movePassData φ d cτ cm b 1 a.A a.S a.j₀ a.M).patch j) ρ kf)) :=
          by
  have hτ : 0 < d.τ := hd.2.2.2.2.1
  have hδ : 0 < d.δ := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  set q := a.g.movePassData φ d cτ cm b 1 a.A a.S a.j₀ a.M with hq
  have hcentre : ∀ j, a.g.testCentre j ∈ q.patch j := by
    intro j
    refine Finset.mem_union_right _ (CompactPass.centre_ball_subset_guard a.g j (Nat.zero_le _) ?_)
    exact mem_ball_of_siteDist (by rw [(dist_zero_iff _ _).mpr rfl])
  have hi : ∀ {A : Finset a.g.Y} (i : Bool × Fin (kf + 1) × {x : a.g.X // a.g.index x ∈
      neighbourhood A ρ}), (i.2.1 : ℕ) ≤ kf := fun i => by have := i.2.1.2; omega
  have hsq := fun {A : Finset a.g.Y} (i : Bool × Fin (kf + 1) × {x : a.g.X // a.g.index x ∈
      neighbourhood A ρ}) => hF i.2.2.val i.2.1 (hi i) _ (hw i.1 i.2.2.val i.2.1 (hi i)).1
  have hfacts := fun {A : Finset a.g.Y} (i : Bool × Fin (kf + 1) × {x : a.g.X // a.g.index x ∈
      neighbourhood A ρ}) => squareRule_facts hd hw (hi i) (hsq i).1
  let yc : ∀ A : Finset a.g.Y, ObservedIndex A ρ kf → a.g.Y := fun A i => match i with
    | .inl i => a.g.index i.2.2.val
    | .inr Y => Y.val
  have hyc : ∀ A i, yc A i ∈ neighbourhood A ρ := by
    rintro A (i | Y)
    · exact i.2.2.2
    · exact Y.2
  have hcand : ∀ A i, (observedFamily F N w A ρ kf i).IsCandidate (B₁ + B₂) (yc A i) kf D₁ := by
    rintro A (i | Y)
    · exact candidate_mono hB₁ (by linarith) le_rfl le_rfl (hsq i).1.1
    · exact candidate_mono hB₂ (by linarith) (Nat.zero_le _) (Nat.zero_le _) (hN Y.val).1
  have hne : ∀ j, Nonempty (ObservedIndex (q.patch j) ρ kf) := fun j =>
    ⟨.inr ⟨a.g.testCentre j, mem_nbhd.mpr ⟨_, hcentre j, by
      rw [(dist_zero_iff _ _).mpr rfl]; exact Nat.zero_le _⟩⟩⟩
  have hnoisefix : ∀ (Y : a.g.Y) mark r, ((N Y).map mark r).1 = r.1 := by
    intro Y mark r
    rw [← ((hN Y).2.1.1 mark r).2, (hN Y).2.2.2.1]
  have hlabel := fun j =>
    have := hne j
    mixture_label hg (s := observedFamily F N w (q.patch j) ρ kf) (hpatch j) (hcentre j)
      (hyc _) (hcand _) (by linarith) hB hb hρ₂ hk hD
  refine ⟨fun j => ?_, fun j => ?_, fun x => ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hlabel j
    refine ⟨h1, h2, h3, h4, h5, h6, rfl, h7, h8, h9, h10, h11, ?_⟩
    intro Q hQ hQne
    rcases Finset.mem_union.mp hQ with hQ | hQ
    · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hQ
      exact h12 x hQne
    · obtain ⟨Y, _, rfl⟩ := Finset.mem_image.mp hQ
      obtain ⟨z, hz⟩ := hQne
      obtain ⟨hz1, hz2⟩ := Finset.mem_inter.mp hz
      rw [Finset.mem_singleton.mp hz1] at hz2
      exact Finset.singleton_subset_iff.mpr (h13 Y hz2)
  · have := hne j
    refine ⟨?_, ?_, by simp, ?_, ?_, ?_, ?_⟩
    · -- drop of the energy
      rintro r ⟨i | Y, mark⟩ hm hor
      · have hm := (support_mixture (s := observedFamily F N w (q.patch j) ρ kf)).mp hm
        obtain ⟨h1, h2, h3⟩ := (hfacts i).1 r mark hm hor
        refine ⟨h1, h2, ?_⟩
        have hch := ((hsq i).2.1 c r mark hm h1).2.2.2.1 (by rw [(hsq i).1.2.1 mark]; simp)
        have hle := min_le_left (d.δ ^ 20 / 4) c
        change a.g.Aincoming φ d a.I.U ((F _ _ _).map mark r) - a.g.Aincoming φ d a.I.U r ≤ _
        unfold spinEnergy at h3
        unfold Grid.Aincoming Grid.Wzero Grid.Nzero
        simp only [hch]
        linarith
      · have hm := (support_mixture (s := observedFamily F N w (q.patch j) ρ kf)).mp hm
        obtain ⟨h1, h2, h3⟩ := ((hN Y.val).2.2.2.2.2.1 a.I.U).1 r mark hm hor
        exact ⟨h1, h2, h3.trans (neg_le_neg (min_le_right _ _))⟩
    · rintro r ⟨i | Y, mark⟩ hm
      · exact (hfacts i).2.1 r mark
          ((support_mixture (s := observedFamily F N w (q.patch j) ρ kf)).mp hm)
      · intro e
        have h := hnoisefix Y.val mark r
        change (r.1 e.1 = ((N Y.val).map mark r).1 e.1 ∧
          r.1 e.tip = ((N Y.val).map mark r).1 e.tip) ∨ _
        exact Or.inl (by simp [h])
    · rintro r ⟨i | Y, mark⟩ hm hr hk
      · obtain ⟨y, h1, h2, _⟩ := (hfacts i).2.2 r mark
          ((support_mixture (s := observedFamily F N w (q.patch j) ρ kf)).mp hm) hr
          (by rw [(hsq i).1.2.1 mark]; simp)
        exact ⟨y, Finset.mem_biUnion.mpr ⟨.inl i, Finset.mem_univ _, h1⟩,
          certificate_mono (min_le_left _ _) h2, by simp⟩
      · exact absurd ((hN Y.val).2.2.1 mark) hk
    · rintro r ⟨i | Y, mark⟩ hm hr
      · obtain ⟨h1, h2, h3, h4, _⟩ := (hsq i).2.1 c r mark
          ((support_mixture (s := observedFamily F N w (q.patch j) ρ kf)).mp hm) hr
        have hkind : (F i.2.2.val i.2.1 (w i.1 i.2.2.val i.2.1)).kind mark ≠ .noise := by
          rw [(hsq i).1.2.1 mark]; simp
        exact ⟨h1, fun h => absurd h hkind, h3, h4, by simp⟩
      · obtain ⟨h1, h2, h3, h4, _⟩ := (hN Y.val).2.2.2.2.1 r mark
          ((support_mixture (s := observedFamily F N w (q.patch j) ρ kf)).mp hm) hr
        refine ⟨h1, fun h => ?_, h3, h4, by simp⟩
        obtain ⟨h5, Z, h6, h7⟩ := h2 h
        exact ⟨h5, Z, Finset.mem_biUnion.mpr ⟨.inr Y, Finset.mem_univ _, h6⟩, h7⟩
    · rintro ⟨i | Y, mark⟩
      · change (F _ _ _).kind mark ≠ _
        rw [(hsq i).1.2.1 mark]; simp
      · change (N Y.val).kind mark ≠ _
        rw [(hN Y.val).2.2.1 mark]; simp
    · intro r hr hsel
      have hcard := observedIndex_card hg (hpatch j) ρ kf
      have hS : ∀ i, (observedFamily F N w (q.patch j) ρ kf i).IsSelector :=
        fun i => (hcand _ i).1
      have hC : ∀ i r mark, (observedFamily F N w (q.patch j) ρ kf i).fail (r, mark) ≤ B₁ + B₂ :=
        fun i => (hcand _ i).2.2.2.2.2.1.2.1
      have hm0 : 0 ≤ min m₁ m₂ := (lt_min hm₁ hm₂).le
      rcases hsel with ⟨e, he, hδe⟩ | ⟨Y, hY, hδY⟩
      · obtain ⟨high, y, t, q', ht, hy, hacc⟩ := accepted_near (Dsw := Dsw) hd hav hr.1
          ⟨e, Or.inl rfl, by linarith⟩
        have hyn : a.g.index y ∈ neighbourhood (q.patch j) ρ := by
          have h1 := CompactMinimumComparison.index_dist_le a.g hg y e.1
          have h2 := siteDist_of_mem_ball he
          rw [Bg.PathGeometry.dist_comm] at h2
          have h3 := dist_triangle (a.g.index y) (a.g.index e.1) (a.g.testCentre j)
          exact mem_nbhd.mpr ⟨_, hcentre j, by
            change siteDist (a.g.index e.1) (a.g.testCentre j) ≤ _ at h2
            omega⟩
        refine mass_mixture_ge (i := .inl (high, ⟨t, by omega⟩, ⟨y, hyn⟩)) hS hC hm0 hcard ?_
        refine (min_le_left _ _).trans ((hF y t ht _ (hw high y t ht).1).2.2 r q' ?_ ?_ hacc.2.1
          ((hw high y t ht).2.1 r.1 q' hacc))
        · intro f
          have := chord_le_of_ecut hd hr.1 f
          linarith
        · intro f
          have := hacc.2.2.1 f
          linarith
      · have hYn : Y ∈ neighbourhood (q.patch j) ρ := by
          have h2 := siteDist_of_mem_ball hY
          rw [Bg.PathGeometry.dist_comm] at h2
          exact mem_nbhd.mpr ⟨_, hcentre j, by
            change siteDist Y (a.g.testCentre j) ≤ _ at h2
            omega⟩
        refine mass_mixture_ge (i := .inr ⟨Y, hYn⟩) hS hC hm0 hcard ?_
        exact (min_le_right _ _).trans ((hN Y).2.2.2.2.2.2 r hr hδY)
  · classical
    refine le_trans (Nat.cast_le.mpr ?_) hBover
    have hsub : (Finset.univ.filter fun j => x ∈ (MoveRule.mixture (a.g.testCentre j)
        (neighbourhood (q.patch j) ρ₂) (observedFamily F N w (q.patch j) ρ kf)).moving) ⊆
        Finset.univ.filter fun j : a.g.TestLabel => a.g.testCentre j ∈ ball x (2 * k) := by
      intro j hj
      have h1 := siteDist_of_mem_ball ((hlabel j).2.2.2.2.2.2.2.1 (Finset.mem_filter.mp hj).2)
      rw [Bg.PathGeometry.dist_comm] at h1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_ball_of_siteDist h1⟩
    refine (Finset.card_le_card hsub).trans ((label_card hg _).trans ?_)
    have := ends_ball_card_le x (2 * k)
    rw [show 2 * (2 * k) = 4 * k by ring] at this
    gcongr

end
end SigmaModel
