module

public import SigmaModel.Proofs.Ends.Square
public import SigmaModel.Statements.Moves.EndpointAssembly

/-!
# p.cpt.moves (n=3, last stage, P2:L1651–1769)
The terminal selectors from the availability, the smoothed tests and the rule of one square.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact SigmaModel.Replace

namespace SigmaModel

noncomputable section

open Bg.PathGeometry Replace.Compare

/-- The availability on one torus, as a proposition of its own. -/
def LocalAvailability {R : ℕ} [NeZero R] (d : Tests) (U : Config (Site R R) 3 → ℝ) (Cw dstar : ℝ)
    (kf : ℕ) : Prop :=
  ∀ q : Config (Site R R) 3, Ecut d.rate q ≤ 6 * d.T → ∀ (x : Site R R) (high : Bool),
    (if high then 3 * d.T < weightedEnergy d.rate q x
      else ∃ e : Bond R, (e.1 = x ∨ e.tip = x) ∧ d.δ ≤ chord q e) →
    ∃ (y : Site R R) (r : ℕ) (q' : Config (Site R R) 3), y ∈ ball x kf ∧ r ≤ kf ∧
      (∀ z ∉ ball y r, q' z = q z) ∧ (∀ e, chord q' e ≤ d.τ / 16) ∧
      spinEnergy d U q' - spinEnergy d U q ≤ -d.δ ^ 20 ∧
      ((r < 3 * ⌊1 / d.rate⌋₊ ∧ replacementBalance q q' (ball y r) ≤ -2 * dstar) ∨
        (high = false ∧ OrdinaryReplacementTest d Cw (d.T / 8) q q' (ball y r)))

/-- One accepted candidate near a selecting site: either the ordinary move, or a filling near a
site where the switch is off. P2:L1688–1700. -/
theorem accepted_near {R : ℕ} [NeZero R] {d : Tests} (hd : d.Valid) {U : Config (Site R R) 3 → ℝ}
    {Cw dstar : ℝ} {kf Dsw : ℕ} (hav : LocalAvailability d U Cw dstar kf)
    {q : Config (Site R R) 3} (hq : Ecut d.rate q ≤ 6 * d.T) {x : Site R R}
    (hx : ∃ e : Bond R, (e.1 = x ∨ e.tip = x) ∧ d.δ ≤ chord q e) :
    ∃ (high : Bool) (y : Site R R) (r : ℕ) (q' : Config (Site R R) 3), r ≤ kf ∧
      siteDist y x ≤ 4 * kf + Dsw ∧ ReplacementAccepted d U Cw dstar Dsw high y r q q' := by
  have hT : 0 < d.T := hd.2.2.2.2.2.2.2.1
  obtain ⟨y, r, q', hy, hr, h1, h2, h3, h4⟩ := hav q hq x false (by simpa using hx)
  have hyx := siteDist_of_mem_ball hy
  rw [dist_comm] at hyx
  rcases h4 with h4 | ⟨_, h4⟩
  · exact ⟨true, y, r, q', hr, by omega, hq, h1, h2, h3, by simpa using h4⟩
  by_cases hs : ∀ z, siteDist z y ≤ Dsw → d.Ezero q z ≤ (3.2 : ℝ) * d.T
  · exact ⟨false, y, r, q', hr, by omega, hq, h1, h2, h3, by
      simp only [Bool.false_eq_true, ite_false]
      exact ⟨h4, hs⟩⟩
  push Not at hs
  obtain ⟨z, hz, hE⟩ := hs
  have hW : 3 * d.T < weightedEnergy d.rate q z := by
    have := ezero_le d q z
    linarith
  obtain ⟨y', r', q'', hy', hr', g1, g2, g3, g4⟩ := hav q hq z true (by simpa using hW)
  have g4 := g4.resolve_right (by simp)
  have hyz := siteDist_of_mem_ball hy'
  rw [Bg.PathGeometry.dist_comm z y'] at hyz
  have t1 := dist_triangle y' z y
  have t2 := dist_triangle y' y x
  exact ⟨true, y', r', q'', hr', by omega, hq, g1, g2, g3, by simpa using g4⟩

/-- The mass of the selector of one bond. P2:L1748–1753. -/
theorem squareSelector_mass {R : ℕ} [NeZero R] {d : Tests} (hd : d.Valid)
    {U : Config (Site R R) 3 → ℝ} {Cw dstar : ℝ} {Bw : ℕ → ℝ} {kf D₁ Dsw : ℕ}
    (hav : LocalAvailability d U Cw dstar kf)
    {w : Bool → Site R R → ℕ → Config (Site R R ⊕ Site R R) 3 → ℝ}
    (hw : ReplacementWeights d U Cw dstar Bw kf D₁ Dsw w) {B₁ m : ℝ} (hm : 0 < m)
    {F : Site R R → ℕ → (Config (Site R R ⊕ Site R R) 3 → ℝ) →
      MoveRule (Site R R) Empty (Site R R) id noObs 3}
    (hF : ∀ y r, r ≤ kf → ∀ w, SquareWeight w y r D₁ Bw → (F y r w).SquareRule w y r B₁ kf D₁ ∧
      ∀ (s : Config (Site R R) 3 × Config Empty 3) (q' : Config (Site R R) 3),
        (∀ z ∉ ball y r, q' z = s.1 z) → w (joinState (s.1, q')) = 1 → m ≤ (F y r w).mass s)
    {ρ ρ₂ : ℕ} (hρ : 4 * kf + Dsw ≤ ρ) (e : Bond R)
    {r : Config (Site R R) 3 × Config Empty 3} (hr : r.1 ∈ endpointRunning d)
    (he : 2 * d.δ ≤ chord r.1 e) :
    m / (2 * ((kf + 1) * (2 * (2 * ρ + 1) ^ 2)) : ℕ) ≤ (squareSelector F w ρ ρ₂ kf e).mass r := by
  have hδ : 0 < d.δ := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨high, y, t, q', ht, hy, hacc⟩ := accepted_near (Dsw := Dsw) hd hav hr
    ⟨e, Or.inl rfl, by linarith⟩
  have hi : ∀ i : SquareIndex {e.1, e.tip} ρ kf, (i.2.1 : ℕ) ≤ kf := fun i => by
    have := i.2.1.2; omega
  have hh := fun i : SquareIndex {e.1, e.tip} ρ kf => hF i.2.2.val i.2.1 (hi i) _
    (hw i.1 i.2.2.val i.2.1 (hi i)).1
  let i₀ : SquareIndex {e.1, e.tip} ρ kf := (high, ⟨t, by omega⟩, ⟨y, mem_nbhd.mpr
    ⟨e.1, by simp, hy.trans hρ⟩⟩)
  have : Nonempty (SquareIndex {e.1, e.tip} ρ kf) := ⟨i₀⟩
  refine mass_mixture_ge (i := i₀) (fun i => (hh i).1.1.1)
    (fun i => (hh i).1.1.2.2.2.2.2.1.2.1) hm.le (squareIndex_card e ρ kf) ?_
  exact (hh i₀).2 r q' hacc.2.1 ((hw high y t ht).2.1 r.1 q' hacc)

/-- Equal weights and natural rules give equal selectors on matches. P2:L1769. -/
theorem squareSelector_matches {R R' : ℕ} [NeZero R] [NeZero R'] {d : Tests}
    {U : Config (Site R R) 3 → ℝ} {U' : Config (Site R' R') 3 → ℝ} {Cw dstar : ℝ} {a₂ : ℝ}
    {cut : PassProfile 1 2} {Bw : ℕ → ℝ} {kf D₁ Dsw : ℕ} {same : Bool}
    {w : Bool → Site R R → ℕ → Config (Site R R ⊕ Site R R) 3 → ℝ}
    {w' : Bool → Site R' R' → ℕ → Config (Site R' R' ⊕ Site R' R') 3 → ℝ}
    (hw : ReplacementWeights d U Cw dstar Bw kf D₁ Dsw w)
    (hw' : ReplacementWeights d U' Cw dstar Bw kf D₁ Dsw w')
    (hww : ReplacementWeightsAgree kf D₁ same w w')
    {F : Site R R → ℕ → (Config (Site R R ⊕ Site R R) 3 → ℝ) →
      MoveRule (Site R R) Empty (Site R R) id noObs 3}
    {F' : Site R' R' → ℕ → (Config (Site R' R' ⊕ Site R' R') 3 → ℝ) →
      MoveRule (Site R' R') Empty (Site R' R') id noObs 3}
    (hF : ∀ (A : Finset (Site R R)) (A' : Finset (Site R' R')) (S : ℕ) (m : Match A A' S)
      (P : RulePatchMap id noObs id noObs m), 2 * D₁ ≤ S → ∀ y : neighbourhood A S,
      y.val ∈ neighbourhood A (S - 2 * D₁) → ∀ r, r ≤ kf → ∀ w w',
      SquareWeight w y.val r D₁ Bw → SquareWeight w' (m.equiv y).val r D₁ Bw →
      (∀ z z', (∀ x : neighbourhood A S, z (.inl x.val) = z' (.inl (m.equiv x).val) ∧
        z (.inr x.val) = z' (.inr (m.equiv x).val)) → w z = w' z') →
      P.rulesAgree (F y.val r w) (F' (m.equiv y).val r w') false)
    {ρ ρ₂ D : ℕ} (hρ₂ : ρ + 2 * D₁ ≤ ρ₂) (hD : ρ₂ ≤ D) :
    EndpointMatches (terminalPassData d a₂ cut : PassData (Site R R) Empty (Site R R) (Bond R)
        3).stencil
      (terminalPassData d a₂ cut : PassData (Site R' R') Empty (Site R' R') (Bond R') 3).stencil
      D false same (squareSelector F w ρ ρ₂ kf) (squareSelector F' w' ρ ρ₂ kf) := by
  intro e e' S hS _ m hm P _
  have h1 : ρ ≤ S := by omega
  have h2 : ρ₂ ≤ S := by omega
  refine rulesAgree_mixture P (nbhd_mono h2) (nbhd_mono h2) (fun x => match_nbhd_iff m h2 x)
    ((Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr (matchSites m h1))) ?_
  rintro ⟨high, r, y, hy⟩
  have hr : (r : ℕ) ≤ kf := by have := r.2; omega
  have hyS : y ∈ neighbourhood ({e.1, e.tip} : Finset (Site R R)) S := nbhd_mono h1 hy
  have hy2 : y ∈ neighbourhood ({e.1, e.tip} : Finset (Site R R)) (S - 2 * D₁) :=
    nbhd_mono (by omega) hy
  exact hF _ _ S m P (by omega) ⟨y, hyS⟩ hy2 r hr _ _ (hw high y r hr).1
    (hw' high _ r hr).1 (hww _ _ S m hm (by omega) high r hr ⟨y, hyS⟩ hy2)

theorem squareSelector_symmetric {R : ℕ} [NeZero R] {d : Tests}
    {U : Config (Site R R) 3 → ℝ} {Cw dstar : ℝ} {a₂ : ℝ}
    {cut : PassProfile 1 2} {Bw : ℕ → ℝ} {kf D₁ Dsw : ℕ}
    {w : Bool → Site R R → ℕ → Config (Site R R ⊕ Site R R) 3 → ℝ}
    (hw : ReplacementWeights d U Cw dstar Bw kf D₁ Dsw w)
    (hsym : ∀ σ : Site R R ≃ Site R R, TorusSymmetry σ → ∀ high y r, r ≤ kf → ∀ z,
      w high (σ y) r (z ∘ Sum.map σ.symm σ.symm) = w high y r z)
    {F : Site R R → ℕ → (Config (Site R R ⊕ Site R R) 3 → ℝ) →
      MoveRule (Site R R) Empty (Site R R) id noObs 3}
    (hF : ∀ σ : Site R R ≃ Site R R, TorusSymmetry σ →
      ∀ (y : Site R R) (r : ℕ), r ≤ kf → ∀ w w',
        SquareWeight w y r D₁ Bw → SquareWeight w' (σ y) r D₁ Bw →
        (∀ z, w' (z ∘ Sum.map σ.symm σ.symm) = w z) →
        RuleCarried σ σ (Equiv.refl Empty) false (F y r w) (F (σ y) r w')) {ρ ρ₂ : ℕ} :
    EndpointSymmetric (terminalPassData d a₂ cut : PassData (Site R R) Empty (Site R R)
      (Bond R) 3).stencil false (squareSelector F w ρ ρ₂ kf) := by
  intro σ hσ e e' hpatch _
  have hA : ({e'.1, e'.tip} : Finset (Site R R)) = ({e.1, e.tip} : Finset _).map σ.toEmbedding :=
    hpatch
  let π₀ : neighbourhood ({e.1, e.tip} : Finset (Site R R)) ρ ≃
      neighbourhood ({e'.1, e'.tip} : Finset (Site R R)) ρ :=
    σ.subtypeEquiv fun x => by rw [hA]; exact (symmetry_nbhd hσ).symm
  exact ruleCarried_mixture (by rw [hA]; exact symmetry_nbhd_map hσ _ _)
    ((Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr π₀)) fun i => by
      have hr : (i.2.1 : ℕ) ≤ kf := by have := i.2.1.2; omega
      exact hF σ hσ i.2.2.val i.2.1 hr _ _ (hw i.1 _ _ hr).1 (hw i.1 _ _ hr).1
        (hsym σ hσ i.1 i.2.2.val i.2.1 hr)

theorem moving_overlap {R : ℕ} [NeZero R] {s : Bond R → Finset (Site R R)} {k : ℕ}
    (h : ∀ e, s e ⊆ ball e.1 k) (x : Site R R) :
    (Finset.univ.filter fun e => x ∈ s e).card ≤ 2 * (4 * k + 1) ^ 2 := by
  have hsub : (Finset.univ.filter fun e => x ∈ s e) ⊆ (ball x (2 * k)) ×ˢ (Finset.univ : Finset
      (Fin 2)) := by
    intro e he
    have h1 := siteDist_of_mem_ball (h e (Finset.mem_filter.mp he).2)
    rw [dist_comm] at h1
    exact Finset.mem_product.mpr ⟨mem_ball_of_siteDist h1, Finset.mem_univ _⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ = (ball x (2 * k)).card * 2 := by simp
    _ ≤ _ := by
      have := ends_ball_card_le x (2 * k)
      rw [show 2 * (2 * k) = 4 * k by ring] at this
      omega

/-- The selectors of the last stage at n=3 from the availability, the smoothed tests and the
Haar constructor. -/
theorem terminalReplacementSelectors_of_pieces (havail : CompactReplacementAvailability.Stmt)
    (hweights : CompactReplacementWeights.Stmt) (hsquare : CompactSquareReplacement.Stmt) :
    CompactTerminalReplacementSelectors.Stmt := by
  obtain ⟨Cw, hCw, hsum, havail⟩ := havail
  intro cstar Cstar csp hcs hCs hsp
  obtain ⟨ε, hε, havail⟩ := havail cstar Cstar csp hcs hCs hsp
  refine ⟨ε, hε, ?_⟩
  intro C c agr hC hc hagr π cut a₂ ha₂
  obtain ⟨τ₀, ht, ht1, havail⟩ := havail C c agr hC hc hagr π
  refine ⟨1, τ₀, one_pos, le_rfl, ht, ht1, ?_⟩
  intro ζ τ a1 a2 a3 a4
  obtain ⟨T₀, hT, havail⟩ := havail ζ τ a1 a2 a3 a4
  obtain ⟨T₁, hT₁, hsmall⟩ := small_T (τ := τ / 32) (K := 1) (by positivity) one_pos
  refine ⟨min T₀ T₁, lt_min hT hT₁, ?_⟩
  intro T a5 a6
  obtain ⟨ω₀, hw₀, hw1, havail⟩ := havail T a5 (a6.trans (min_le_left _ _))
  refine ⟨ω₀, hw₀, hw1, ?_⟩
  intro ω a7 a8 A₀ D₀ hA
  obtain ⟨δ₀, hδ, havail⟩ := havail ω a7 a8 A₀ D₀ hA
  refine ⟨min δ₀ 1, lt_min hδ one_pos, ?_⟩
  intro d hd e1 e2 e3 e4 e5 e6 s₀ hs₀
  obtain ⟨kf, Rmin, dstar, hkf, hds, havail⟩ :=
    havail d hd e1 e2 e3 e4 e5 (e6.trans (min_le_left _ _)) s₀ hs₀
  subst e2 e3 e4 e5
  have hδ0 : 0 < d.δ := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hTτ : (8 * d.T) ^ (1 / p) < d.τ / 32 := by
    simpa using hsmall d.T a5 (a6.trans (min_le_right _ _))
  refine ⟨d.δ ^ 20 / 4, kf, by positivity, ?_⟩
  intro Dsw
  obtain ⟨Bw, D₁, hkD, hweights⟩ := hweights C c agr hC hc hagr d hd hTτ
    (e6.trans (min_le_right _ _)) Cw dstar hCw hds
    (fun R _ hR x => hsum R hR d.rate a7 (a8.trans_lt hw1) x) s₀ kf Dsw
  obtain ⟨B₁, m, hB₁, hm, F, hF1, hF2, hF3⟩ := hsquare Bw kf D₁ hkD
  set ρ := 4 * kf + Dsw + 2 with hρ
  set ρ₂ := ρ + 2 * D₁ + 2 * kf + 4 * (d.rcut + 1) with hρ₂
  set k := ρ + 1 + 2 * kf with hk
  set side := (2000 : ℝ) * (d.δ ^ (-5/4 : ℝ) + s₀ + 1) with hside
  set D := ρ₂ + 1 + Rmin + ⌈side⌉₊ with hD
  set B := B₁ + (2 * (4 * k + 1) ^ 2 : ℕ) with hB
  have hBB : B₁ ≤ B := le_add_of_nonneg_right (Nat.cast_nonneg _)
  refine ⟨B, m / (2 * ((kf + 1) * (2 * (2 * ρ + 1) ^ 2)) : ℕ), 1, k, D, hB₁.trans hBB,
    by positivity, le_rfl, by omega, by omega, ?_⟩
  intro b hb R' _ hR' U' K' hU' hK' hQ' hM' hS'
  -- availability on one torus
  have hav : ∀ (R : ℕ) [NeZero R], 100 * (D + 1) ≤ R →
      ∀ (U : Config (Site R R) 3 → ℝ) (K Kbar : Matrix (Site R R) (Site R R) ℝ),
      IsRegularEnergy d.τ C c U → IsScalarHessian U K → IsQuadratic cstar Cstar csp K →
      IsQuadratic cstar Cstar csp Kbar → SparseDefect ε csp K Kbar →
      (∀ v x y, Kbar (x + v) (y + v) = Kbar x y) → IncrementMatch true d.τ C agr s₀ U U →
      LocalAvailability d U Cw dstar kf := by
    intro R _ hR U K Kbar b1 b2 b3 b4 b5 b6 b7 q hq x high hx
    have hR3 : side ≤ R := by
      have h1 : (⌈side⌉₊ : ℝ) ≤ R := by exact_mod_cast (by omega : ⌈side⌉₊ ≤ R)
      exact (Nat.le_ceil side).trans h1
    obtain ⟨y, r, q', h1, h2, h3, h4, h5, h6, h7⟩ := havail R (by omega) (by omega) hR3 U K Kbar
      b1 b2 b3 b4 b5 b6 b7 q hq x high hx
    have hpow : ∀ (v : Config (Site R R) 3) (P : Finset (Site R R)),
        (∑ e : Bond R, if e.1 ∈ P ∨ e.tip ∈ P then chord v e ^ p else 0) =
          replacementPower v P := by
      intro v P
      unfold replacementPower touchingBonds
      rw [Finset.sum_filter]
    refine ⟨y, r, q', h1, h2, h3, h4, h6, ?_⟩
    simp only [hpow] at h7
    cases high with
    | true =>
      simp only [ite_true] at h7
      exact Or.inl h7.1
    | false =>
      simp only [Bool.false_eq_true, ite_false] at h7
      refine h7.1.imp id fun h => ⟨rfl, ?_⟩
      exact h.imp_left fun h e he => h e (by simpa [touchingBonds] using he)
  have hzero : SparseDefect ε csp K' K' := by
    intro x l _ _
    simp only [sub_self, abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, ciSup_const, Finset.sum_const_zero]
    positivity
  have hτ : 0 < d.τ := a3
  have hav' := hav R' hR' U' K' K' hU' hK' hQ' hQ' hzero
    (reference_translation le_rfl hτ hU' hK' hS') hM'
  -- all selector clauses on one torus
  have hall : ∀ (R : ℕ) [NeZero R], 100 * (D + 1) ≤ R → ∀ U : Config (Site R R) 3 → ℝ,
      LocalAvailability d U Cw dstar kf → ∀ w, ReplacementWeights d U Cw dstar Bw kf D₁ Dsw w →
      TerminalSelectors d U cut a₂ b B (d.δ ^ 20 / 4) 0
        (m / (2 * ((kf + 1) * (2 * (2 * ρ + 1) ^ 2)) : ℕ)) k kf D Dsw false
        (squareSelector (F R) w ρ ρ₂ kf) := by
    intro R _ hR U hav w hw
    have hF := hF1 R (by omega)
    have hg := squareSelector_good (cut := cut) (a₂ := a₂) hd hw hB₁ hBB hb
      (fun y r hr w hw => (hF y r hr w hw).1) (ρ := ρ) (ρ₂ := ρ₂) (k := k) (D := D)
      (by omega) le_rfl le_rfl (by omega)
    refine ⟨fun j => (hg j).1, fun j => ⟨(hg j).2.1, (hg j).2.2.1, by simp, (hg j).2.2.2.1,
      by simpa using (hg j).2.2.2.2, fun r hr he => ?_⟩, fun x => ?_⟩
    · exact squareSelector_mass hd hav hw hm hF (by omega) j hr he
    · have h1 := moving_overlap (fun e => (hg e).1.2.2.2.2.2.2.2.2.1) x
      have h2 : ((2 * (4 * k + 1) ^ 2 : ℕ) : ℝ) ≤ B := le_add_of_nonneg_left (by linarith)
      exact (Nat.cast_le.mpr h1).trans h2
  obtain ⟨w', hw', hww', hsym, hweights⟩ := hweights R' (by omega) U' hU' hM' hS'
  refine ⟨squareSelector (F R') w' ρ ρ₂ kf, hall R' hR' U' hav' w' hw',
    squareSelector_matches hw' hw' hww' (hF2 R' R' (by omega) (by omega)) (by omega) (by omega),
    squareSelector_symmetric hw' hsym (hF3 R' (by omega)), ?_⟩
  intro R _ hR hRR U K Kbar hU hK hQ hQb hsp' htr hM hMM
  obtain ⟨w, hw, hww, hwc⟩ := hweights R (by omega) hRR U hU hM hMM
  exact ⟨squareSelector (F R) w ρ ρ₂ kf,
    hall R hR U (hav R hR U K Kbar hU hK hQ hQb hsp' htr hM) w hw,
    squareSelector_matches hw hw hww (hF2 R R (by omega) (by omega)) (by omega) (by omega),
    squareSelector_matches hw hw' hwc (hF2 R R' (by omega) (by omega)) (by omega) (by omega)⟩

end
end SigmaModel
