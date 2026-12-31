module

public import SigmaModel.Statements.Moves.ReplacementAvailability
public import SigmaModel.Statements.Replace.Assembly
public import SigmaModel.Statements.Ends.Assembly
public import SigmaModel.Statements.Ends.PowerAssembly
public import SigmaModel.Proofs.Compact.PassExtension.Geometry

/-!
# u.cpt.mass-fill, u.cpt.ordinary-replace (P2:L1651–1684)
The two moves of Ends give the availability of a replacement.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact SigmaModel.Replace

namespace SigmaModel

noncomputable section

theorem siteDist_le_of_ball {R : ℕ} [NeZero R] {x y : Site R R} {r : ℕ} (h : y ∈ ball x r) :
    siteDist x y ≤ 2 * r := by
  rw [CompactPass.mem_ball_iff] at h
  unfold siteMaxDist at h
  unfold siteDist
  have := max_le_iff.mp h
  omega

theorem siteDist_tip {R : ℕ} [NeZero R] (e : Bond R) :
    siteDist e.1 e.tip ≤ 1 ∧ siteDist e.tip e.1 ≤ 1 := by
  have h1 : ((1 : ZMod R)).valMinAbs.natAbs ≤ 1 := by
    have := ZMod.natAbs_min_of_le_div_two R (1 : ZMod R).valMinAbs 1 (by simp)
      (ZMod.natAbs_valMinAbs_le _)
    simpa using this
  have h2 : ((-1 : ZMod R)).valMinAbs.natAbs ≤ 1 := by rwa [ZMod.natAbs_valMinAbs_neg]
  obtain ⟨x, i⟩ := e
  fin_cases i <;> constructor <;> simp [Bond.tip, step, siteDist] <;> assumption

theorem touching_dist {R : ℕ} [NeZero R] {y : Site R R} {r : ℕ} {e : Bond R}
    (he : e ∈ touchingBonds (ball y r)) :
    siteDist y e.1 ≤ 2 * r + 1 ∧ siteDist y e.tip ≤ 2 * r + 1 := by
  have he' : e.1 ∈ ball y r ∨ e.tip ∈ ball y r := by simpa [touchingBonds] using he
  have ht := siteDist_tip e
  rcases he' with h | h
  · have h1 := siteDist_le_of_ball h
    have := Bg.PathGeometry.dist_triangle y e.1 e.tip
    omega
  · have h1 := siteDist_le_of_ball h
    have := Bg.PathGeometry.dist_triangle y e.tip e.1
    omega

/-- P2:L1651–1684 from the filling, the ordinary move, the replacement lemma and the sum of
the weights. -/
theorem compactReplacementAvailabilityAssembly
    (hfill : CompactReplaceFill.Stmt) (hspread : CompactReplacementSpread.Stmt)
    (hsite : CompactReplaceSingleSite.Stmt) (hannular : CompactReplacementAnnular.Stmt)
    (hupper : CompactReplacementUpper.Stmt)
    (hmass : CompactMassFill.Stmt) (hordinary : CompactOrdinaryReplace.Stmt)
    (hweight : CompactBondWeightSum.Stmt) (hpaths : Bg.TorusPaths.Stmt) :
    CompactReplacementAvailability.Stmt := by
  obtain ⟨M, hM, hfill, hrepl⟩ :=
    compactReplacementWithFill hfill hspread hsite hannular hupper
  have hchoices := compactReplacementChoicesAssembly hmass hordinary
  obtain ⟨Cw, hCw, hweight⟩ := hweight
  have hpower := compactReplacementPowerTestsAssembly hpaths
  refine ⟨Cw, hCw, hweight, ?_⟩
  intro cstar Cstar csp h1 h2 h3
  obtain ⟨ε, hε, h⟩ := hchoices M hM hfill hrepl cstar Cstar csp h1 h2 h3
  refine ⟨ε, hε, ?_⟩
  intro C c agr h4 h5 h6 π
  obtain ⟨Ms, hMs, h⟩ := h π Cw hCw
  obtain ⟨τ₀, ht, ht1, h⟩ := h C c agr h4 h5 h6
  refine ⟨τ₀, ht, ht1, ?_⟩
  intro ζ τ a1 a2 a3 a4
  obtain ⟨T₀, hT, hT1, h⟩ := h ζ τ a1 a2 a3 a4
  refine ⟨T₀, hT, ?_⟩
  intro T a5 a6
  obtain ⟨ω₀, hw, hw1, h⟩ := h T a5 a6
  refine ⟨ω₀, hw, by linarith, ?_⟩
  intro ω a7 a8 A₀ D₀ hA
  obtain ⟨δ₀, hδ, _, h⟩ := h ω a7 a8 A₀ hA D₀
  refine ⟨δ₀, hδ, ?_⟩
  intro d hd e1 e2 e3 e4 e5 e6 s₀ hs₀
  obtain ⟨k, hk, hfin⟩ := h d hd e1 e2 e3 e4 e5 e6
  subst e3 e4 e5
  set l := ⌊1 / d.rate⌋₊ with hl
  have hω2 : d.rate < 1/2 := a8.trans_lt hw1
  have hl2 : 2 ≤ l := by
    apply Nat.le_floor
    rw [le_div_iff₀ a7]
    norm_num
    linarith
  have hlω : d.rate * l ≤ 1 := by
    have := Nat.floor_le (show 0 ≤ 1 / d.rate by positivity)
    calc d.rate * l ≤ d.rate * (1 / d.rate) := mul_le_mul_of_nonneg_left this a7.le
      _ = 1 := by field_simp
  have hdstar : 0 < Real.exp (-6) * Ms * (l : ℝ) ^ (2-p) / 4 := by
    have : (0:ℝ) < l := by exact_mod_cast (by omega : 0 < l)
    positivity
  refine ⟨k, 3, Real.exp (-6) * Ms * (l : ℝ) ^ (2-p) / 4, hk, hdstar, ?_⟩
  intro R _ hR hkR hside U K Kbar b1 b2 b3 b4 b5 b6 b7 q hq x high hx
  have hch := hfin s₀ R hs₀ hside hkR U K Kbar b1 b2 b7 b3 b4 b5 b6 q hq
  have hsum : ∀ x : Site R R,
      (∑ e : Bond R, Real.exp (-d.rate * bondDistance x e)) ≤ Cw * d.rate⁻¹ ^ 2 :=
    hweight R hR d.rate a7 (by linarith)
  have hτ : 0 < d.τ := a3
  -- every chord of a running field is below τ/16
  have hsmall : ∀ e, chord q e ≤ d.τ / 16 := by
    intro e
    have hp0 : (0:ℝ) < p := by norm_num [p]
    have hdist : bondDistance e.1 e = 0 := by simp [bondDistance, siteDist]
    have h1 : chord q e ^ p ≤ weightedEnergy d.rate q e.1 := by
      unfold weightedEnergy
      have h := Finset.single_le_sum
        (f := fun f : Bond R => Real.exp (-d.rate * bondDistance e.1 f) * chord q f ^ p)
        (fun f _ => mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))
        (Finset.mem_univ e)
      simpa [hdist] using h
    have h2 : weightedEnergy d.rate q e.1 ≤ Ecut d.rate q :=
      le_ciSup (Finite.bddAbove_range _) e.1
    have h3 : chord q e ≤ (8 * T₀) ^ (1/p) := by
      calc chord q e = (chord q e ^ p) ^ (1/p) := by
            rw [one_div]
            exact (Real.rpow_rpow_inv (show 0 ≤ chord q e from norm_nonneg _) hp0.ne').symm
        _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _)
            (h1.trans (h2.trans (by linarith))) (by positivity)
    have h4 : 0 ≤ (8 * T₀) ^ (1/p) := Real.rpow_nonneg (by linarith) _
    nlinarith
  have hall : ∀ {y : Site R R} {r : ℕ} {q'}, ReplacementCandidate d U y r q q' →
      ∀ e, chord q' e ≤ d.τ / 16 := by
    intro y r q' hc e
    by_cases he : e ∈ touchingBonds (ball y r)
    · exact (hc.2.1 e he).2
    · have : e.1 ∉ ball y r ∧ e.tip ∉ ball y r := by simpa [touchingBonds] using he
      have h' : chord q' e = chord q e := by
        simp only [chord, hc.1 _ this.1, hc.1 _ this.2]
      exact h' ▸ hsmall e
  -- the filling test gives the decrease with the weights of the centre
  have hbal : ∀ {y : Site R R} {r : ℕ} {q'}, ReplacementCandidate d U y r q q' → r < 3 * l →
      replacementBalance q q' (ball y r) ≤ -2 * (Real.exp (-6) * Ms * (l : ℝ) ^ (2-p) / 4) →
      ∀ x', Real.exp (d.rate * siteDist x' y) *
        (weightedEnergy d.rate q' x' - weightedEnergy d.rate q x') ≤
          -(Real.exp (-6) * Ms * (l : ℝ) ^ (2-p) / 4) := by
    intro y r q' hc hr hb x'
    have h1 := (hpower R hR d hd Cw hCw hsum q q' (ball y r) hc.1).2 y (6 * l) (by
        push_cast; linarith) (fun e he => by
        have := touching_dist he
        omega) x'
    linarith
  have hpow : ∀ (v : Config (Site R R) 3) (P : Finset (Site R R)),
      (∑ e : Bond R, if e.1 ∈ P ∨ e.tip ∈ P then chord v e ^ p else 0) = replacementPower v P := by
    intro v P
    unfold replacementPower touchingBonds
    rw [Finset.sum_filter]
  have hord : ∀ {q' : Config (Site R R) 3} {P : Finset (Site R R)},
      OrdinaryReplacementTest d Cw (d.T / 8) q q' P →
      (∀ e : Bond R, e.1 ∈ P ∨ e.tip ∈ P → Cw * d.rate⁻¹ ^ 2 * chord q' e ^ p ≤ d.T / 8) ∨
        localPowerVariation q q' P ≤ d.T / 8 := by
    intro q' P h
    exact h.imp_left fun h e he => h e (by simpa [touchingBonds] using he)
  have hold : ∀ {y : Site R R} {r : ℕ} {q'}, ReplacementCandidate d U y r q q' →
      ∀ e : Bond R, e.1 ∈ ball y r ∨ e.tip ∈ ball y r → chord q e ≤ d.τ / 16 :=
    fun hc e he => (hc.2.1 e (by simpa [touchingBonds] using he)).1
  cases high with
  | true =>
    obtain ⟨y, hy, r, hr, q', hc, hr', hb⟩ := hch.1 x (by simpa using hx)
    refine ⟨y, r, q', hy, hr, hc.1, hall hc, hold hc, by linarith [hc.2.2], ?_⟩
    simp only [ite_true, hpow]
    exact ⟨⟨hr', hb⟩, hbal hc hr' hb⟩
  | false =>
    obtain ⟨e, he, hδe⟩ : ∃ e : Bond R, (e.1 = x ∨ e.tip = x) ∧ d.δ ≤ chord q e := by
      simpa using hx
    obtain ⟨y, hy, r, hr, q', hc, ht⟩ := hch.2 e x he hδe
    refine ⟨y, r, q', hy, hr, hc.1, hall hc, hold hc, by linarith [hc.2.2], ?_⟩
    simp only [Bool.false_eq_true, ite_false, hpow]
    refine ⟨ht.imp (fun h => ⟨h.1, h.2⟩) hord, ?_⟩
    intro x'
    rcases ht with ⟨hr', hb⟩ | ht
    · have h1 := hbal hc hr' hb x'
      have h2 : 0 < Real.exp (d.rate * siteDist x' y) := Real.exp_pos _
      have h3 : weightedEnergy d.rate q' x' - weightedEnergy d.rate q x' ≤ 0 := by
        by_contra hcon
        push Not at hcon
        have := mul_pos h2 hcon
        linarith
      linarith
    · have := (hpower R hR d hd Cw hCw hsum q q' (ball y r) hc.1).1 (d.T/8) (by linarith) ht x'
      linarith

end
end SigmaModel
