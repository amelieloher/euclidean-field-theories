module

public import SigmaModel.Defs.Hist.Match
public import SigmaModel.Defs.Compact.Grid
import SigmaModel.Proofs.Hist.WideIncrement.Proof
import SigmaModel.Proofs.Hist.RetainedMatch.Main
import SigmaModel.Proofs.Hist.MatchedAgreement.Transport

/-!
# The mixed increment of the history sum on one grid, for CalSamplingIncrements

P2:L4606, "the same lemma applies with margin": l.hist.local/increments (P2:L2148–2154) for two
copies of one marked system, matched by the identity. The matched rules, the matched energy and
the retained correspondence are those of the identity.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist

namespace SigmaModel.CalSamplingIncrements

private def idMatch {R : ℕ} [NeZero R] (A : Finset (Site R R)) (l : ℕ) :
    Compact.Match A A l where
  equiv := Equiv.refl _
  changed _ := Iff.rfl
  adjacency _ _ := Iff.rfl
  sign _ := 1
  shift _ := 0
  sign_ok _ := Or.inl rfl
  sameGrid := true
  same_side _ := rfl
  cross h := by cases h
  coordinate _ _ := by simp
  margin _ _ _ h := by simp at h
  target_margin _ _ _ _ h := by simp at h

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  (d : StepData X Y (Site R R) J n) {A : Finset (Site R R)} {l : ℕ}

private def idPatch : RulePatchMap d.block d.obsBlock d.block d.obsBlock (idMatch A l) where
  fine := Equiv.refl _
  observation := Equiv.refl _
  fine_block _ := rfl
  obs_block _ := rfl

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J] in
private theorem idPatch_agree {r r' : State X Y n} :
    (idPatch d (A := A) (l := l)).agree r r' ↔ d.Agree (Compact.neighbourhood A l) r r' := by
  constructor
  · intro ⟨hf, ho⟩ z hz
    cases z with
    | inl x => exact hf ⟨x, hz⟩
    | inr y => exact ho ⟨y, hz⟩
  · intro h
    exact ⟨fun x => h (Sum.inl x.val) x.property, fun y => h (Sum.inr y.val) y.property⟩

private def idRules {C c₀ cPath : ℝ} {P : ℕ} (hp : RuleProperties d C P c₀ cPath)
    (hpaths : d.hasPaths = true → ∀ j, (d.rules j).PathMaps C) :
    MatchedRules d d (idPatch d (A := A) (l := l)) := by
  have hsub : Compact.neighbourhood A (l / 2) ⊆ Compact.neighbourhood A l :=
    Compact.nbhd_mono (Nat.div_le_self _ _)
  have hcut (z : X ⊕ Y) : patchCutoffs d d (idPatch d (A := A) (l := l)) z z := by
    intro h
    have hs := h.elim id id
    exact ⟨hs, hs, fun _ => Iff.rfl, fun r r' ha =>
      hp.cutoffLocal z r r' (fun w hw => (idPatch_agree d).mp ha w (hs hw))⟩
  refine ⟨Equiv.refl _, ?_, fun x => hcut (Sum.inl x.val), fun y => hcut (Sum.inr y.val)⟩
  intro j
  have hj := j.property.trans hsub
  refine ⟨hj, hj, fun _ => Iff.rfl, fun _ => Iff.rfl, Homeomorph.refl _, ?_, fun _ => rfl, ?_⟩
  · exact MeasurePreserving.id _
  intro r r' ha
  have hf {y} (hy : y ∈ Compact.neighbourhood A l) (x : X) (hx : d.block x = y) :
      r.1 x = r'.1 x := ha.1 ⟨x, hx ▸ hy⟩
  have ho {y} (hy : y ∈ Compact.neighbourhood A l) (x : Y) (hx : d.obsBlock x = y) :
      r.2 x = r'.2 x := ha.2 ⟨x, hx ▸ hy⟩
  have hloc := (hp.locality j.val).2.2.2 r r'
    (fun x hx => hf (hj hx) x rfl) (fun x hx => ho (hj hx) x rfl)
  have hmap (f : State X Y n → State X Y n) (hb : Blockwise d.block d.obsBlock f) :
      (idPatch d (A := A) (l := l)).agree (f r) (f r') :=
    ⟨fun x => (hb _ r r' (hf x.property) (ho x.property)).1 _ rfl,
     fun y => (hb _ r r' (hf y.property) (ho y.property)).2 _ rfl⟩
  refine ⟨hloc.1, fun u => ⟨hloc.2.1 u, hmap _ (hp.blockMap j.val u).1,
    hmap _ (hp.blockMap j.val u).2, ?_⟩⟩
  intro he t ht ht'
  obtain ⟨f, g, hfg, hb, -⟩ := (hpaths he j.val).2.1 u t ht ht'
  change (idPatch d (A := A) (l := l)).agree
    ((d.rules j.val).path u t r) ((d.rules j.val).path u t r')
  rw [(hfg r).1, (hfg r').1]
  exact hmap _ hb

omit [Fintype J] [LinearOrder J] in
private theorem idEnergy {C α : ℝ} {P sStar : ℕ} (hi : Incoming d C P α sStar) :
    MatchedEnergy d d (idPatch d (A := A) (l := l)) C P α sStar := by
  intro B B' s hs hB hB' he
  have hb : B ⊆ Compact.neighbourhood A l :=
    (HistoryMatchedAgreement.subset_neighbourhood B s).trans hB
  have hb' : B' ⊆ Compact.neighbourhood A l :=
    (HistoryMatchedAgreement.subset_neighbourhood B' s).trans hB'
  have hEq : B = B' := Finset.Subset.antisymm
    (fun x hx => (he ⟨x, hb hx⟩).mp hx) (fun x hx => (he ⟨x, hb' hx⟩).mpr hx)
  subst B'
  intro r₀ hr₀ r₁ hr₁ r₀' hr₀' r₁' hr₁' h h' h₀ h₁
  exact hi.increment B s hs r₀ hr₀ r₁ hr₁ r₀' hr₀' r₁' hr₁' h h'
    (fun z hz => (idPatch_agree d).mp h₀ z (hB hz))
    (fun z hz => (idPatch_agree d).mp h₁ z (hB hz))

/-- The mixed increment of the logarithm of the history sum of one stage, without exclusions:
a change on `B`, in two states which agree within distance `l` of `B`. P2:L2148–2154, L4606. -/
theorem history_mixed {n P sStar : ℕ} (hn : 3 ≤ n) {α C c₀ cPath : ℝ}
    (hα : 0 < α) (hC : 1 ≤ C) (h₀ : 0 < c₀) (hp : 0 < cPath) :
    ∃ K v b₀ : ℝ, 0 < K ∧ 0 < v ∧ 1 ≤ b₀ ∧
    ∀ (R : ℕ) (_ : 3 ≤ R) [NeZero R]
      (X Y J : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      [Fintype J] [LinearOrder J] (d : StepData X Y (Site R R) J n),
      b₀ ≤ d.b → RuleProperties d C P c₀ cPath → RuleSmooth d C P →
      Incoming d C P α sStar →
      (d.hasPaths = true → ∀ j, (d.rules j).PathMaps C) →
      ∀ (B : Finset (Site R R)) (l : ℕ), B.Nonempty →
      ∀ r₀ ∈ d.chart, ∀ r₁ ∈ d.chart, ∀ r₀' ∈ d.chart, ∀ r₁' ∈ d.chart,
      d.Agree (Finset.univ \ B) r₀ r₁ → d.Agree (Finset.univ \ B) r₀' r₁' →
      d.Agree (Compact.neighbourhood B l) r₀ r₀' →
      d.Agree (Compact.neighbourhood B l) r₁ r₁' →
      |(Real.log (d.Z ∅ r₁) - Real.log (d.Z ∅ r₀)) -
        (Real.log (d.Z ∅ r₁') - Real.log (d.Z ∅ r₀'))| ≤
        K * B.card * Real.exp (-v * l) := by
  obtain ⟨_, _, ret⟩ := HistoryRetainedMatch.proof α hα
  obtain ⟨J₀, Q₀, bR, _, _, hret⟩ := ret n hn C P c₀ cPath sStar hC h₀ hp
  obtain ⟨v, hv, wide⟩ := HistoryWideIncrement.proof α hα
  obtain ⟨K, c, Q, bW, hKJ, hQQ, hK, hc, hbW, hwide⟩ :=
    wide n hn C P c₀ cPath sStar hC h₀ hp J₀ Q₀
  refine ⟨K, v, max bR bW, hK, hv, hbW.trans (le_max_right _ _), ?_⟩
  intro R hR _ X Y J _ _ _ _ _ _ d hb hprop hsm hi hpaths B l hB r₀ hr₀ r₁ hr₁
    r₀' hr₀' r₁' hr₁' hoff hoff' ha₀ ha₁
  let m := idMatch B l
  let p : RulePatchMap d.block d.obsBlock d.block d.obsBlock m := idPatch d
  have hbR : bR ≤ d.b := (le_max_left _ _).trans hb
  have hbW' : bW ≤ d.b := (le_max_right _ _).trans hb
  have h := hwide R hR X Y J d hbW' hprop hsm hi R hR X Y J d rfl hprop hsm hi
    B B l hB m (fun _ => rfl) p (idEnergy d hi) ∅ ∅ MeasurableSet.empty
    MeasurableSet.empty ?_ r₀ hr₀ r₁ hr₁ r₀' hr₀' r₁' hr₁' hoff hoff'
    ((idPatch_agree d).mpr ha₀) ((idPatch_agree d).mpr ha₁)
  · refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
    have hcb : 0 ≤ c * d.b := mul_nonneg hc.le (zero_le_one.trans (hbW.trans hbW'))
    linarith
  · intro hl
    have hlog : 1 ≤ 1 + Real.log d.b :=
      le_add_of_nonneg_right (Real.log_nonneg (hbW.trans hbW'))
    have hgrowth : logarithmic J₀ Q₀ d.b ≤ logarithmic K Q d.b :=
      mul_le_mul hKJ (pow_le_pow_right₀ hlog hQQ) (by positivity) hK.le
    have hmargin : sStar + logarithmic J₀ Q₀ d.b ≤ l :=
      (add_le_add_right hgrowth _).trans hl
    obtain ⟨e⟩ := hret R hR X Y J d hbR hprop hsm hi R hR X Y J d rfl hprop hsm hi
      B B l hB m p hmargin ⟨idRules d hprop hpaths⟩ _ _ (fun _ h => h) (fun _ h => h)
      (fun _ => Iff.rfl)
    exact ⟨e, fun _ => Iff.rfl⟩

end SigmaModel.CalSamplingIncrements
