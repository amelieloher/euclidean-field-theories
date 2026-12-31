module

public import SigmaModel.Statements.Tilt.PathParts
public import SigmaModel.Proofs.Tilt.ReplayAssembly.Draws

/-!
# Measurability, one anchor, and the bookkeeping for the assembly of `TiltPathSum`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory SigmaModel.Compact SigmaModel.Stiff SigmaModel.Tilt
open scoped ENNReal

namespace SigmaModel.Tilt.PathSumAsm

noncomputable section

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs}

theorem mem_stepsIn {lo hi : Fin (s.J+1)} {l : Fin s.J} :
    l ∈ stepsIn s lo hi ↔ lo ≤ l.castSucc ∧ l.succ ≤ hi := by
  unfold stepsIn; simp

theorem mem_pathsFrom {lo hi : Fin (s.J+1)} {m : ℕ} {y : s.LevelSite true hi}
    {γ : BlockPath s hs} :
    γ ∈ pathsFrom D lo hi m y ↔ IsPath D lo hi m γ ∧ γ.1 hi = y := by
  unfold pathsFrom; simp

theorem measurable_field (k : Fin (s.J+1)) : Measurable fun ω : DescentSample D => ω.1 k :=
  (measurable_pi_apply (X := FieldPair s) k).comp measurable_fst

theorem measurable_draw (l : Fin s.J) : Measurable fun ω : DescentSample D => ω.2 l :=
  (measurable_pi_apply (X := StepDraw D) l).comp measurable_snd

theorem measurable_chordAt (k : Fin (s.J+1)) (y : s.LevelSite true k) :
    Measurable fun ω : DescentSample D => chordAt ω k y := by
  have h1 : Measurable fun ω : DescentSample D => (ω.1 k).1 y :=
    (measurable_pi_apply y).comp (measurable_fst.comp (measurable_field k))
  have h2 : Measurable fun ω : DescentSample D => (ω.1 k).2 y :=
    (measurable_pi_apply y).comp (measurable_snd.comp (measurable_field k))
  exact h1.edist h2

theorem measurableSet_draw (l : Fin s.J) (A : Finset (s.grid hs true l).TestLabel) :
    MeasurableSet {ω : DescentSample D | letI := (D.steps true l).order
      A ⊆ drawFailures (D.steps true l).data (ω.2 l)} := by
  let := (D.steps true l).order
  let d := (D.steps true l).data
  have h : MeasurableSet {z : d.Word × d.Word | A ⊆ z.1.1.failures ∪ z.2.1.failures} := by
    convert ReplayAsm.measurableSet_failures (X := (s.grid hs true l).X)
      (Y := (s.grid hs true l).Y) (R := (s.grid hs true l).coarse)
      (J := (s.grid hs true l).TestLabel) (d := d) A
  have hp : Measurable fun ω : DescentSample D => ((ω.2 l).1.1.2, (ω.2 l).1.2.2) := by
    have h0 := measurable_draw (D := D) l
    exact (measurable_snd.comp (measurable_fst.comp (measurable_fst.comp h0))).prodMk
      (measurable_snd.comp (measurable_snd.comp (measurable_fst.comp h0)))
  exact hp h

theorem measurable_stepWeight (φ : ℝ → ℝ) (C : ℝ) (P : ℕ) (l : Fin s.J) (γ : BlockPath s hs) :
    Measurable fun ω : DescentSample D => stepWeight φ C P ω l γ := by
  classical
  let := (D.steps true l).order
  unfold stepWeight
  by_cases h : γ.2 l = ∅
  · simp only [h, ite_true]
    refine Measurable.mul_const (Measurable.ennreal_ofReal (Measurable.sqrt ?_)) _
    have hg := measurable_gain (n := s.n) (s.grid hs true l) φ (γ.1 l.succ)
    have h1 : Measurable fun ω : DescentSample D =>
        gain (s.grid hs true l) φ (ω.1 l.castSucc).1 (γ.1 l.succ) :=
      hg.comp (measurable_fst.comp (measurable_field (D := D) l.castSucc))
    have h2 : Measurable fun ω : DescentSample D =>
        gain (s.grid hs true l) φ (ω.1 l.castSucc).2 (γ.1 l.succ) :=
      hg.comp (measurable_snd.comp (measurable_field (D := D) l.castSucc))
    exact h1.mul h2
  · simp only [h, ite_false]
    refine Measurable.ite (measurableSet_draw l (γ.2 l)) ?_ measurable_const
    refine measurable_const.mul ?_
    exact (measurable_pi_apply (γ.2 l)).comp (measurable_snd.comp (measurable_draw (D := D) l))

theorem measurable_term (φ : ℝ → ℝ) (C : ℝ) (P : ℕ) (lo hi : Fin (s.J+1)) (p : ℝ)
    (γ : BlockPath s hs) : Measurable fun ω : DescentSample D =>
      (pathWeight φ C P lo hi ω γ)^p * (chordAt ω lo (γ.1 lo))^p := by
  refine Measurable.mul (Measurable.pow_const ?_ p) ((measurable_chordAt lo _).pow_const p)
  unfold pathWeight
  exact Finset.measurable_prod _ fun l _ => measurable_stepWeight φ C P l γ

theorem measurableSet_largeBad (lo hi : Fin (s.J+1)) (ρ m d₀ j : ℕ)
    (x : s.LevelSite true (Fin.last s.J)) : MeasurableSet (largeBad D lo hi ρ m d₀ j x) := by
  classical
  have : largeBad D lo hi ρ m d₀ j x = ⋃ l : Fin s.J, ⋃ _ : lo ≤ l.castSucc ∧ l.succ ≤ hi,
      ⋃ A : Finset (s.grid hs true l).TestLabel,
        ⋃ _ : (letI := (D.steps true l).order
          let d := (D.steps true l).data
          Hist.connected d.rules A ∧ m < A.card ∧ ∃ lab ∈ A, ∃ y ∈ (d.rules lab).patch,
          ∃ a ∈ offsetBox (pathRadius s.L ρ m d₀ j (s.J - l.succ.val)),
            y = placed s.L (s.J - l.succ.val) x a),
        {ω : DescentSample D | letI := (D.steps true l).order
          A ⊆ drawFailures (D.steps true l).data (ω.2 l)} := by
    ext ω
    simp only [largeBad, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨l, h1, h2, A, h3, h4, h5, h6⟩
      exact ⟨l, ⟨h1, h2⟩, A, ⟨h3, h5, h6⟩, h4⟩
    · rintro ⟨l, ⟨h1, h2⟩, A, ⟨h3, h5, h6⟩, h4⟩
      exact ⟨l, h1, h2, A, h3, h4, h5, h6⟩
  rw [this]
  exact MeasurableSet.iUnion fun l => MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun A =>
    MeasurableSet.iUnion fun _ => measurableSet_draw l A

theorem le_two_mul_rpow {c : ℝ≥0∞} (hc : c ≤ 2) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    c ≤ 2 * c^p := by
  rcases le_total c 1 with h | h
  · calc c = c^(1:ℝ) := (ENNReal.rpow_one c).symm
      _ ≤ c^p := ENNReal.rpow_le_rpow_of_exponent_ge h hp1
      _ ≤ 2*c^p := by rw [two_mul]; exact le_self_add
  · calc c ≤ 2 := hc
      _ = 2*1 := (mul_one _).symm
      _ ≤ 2*c^p := by gcongr; exact ENNReal.one_le_rpow h hp

theorem sphere_edist_le_two {n : ℕ} (a b : Sph n) : edist a b ≤ 2 := by
  rw [edist_dist]
  refine (ENNReal.ofReal_le_ofReal (?_ : dist a b ≤ 2)).trans (by simp)
  change dist (a : Amb n) (b : Amb n) ≤ 2
  refine (dist_le_norm_add_norm _ _).trans ?_
  simp [one_add_one_eq_two]

theorem chordAt_le_two (ω : DescentSample D) (k : Fin (s.J+1)) (y : s.LevelSite true k) :
    chordAt ω k y ≤ 2 := by
  exact sphere_edist_le_two _ _

/-- One anchor, off the event of a large component. -/
theorem anchor_bound (hBox : TiltPathBoxes.Stmt) (hExp : TiltPathExpand.Stmt)
    (hblock : ∀ l, (D.steps true l).data.block = (s.grid hs true l).index)
    (φ : ℝ → ℝ) (C : ℝ) (P : ℕ) {lo hi : Fin (s.J+1)} (hlo : lo ≤ hi) (ρ m : ℕ) {p : ℝ}
    (hp : 0 < p) (hp1 : p ≤ 1)
    (hρ : ∀ l ∈ stepsIn s lo hi,
      letI := (D.steps true l).order
      let d := (D.steps true l).data
      ∀ y, ∀ A ∈ connectedTouching d y, ∀ z ∈ componentChildren d A,
        siteDist ((s.grid hs true l).index z) y ≤ ρ*A.card)
    (A : Finset (Site 0 0)) (hA : ∀ a ∈ A, a ∈ offsetBox (offsetRadius A)) {j : ℕ}
    (hj : j = s.J-hi.val)
    (x : s.LevelSite true (Fin.last s.J)) (Q : Measure (DescentSample D))
    (hQ : ∀ᵐ ω ∂Q, ∀ l ∈ stepsIn s lo hi, Recurrence φ C P ω l) :
    ∫⁻ ω in (largeBad D lo hi ρ m (offsetRadius A) j x)ᶜ,
      ∑ a ∈ A, chordAt ω hi (placed s.L j x a) ∂Q ≤
    ∑ a ∈ A, 2 * ∑ γ ∈ pathsFrom D lo hi m (placed s.L j x a),
      ∫⁻ ω, (pathWeight φ C P lo hi ω γ)^p * (chordAt ω lo (γ.1 lo))^p ∂Q := by
  subst hj
  set B := largeBad D lo hi ρ m (offsetRadius A) (s.J-hi.val) x with hB
  have hBm : MeasurableSet Bᶜ := (measurableSet_largeBad _ _ _ _ _ _ _).compl
  obtain ⟨hcl, -⟩ := hBox s hs D hblock ρ m (offsetRadius A) lo hi hlo hρ x
  have key : ∀ᵐ ω ∂Q.restrict Bᶜ, ∑ a ∈ A, chordAt ω hi (placed s.L (s.J-hi.val) x a) ≤
      ∑ a ∈ A, 2 * ∑ γ ∈ pathsFrom D lo hi m (placed s.L (s.J-hi.val) x a),
        (pathWeight φ C P lo hi ω γ)^p * (chordAt ω lo (γ.1 lo))^p := by
    filter_upwards [ae_restrict_of_ae hQ, ae_restrict_mem hBm] with ω hω hωB
    refine Finset.sum_le_sum fun a ha => ?_
    refine (le_two_mul_rpow (chordAt_le_two ω hi _) hp hp1).trans ?_
    gcongr
    refine hExp s hs D φ C P lo hi hlo m p hp hp1 ω hω _ hcl ?_ _ ?_
    · intro l hl d y hy A' hA' hF
      by_contra hcard
      refine hωB ?_
      have hy' : ∃ b ∈ offsetBox (pathRadius s.L ρ m (offsetRadius A) (s.J-hi.val)
          (s.J-l.succ.val)), y = placed s.L (s.J-l.succ.val) x b := hy
      obtain ⟨b, hb, hyb⟩ := hy'
      simp only [connectedTouching, Finset.mem_filter] at hA'
      obtain ⟨-, hconn, lab, hlab, hpatch⟩ := hA'
      exact ⟨l, (mem_stepsIn.mp hl).1, (mem_stepsIn.mp hl).2, A', hconn, hF,
        not_le.mp hcard, lab, hlab, _, hpatch, b, hb, hyb⟩
    · refine ⟨a, ?_, rfl⟩
      have h0 : pathRadius s.L ρ m (offsetRadius A) (s.J-hi.val) (s.J-hi.val) =
          offsetRadius A := by
        unfold pathRadius; rw [Nat.sub_self]; rfl
      rw [h0]; exact hA a ha
  refine (lintegral_mono_ae key).trans ?_
  refine (setLIntegral_le_lintegral _ _).trans (le_of_eq ?_)
  have hm := fun γ => measurable_term (D := D) φ C P lo hi p γ
  have hm2 : ∀ a, Measurable fun ω : DescentSample D =>
      2 * ∑ γ ∈ pathsFrom D lo hi m (placed s.L (s.J-hi.val) x a),
        (pathWeight φ C P lo hi ω γ)^p * (chordAt ω lo (γ.1 lo))^p := fun a =>
    Measurable.const_mul (Finset.measurable_sum _ fun γ _ => hm γ) 2
  rw [lintegral_finsetSum _ fun a _ => hm2 a]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [lintegral_const_mul _ (Finset.measurable_sum _ fun γ _ => hm γ),
    lintegral_finsetSum _ fun γ _ => hm γ]

end
end SigmaModel.Tilt.PathSumAsm
