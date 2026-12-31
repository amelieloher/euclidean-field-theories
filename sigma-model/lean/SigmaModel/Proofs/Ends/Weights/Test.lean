module

public import SigmaModel.Defs.Ends.Construction
public import SigmaModel.Defs.Moves.Increment
public import SigmaModel.Proofs.Compact.LocalCentres.Pullback
public import SigmaModel.Proofs.Compact.Truncation.PenaltyBasics

/-!
# `CompactReplacementWeights`: the sharp tests at intermediate thresholds (P2:L1724–1747)

The sharp test of one square reads the chords near the square, a computed local increment of the
energy (`CompactLocalIncrement`), and the balance or the ordinary power tests. It defines a closed
set of pairs of fields, and it is invariant under rotations of the spins.
-/

public section

open SigmaModel.Compact SigmaModel.Replace Set

namespace SigmaModel.CompactReplacementWeights

variable {R : ℕ} [NeZero R]

/-- The change of the penalty, summed over the bonds which meet `P`. -/
@[expose] noncomputable def penaltyChange (d : Tests) (P : Finset (Site R R))
    (q q' : Config (Site R R) 3) : ℝ :=
  d.ζ * ∑ e ∈ touchingBonds P, (d.B d.δ (chord q' e) - d.B d.δ (chord q e))

theorem chord_eq_of_off {n : ℕ} {P : Finset (Site R R)} {q q' : Config (Site R R) n}
    (h : ∀ x ∉ P, q' x = q x) {e : Bond R} (he : e ∉ touchingBonds P) : chord q' e = chord q e := by
  have he' : e.1 ∉ P ∧ e.tip ∉ P := by simpa [touchingBonds] using he
  unfold chord
  rw [h _ he'.1, h _ he'.2]

theorem V_sub (d : Tests) {P : Finset (Site R R)} {q q' : Config (Site R R) 3}
    (h : ∀ x ∉ P, q' x = q x) : d.V q' - d.V q = penaltyChange d P q q' := by
  unfold Tests.V penaltyChange
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine (Finset.sum_subset (Finset.subset_univ _) fun e _ he => ?_).symm
  rw [chord_eq_of_off h he, sub_self]

/-- The sharp test of the square `ball y r`: `ρ` is the reading radius of the computed
increment `Δ`, and `Dsw` the radius of the running condition of the ordinary replacements. -/
structure Sharp (d : Tests) (Cw dstar : ℝ) (ρ Dsw : ℕ)
    (Δ : Finset (Site R R) → Config (Site R R) 3 → Config (Site R R) 3 → ℝ)
    (high : Bool) (y : Site R R) (r : ℕ) (q q' : Config (Site R R) 3) : Prop where
  near : ∀ e : Bond R, e.1 ∈ neighbourhood (ball y r) (ρ + 1) →
    e.tip ∈ neighbourhood (ball y r) (ρ + 1) → chord q e ≤ d.τ / 2 ∧ chord q' e ≤ d.τ / 2
  touched : ∀ e ∈ touchingBonds (ball y r),
    chord q e ≤ 5 * d.τ / 64 ∧ chord q' e ≤ 5 * d.τ / 64
  drop : Δ (ball y r) q q' + penaltyChange d (ball y r) q q' ≤ -(3 / 4) * d.δ ^ 20
  high_test : high = true → r < 3 * ⌊1 / d.rate⌋₊ ∧
    replacementBalance q q' (ball y r) ≤ -(3 / 2) * dstar
  low_test : high = false → OrdinaryReplacementTest d Cw (3 * d.T / 16) q q' (ball y r) ∧
    ∀ x, siteDist x y ≤ Dsw → d.Ezero q x ≤ (3.5 : ℝ) * d.T

/-- The pairs of the old field and the new field on the square which pass the sharp test. -/
@[expose] def sharpSet (d : Tests) (Cw dstar : ℝ) (ρ Dsw : ℕ)
    (Δ : Finset (Site R R) → Config (Site R R) 3 → Config (Site R R) 3 → ℝ)
    (high : Bool) (y : Site R R) (r : ℕ) : Set (Config (Site R R ⊕ Site R R) 3) :=
  {z | Sharp d Cw dstar ρ Dsw Δ high y r (replaceOn (ball y r) z).1 (replaceOn (ball y r) z).2}

omit [NeZero R] in
theorem replaceOn_off {n : ℕ} (A : Finset (Site R R)) (z : Config (Site R R ⊕ Site R R) n) :
    ∀ x ∉ A, (replaceOn A z).2 x = (replaceOn A z).1 x := fun x hx => by
  simp [replaceOn, hx]

theorem Sharp.mem_pairs {d : Tests} {ρ : ℕ} {y : Site R R} {r : ℕ}
    {q q' : Config (Site R R) 3} (hτ : 0 < d.τ) (hoff : ∀ x ∉ ball y r, q' x = q x)
    (h : ∀ e : Bond R, e.1 ∈ neighbourhood (ball y r) (ρ + 1) →
      e.tip ∈ neighbourhood (ball y r) (ρ + 1) → chord q e ≤ d.τ / 2 ∧ chord q' e ≤ d.τ / 2) :
    (q, q') ∈ IncrementPairs d.τ (ball y r) ρ := by
  refine ⟨fun x hx => (hoff x hx).symm, fun e h1 h2 => ?_⟩
  have hm : neighbourhood (ball y r) ρ ⊆ neighbourhood (ball y r) (ρ + 1) := by
    intro x hx
    simp only [neighbourhood, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    obtain ⟨a, ha, hd⟩ := hx
    exact ⟨a, ha, by omega⟩
  obtain ⟨ha, hb⟩ := h e (hm h1) (hm h2)
  exact ⟨by change chord q e < d.τ; linarith, by change chord q' e < d.τ; linarith⟩

/-! ### Closedness -/

omit [NeZero R] in
private theorem continuous_chord_comp {Z : Type*} [TopologicalSpace Z]
    {f : Z → Config (Site R R) 3} (hf : Continuous f) (e : Bond R) :
    Continuous fun z => chord (f z) e := by
  unfold chord
  exact ((continuous_subtype_val.comp ((continuous_apply e.1).comp hf)).sub
    (continuous_subtype_val.comp ((continuous_apply e.tip).comp hf))).norm

private theorem continuous_Ezero_comp {Z : Type*} [TopologicalSpace Z]
    {f : Z → Config (Site R R) 3} (hf : Continuous f) (d : Tests) (x : Site R R) :
    Continuous fun z => d.Ezero (f z) x := by
  unfold Tests.Ezero
  refine continuous_finsetSum _ fun e _ => ?_
  have hc := continuous_chord_comp hf e
  split
  · exact (continuous_const.mul (hc.rpow_const fun _ => Or.inr (by norm_num [p]))).mul
      (continuous_const.sub (d.chordCut.smooth.continuous.comp hc))
  · exact continuous_const

omit [NeZero R] in
private theorem continuous_replace_fst (A : Finset (Site R R)) :
    Continuous fun z : Config (Site R R ⊕ Site R R) 3 => (replaceOn A z).1 :=
  continuous_pi fun x => continuous_apply (Sum.inl x)

omit [NeZero R] in
private theorem continuous_replace_snd (A : Finset (Site R R)) :
    Continuous fun z : Config (Site R R ⊕ Site R R) 3 => (replaceOn A z).2 := by
  refine continuous_pi fun x => ?_
  by_cases h : x ∈ A
  · simpa only [replaceOn, h, ite_true] using continuous_apply (Sum.inr x)
  · simpa only [replaceOn, h, ite_false] using continuous_apply (Sum.inl x)

/-- The computed increment is continuous where the chords near the square are short. -/
theorem continuousOn_increment {τ C agr : ℝ} {s l ρ : ℕ} {U : Config (Site R R) 3 → ℝ}
    {Δ : Finset (Site R R) → Config (Site R R) 3 → Config (Site R R) 3 → ℝ}
    (hΔ : LocalIncrement τ C agr s l ρ U Δ) {A : Finset (Site R R)} {y : Site R R}
    (hA : A ⊆ ball y l) :
    ContinuousOn (fun z : Config (Site R R ⊕ Site R R) 3 =>
        Δ A (replaceOn A z).1 (replaceOn A z).2) {z | replaceOn A z ∈ IncrementPairs τ A ρ} := by
  have h := (hΔ A y hA).2.2.1.continuousOn
  have hc : Continuous fun z : Config (Site R R ⊕ Site R R) 3 => fun x => (z x : Amb 3) :=
    continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x)
  refine (h.comp hc.continuousOn fun z hz =>
    CompactLocalCentres.ambientChart_coe _ z hz).congr fun z _ => ?_
  exact (CompactLocalCentres.normalizedExtension_coe
    (fun w => Δ A (replaceOn A w).1 (replaceOn A w).2) z).symm

theorem isClosed_sharpSet {d : Tests} (hτ : 0 < d.τ) {Cw dstar τ C agr : ℝ} (hτe : d.τ = τ)
    {s l ρ Dsw : ℕ} {U : Config (Site R R) 3 → ℝ}
    {Δ : Finset (Site R R) → Config (Site R R) 3 → Config (Site R R) 3 → ℝ}
    (hΔ : LocalIncrement τ C agr s l ρ U Δ) (high : Bool) (y : Site R R) {r : ℕ} (hr : r ≤ l) :
    IsClosed (sharpSet d Cw dstar ρ Dsw Δ high y r) := by
  let A := ball y r
  have hA : A ⊆ ball y l := by
    intro x hx
    simp only [A, ball, square, Finset.mem_image, Finset.mem_product, Finset.mem_range] at hx ⊢
    obtain ⟨k, hk, rfl⟩ := hx
    refine ⟨(k.1 + (l - r), k.2 + (l - r)), by omega, ?_⟩
    refine Prod.ext ?_ ?_ <;>
      · simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
        push_cast [Nat.cast_sub hr]
        ring
  have h1 := continuous_replace_fst (R := R) A
  have h2 := continuous_replace_snd (R := R) A
  have c1 := fun e => continuous_chord_comp h1 e
  have c2 := fun e => continuous_chord_comp h2 e
  have hp : (0 : ℝ) ≤ p := by norm_num [p]
  let N : Set (Config (Site R R ⊕ Site R R) 3) := {z | ∀ e : Bond R,
    e.1 ∈ neighbourhood A (ρ + 1) → e.tip ∈ neighbourhood A (ρ + 1) →
      chord (replaceOn A z).1 e ≤ d.τ / 2 ∧ chord (replaceOn A z).2 e ≤ d.τ / 2}
  have hN : IsClosed N := by
    simp only [N, ofPred_forall, ofPred_and]
    exact isClosed_iInter fun e => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      (isClosed_le (c1 e) continuous_const).inter (isClosed_le (c2 e) continuous_const)
  have hdrop : IsClosed (N ∩ (fun z => Δ A (replaceOn A z).1 (replaceOn A z).2 +
      penaltyChange d A (replaceOn A z).1 (replaceOn A z).2) ⁻¹' Iic (-(3 / 4) * d.δ ^ 20)) := by
    refine ContinuousOn.preimage_isClosed_of_isClosed ?_ hN isClosed_Iic
    refine ContinuousOn.add ?_ ?_
    · refine (continuousOn_increment hΔ hA).mono fun z hz => ?_
      rw [mem_ofPred_eq, ← hτe]
      exact Sharp.mem_pairs hτ (replaceOn_off A z) hz
    · refine (continuous_const.mul (continuous_finsetSum _ fun e _ => ?_)).continuousOn
      exact ((Compact.penalty_smooth d d.δ).continuous.comp (c2 e)).sub
        ((Compact.penalty_smooth d d.δ).continuous.comp (c1 e))
  have htouch : IsClosed {z : Config (Site R R ⊕ Site R R) 3 | ∀ e ∈ touchingBonds A,
      chord (replaceOn A z).1 e ≤ 5 * d.τ / 64 ∧ chord (replaceOn A z).2 e ≤ 5 * d.τ / 64} := by
    simp only [ofPred_forall, ofPred_and]
    exact isClosed_iInter fun e => isClosed_iInter fun _ =>
      (isClosed_le (c1 e) continuous_const).inter (isClosed_le (c2 e) continuous_const)
  have hbal : IsClosed {z : Config (Site R R ⊕ Site R R) 3 | high = true →
      r < 3 * ⌊1 / d.rate⌋₊ ∧
        replacementBalance (replaceOn A z).1 (replaceOn A z).2 A ≤ -(3 / 2) * dstar} := by
    simp only [ofPred_forall, ofPred_and]
    refine isClosed_iInter fun _ => isClosed_const.inter (isClosed_le ?_ continuous_const)
    unfold replacementBalance replacementPower
    exact (continuous_const.mul (continuous_finsetSum _ fun e _ =>
      (c2 e).rpow_const fun _ => Or.inr hp)).sub
      (continuous_const.mul (continuous_finsetSum _ fun e _ =>
        (c1 e).rpow_const fun _ => Or.inr hp))
  have hlow : IsClosed {z : Config (Site R R ⊕ Site R R) 3 | high = false →
      OrdinaryReplacementTest d Cw (3 * d.T / 16) (replaceOn A z).1 (replaceOn A z).2 A ∧
        ∀ x, siteDist x y ≤ Dsw → d.Ezero (replaceOn A z).1 x ≤ (3.5 : ℝ) * d.T} := by
    unfold OrdinaryReplacementTest localPowerVariation
    simp only [ofPred_forall, ofPred_and, ofPred_or]
    refine isClosed_iInter fun _ => IsClosed.inter (IsClosed.union ?_ ?_) ?_
    · exact isClosed_iInter fun e => isClosed_iInter fun _ => isClosed_le
        (continuous_const.mul ((c2 e).rpow_const fun _ => Or.inr hp)) continuous_const
    · refine isClosed_le (continuous_finsetSum _ fun e _ => ?_) continuous_const
      split
      · exact (((c2 e).rpow_const fun _ => Or.inr hp).sub
          ((c1 e).rpow_const fun _ => Or.inr hp)).abs
      · exact continuous_const
    · exact isClosed_iInter fun x => isClosed_iInter fun _ =>
        isClosed_le (continuous_Ezero_comp h1 d x) continuous_const
  have h : sharpSet d Cw dstar ρ Dsw Δ high y r = (N ∩ (fun z =>
      Δ A (replaceOn A z).1 (replaceOn A z).2 +
        penaltyChange d A (replaceOn A z).1 (replaceOn A z).2) ⁻¹' Iic (-(3 / 4) * d.δ ^ 20)) ∩
      {z | ∀ e ∈ touchingBonds A, chord (replaceOn A z).1 e ≤ 5 * d.τ / 64 ∧
        chord (replaceOn A z).2 e ≤ 5 * d.τ / 64} ∩
      {z | high = true → r < 3 * ⌊1 / d.rate⌋₊ ∧
        replacementBalance (replaceOn A z).1 (replaceOn A z).2 A ≤ -(3 / 2) * dstar} ∩
      {z | high = false →
        OrdinaryReplacementTest d Cw (3 * d.T / 16) (replaceOn A z).1 (replaceOn A z).2 A ∧
          ∀ x, siteDist x y ≤ Dsw → d.Ezero (replaceOn A z).1 x ≤ (3.5 : ℝ) * d.T} := by
    ext z
    exact ⟨fun h => ⟨⟨⟨⟨h.near, h.drop⟩, h.touched⟩, h.high_test⟩, h.low_test⟩,
      fun h => ⟨h.1.1.1.1, h.1.1.2, h.1.1.1.2, h.1.2, h.2⟩⟩
  rw [h]
  exact ((hdrop.inter htouch).inter hbal).inter hlow

/-! ### Rotations -/

/-- The sharp test reads the fields through the chords and the computed increment only. -/
theorem Sharp.of_chord {d : Tests} {Cw dstar : ℝ} {ρ Dsw : ℕ}
    {Δ : Finset (Site R R) → Config (Site R R) 3 → Config (Site R R) 3 → ℝ}
    {high : Bool} {y : Site R R} {r : ℕ} {q q' p p' : Config (Site R R) 3}
    (h : Sharp d Cw dstar ρ Dsw Δ high y r q q')
    (h1 : ∀ e, chord p e = chord q e) (h2 : ∀ e, chord p' e = chord q' e)
    (hΔ : Δ (ball y r) p p' = Δ (ball y r) q q') : Sharp d Cw dstar ρ Dsw Δ high y r p p' where
  near := by simpa only [h1, h2] using h.near
  touched := by simpa only [h1, h2] using h.touched
  drop := by simpa only [penaltyChange, h1, h2, hΔ] using h.drop
  high_test := by simpa only [replacementBalance, replacementPower, h1, h2] using h.high_test
  low_test := by
    simpa only [OrdinaryReplacementTest, localPowerVariation, Tests.Ezero, h1, h2]
      using h.low_test

omit [NeZero R] in
theorem chord_rot {n : ℕ} (g : Amb n ≃ₗᵢ[ℝ] Amb n) (q : Config (Site R R) n) (e : Bond R) :
    chord (rotConfig g q) e = chord q e := by
  unfold chord rotConfig rotSpin
  change ‖g (q e.1 : Amb n) - g (q e.tip : Amb n)‖ = _
  rw [← map_sub, g.norm_map]

theorem sharpSet_rot {d : Tests} (hτ : 0 < d.τ) {Cw dstar τ C agr : ℝ} (hτe : d.τ = τ)
    {s l ρ Dsw : ℕ} {U : Config (Site R R) 3 → ℝ}
    {Δ : Finset (Site R R) → Config (Site R R) 3 → Config (Site R R) 3 → ℝ}
    (hΔ : LocalIncrement τ C agr s l ρ U Δ) (high : Bool) (y : Site R R) {r : ℕ} (hA : r ≤ l)
    (g : Amb 3 ≃ₗᵢ[ℝ] Amb 3) (z : Config (Site R R ⊕ Site R R) 3)
    (hz : z ∈ sharpSet d Cw dstar ρ Dsw Δ high y r) :
    rotConfig g z ∈ sharpSet d Cw dstar ρ Dsw Δ high y r := by
  have e1 : (replaceOn (ball y r) (rotConfig g z)).1 =
      rotConfig g (replaceOn (ball y r) z).1 := rfl
  have e2 : (replaceOn (ball y r) (rotConfig g z)).2 =
      rotConfig g (replaceOn (ball y r) z).2 := by
    funext x
    simp only [replaceOn, rotConfig]
    split <;> rfl
  have hsub : ball y r ⊆ ball y l := by
    intro x hx
    simp only [ball, square, Finset.mem_image, Finset.mem_product, Finset.mem_range] at hx ⊢
    obtain ⟨k, hk, rfl⟩ := hx
    refine ⟨(k.1 + (l - r), k.2 + (l - r)), by omega, ?_⟩
    refine Prod.ext ?_ ?_ <;>
      · simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
        push_cast [Nat.cast_sub hA]
        ring
  have hp := Sharp.mem_pairs hτ (replaceOn_off (ball y r) z) hz.near
  change Sharp d Cw dstar ρ Dsw Δ high y r _ _
  rw [e1, e2]
  refine Sharp.of_chord hz (chord_rot g _) (chord_rot g _) ?_
  exact (hΔ (ball y r) y hsub).2.1 _ (hτe ▸ hp) g

end SigmaModel.CompactReplacementWeights
