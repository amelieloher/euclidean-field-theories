module

public import SigmaModel.Proofs.Tools.History.Norms
public import SigmaModel.Statements.Loc.Chain
public import SigmaModel.Proofs.Tools.Place.Stencil

/-! Parent chord moments are unchanged by the extension of the history in L5007. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.CostAngleChord

private noncomputable def pairNorm {n : ℕ} (g : StepGrid) (b Z : ℝ)
    (a c d e : ℕ) [NeZero a] [NeZero c] [NeZero d] [NeZero e]
    (f : Config (Site a c) n → ℝ) (f' : Config (Site d e) n → ℝ)
    (x : Lattice) (p : ℝ≥0∞) : ℝ≥0∞ :=
  let T := Periods.square a c
  let T' := Periods.square d e
  let ν := (productUnif (Site d e) n).withDensity fun V => ENNReal.ofReal (f' V / Z)
  let : IsFiniteMeasure (sphUnif n) := by unfold sphUnif; infer_instance
  let : IsFiniteMeasure (productUnif (Site a c) n) := by unfold productUnif; infer_instance
  let B := (Kernel.const (Config (Site d e) n) (productUnif (Site a c) n)).withDensity
    fun V q => ENNReal.ofReal ((f q / Z) *
      (∏ Y, g.blockKernel b
        (fun k => (q (T.siteOf g T' Y k) : Amb n)) (V Y)) / (f' V / Z))
  eLpNorm (fun z : Config (Site d e) n × Config (Site a c) n =>
    (z.2 (T.proj x) : Amb n) - z.1 (T.blockOf g T' (T.proj x))) p (ν ⊗ₘ B)

private theorem pairNorm_congr {n : ℕ} (g : StepGrid) (b : ℝ) {Z Z' : ℝ}
    {a c d e a' c' d' e' : ℕ} [NeZero a] [NeZero c] [NeZero d] [NeZero e]
    [NeZero a'] [NeZero c'] [NeZero d'] [NeZero e']
    (ha : a = a') (hc : c = c') (hd : d = d') (he : e = e') (hZ : Z = Z')
    (f : Config (Site a c) n → ℝ) (f' : Config (Site d e) n → ℝ)
    (F : Config (Site a' c') n → ℝ) (F' : Config (Site d' e') n → ℝ)
    (hf : HEq f F) (hf' : HEq f' F') (x : Lattice) (p : ℝ≥0∞) :
    pairNorm g b Z a c d e f f' x p = pairNorm g b Z' a' c' d' e' F F' x p := by
  subst ha hc hd he hZ
  cases hf
  cases hf'
  rfl

private theorem parent_norm_pair {n J : ℕ} (hn : 3 ≤ n)
    (t w : ℕ → ℕ) [∀ i, NeZero (t i)] [∀ i, NeZero (w i)]
    (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ) (A : ℕ → ℝ)
    (hcompat : (rectChain t w).IsCompatible g J)
    (hr : ∀ k < J, (g k).IsRegular A ∧ 0 < b k) (i : Fin J) (x : Lattice) (p : ℝ≥0∞) :
    let X := rectChain t w
    eLpNorm (fun q : X.LocHistory J n => (q i.castSucc ((X.per i).proj x) : Amb n) -
      q i.succ ((X.per i).blockOf (g i) (X.per (i + 1)) ((X.per i).proj x))) p
      (X.locHistoryLaw g b β J) =
    pairNorm (n := n) (g i) (b i) (periodPartition (X.per 0).proj n β)
      (t i) (w i) (t (i + 1)) (w (i + 1))
      (X.observed g b (X.gibbs β) i) (X.observed g b (X.gibbs β) (i + 1)) x p := by
  dsimp only
  let X := rectChain t w
  let F : Config (X.Grp (i + 1)) n × Config (X.Grp i) n → Amb n :=
    fun z => (z.2 ((X.per i).proj x) : Amb n) -
      z.1 ((X.per i).blockOf (g i) (X.per (i + 1)) ((X.per i).proj x))
  have hF : Continuous F := by
    dsimp [F]
    fun_prop
  let d (V : Config (X.Grp (i + 1)) n) (q : Config (X.Grp i) n) :=
    ENNReal.ofReal (X.locDensity g b β i q * X.locTransition g b i q V /
      X.locDensity g b β (i + 1) V)
  have hs := (LocHistoryProof.density_regularity (n := n) X g b β BlockKernel.proof A
    (by omega) hr i i.isLt.le).1.measurable
  have ho := (LocHistoryProof.density_regularity (n := n) X g b β BlockKernel.proof A
    (by omega) hr (i + 1) i.isLt).1.measurable
  have ht := (LocHistoryProof.transition_continuous (n := n) X g b BlockKernel.proof A
    (by omega) i (hr i i.isLt).1 (hr i i.isLt).2).measurable
  have hd : Measurable (Function.uncurry d) :=
    (((hs.comp measurable_snd).mul (ht.comp measurable_swap)).div
      (ho.comp measurable_fst)).ennreal_ofReal
  let : IsFiniteMeasure (sphUnif n) := by unfold sphUnif; infer_instance
  let : IsFiniteMeasure (productUnif (X.Grp i) n) := by unfold productUnif; infer_instance
  let B := (Kernel.const (Config (X.Grp (i + 1)) n) (productUnif (X.Grp i) n)).withDensity d
  have hB : LocHistoryProof.bayesKernel X g b β i = B := by
    ext V s hS
    rw [LocHistoryProof.bayes_eq_below X g b β BlockKernel.proof A (by omega) hr i i.isLt,
      show B V = (productUnif (X.Grp i) n).withDensity (d V) from by
        dsimp only [B]
        rw [Kernel.withDensity_apply _ hd, Kernel.const_apply]]
    rfl
  have hh := Tools.history_adjacent_eLpNorm (β := β) hn hcompat hr i p F
    hF.aestronglyMeasurable
  rw [hB] at hh
  simpa only [pairNorm, B, d, TorusChain.locMarginal, TorusChain.locDensity,
    TorusChain.locTransition, F, X] using hh

private theorem partition_congr (n : ℕ) (β : ℝ) {a c a' c' : ℕ}
    [NeZero a] [NeZero c] [NeZero a'] [NeZero c']
    (ha : a = a') (hc : c = c') :
    periodPartition (Periods.square a c).proj n β =
      periodPartition (Periods.square a' c').proj n β := by
  subst ha hc
  rfl

/-- The adjacent parent chord has the same norm in any two regular rectangular histories
whose sides agree through the upper level of the chord. -/
theorem parent_norm_congr {n J J' : ℕ} (hn : 3 ≤ n)
    (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ) (A : ℕ → ℝ)
    (t w t' w' : ℕ → ℕ) [∀ i, NeZero (t i)] [∀ i, NeZero (w i)]
    [∀ i, NeZero (t' i)] [∀ i, NeZero (w' i)]
    (hcompat : (rectChain t w).IsCompatible g J)
    (hcompat' : (rectChain t' w').IsCompatible g J')
    (hr : ∀ k < J, (g k).IsRegular A ∧ 0 < b k)
    (hr' : ∀ k < J', (g k).IsRegular A ∧ 0 < b k)
    (i : ℕ) (hi : i < J) (hi' : i < J')
    (hside : ∀ k ≤ i + 1, t k = t' k ∧ w k = w' k)
    (x : Lattice) (p : ℝ≥0∞) :
    let X := rectChain t w
    let X' := rectChain t' w'
    eLpNorm (fun q : X.LocHistory J n =>
      (q ⟨i, by omega⟩ ((X.per i).proj x) : Amb n) -
      q ⟨i + 1, by omega⟩ ((X.per i).blockOf (g i) (X.per (i + 1)) ((X.per i).proj x)))
      p (X.locHistoryLaw g b β J) =
    eLpNorm (fun q : X'.LocHistory J' n =>
      (q ⟨i, by omega⟩ ((X'.per i).proj x) : Amb n) -
      q ⟨i + 1, by omega⟩ ((X'.per i).blockOf (g i) (X'.per (i + 1)) ((X'.per i).proj x)))
      p (X'.locHistoryLaw g b β J') := by
  dsimp only
  refine (parent_norm_pair hn t w g b β A hcompat hr ⟨i, hi⟩ x p).trans
    (Eq.trans ?_ (parent_norm_pair hn t' w' g b β A hcompat' hr' ⟨i, hi'⟩ x p).symm)
  have hZ : periodPartition ((rectChain t w).per 0).proj n β =
      periodPartition ((rectChain t' w').per 0).proj n β :=
    partition_congr n β (hside 0 (by omega)).1 (hside 0 (by omega)).2
  exact pairNorm_congr (g i) (b i) (hside i (by omega)).1 (hside i (by omega)).2
    (hside (i + 1) le_rfl).1 (hside (i + 1) le_rfl).2 hZ _ _ _ _
    (rectChain_observed_heq g b β t w t' w' i (fun k hk => hside k (by omega)))
    (rectChain_observed_heq g b β t w t' w' (i + 1) hside) x p

end SigmaModel.CostAngleChord
