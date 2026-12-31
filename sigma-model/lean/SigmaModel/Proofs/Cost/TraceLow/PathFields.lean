module

public import SigmaModel.Statements.Cost.Path
public import SigmaModel.Proofs.Tools.History.Forward
public import SigmaModel.Proofs.Loc.Reflection.Density
public import Mathlib.Analysis.Convex.Integral

/-! Continuity of projected paths and forward conditional averaging, L5123–L5129. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace SigmaModel.CostTraceLow

open FormCalc

private theorem continuous_horizontal {Ω : Type*} [TopologicalSpace Ω] {n : ℕ}
    {s : Ω → Sph n} {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hs : Continuous s) (hA : Continuous A) :
    Continuous (fun q => horizontalPart (s q : Amb n) (A q)) := by
  apply continuous_matrix
  intro i j
  simp only [horizontalPart, Matrix.sub_apply, Matrix.vecMulVec_apply, Matrix.mulVec,
    dotProduct]
  have hspin (k : Fin n) : Continuous (fun q => (s q : Amb n) k) :=
    (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) k).comp (continuous_subtype_val.comp hs)
  have hmat (i j : Fin n) : Continuous (fun q => A q i j) := (continuous_apply j).comp
    ((continuous_apply i).comp hA)
  fun_prop

private theorem continuous_path_last {Ω : Type*} [TopologicalSpace Ω] {n : ℕ}
    (s : ℕ → Ω → Sph n) (hs : ∀ k, Continuous (s k))
    (ks : List ℕ) (A : Ω → Matrix (Fin n) (Fin n) ℝ) (hA : Continuous A) :
    Continuous (fun q => (((costPath (fun k => s k q) (A q) ks).getLast?).map
      (fun v => v.2.1)).getD 0) := by
  induction ks generalizing A with
  | nil => simpa [costPath] using (continuous_const : Continuous fun _ : Ω =>
      (0 : Matrix (Fin n) (Fin n) ℝ))
  | cons k ks ih =>
    cases ks with
    | nil => simpa [costPath] using continuous_horizontal (hs k) hA
    | cons l ls =>
      simpa only [costPath, List.getLast?_cons_cons] using
        ih (fun q => horizontalPart (s k q : Amb n) (A q))
          (continuous_horizontal (hs k) hA)

/-- The final rotation at a fixed microscopic descendant depends continuously on the history. -/
theorem pathFinal_continuous {n J : ℕ} (X : TorusChain) (g : ℕ → StepGrid)
    (B : ℕ → ℝ) (k : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (x : X.Grp 0) :
    Continuous (fun ω : X.LocHistory J n =>
      costPathFinal (fun l => costAncestorSpin g ω l x) B k A) := by
  apply continuous_path_last (fun l ω => costAncestorSpin g ω l x) _ _ _ continuous_const
  intro l
  exact (continuous_apply _).comp (continuous_apply _)

/-- The rotation array of a continuously varying matrix at each descendant is continuous. -/
theorem rotation_history_continuous {Ω ι : Type*} [TopologicalSpace Ω] [Fintype ι]
    {n : ℕ} (q : Ω → Config ι n) (hq : Continuous q)
    (f : ι → ℝ) (A : ι → Ω → Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ x, Continuous (A x)) :
    Continuous (fun ω => rotArr f (fun x => A x ω) (q ω)) := by
  apply continuous_pi
  intro I
  let x := (I 0).1
  let i := (I 0).2
  change Continuous (fun ω => f x * ∑ j, A x ω i j * (q ω x : Amb n) j)
  have hspin (j : Fin n) : Continuous (fun ω => (q ω x : Amb n) j) :=
    (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) j).comp
      (continuous_subtype_val.comp ((continuous_apply x).comp hq))
  have hmat (j : Fin n) : Continuous (fun ω => A x ω i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp (hA x))
  exact continuous_const.mul (continuous_finsetSum _ fun j _ => (hmat j).mul (hspin j))

section Forward

variable {n J : ℕ} (X : TorusChain) (g : ℕ → StepGrid) (b : ℕ → ℝ)

private theorem continuous_assemble :
    Continuous (fun z : Config (X.Grp 0) n ×
      (∀ j : Fin J, Config (X.Grp (j.val + 1)) n) =>
        (Fin.cases z.1 z.2 : X.LocHistory J n)) := by
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun k => ?_) i
  · exact continuous_fst
  · exact (continuous_apply k).comp continuous_snd

/-- Every continuous path test is integrable on each conditional future. -/
theorem future_integrable (A : ℕ → ℝ) (hn : 2 ≤ n)
    (hr : ∀ k < J, (g k).IsRegular A ∧ 0 < b k)
    (f : X.LocHistory J n → ℝ) (hf : Continuous f) (q : Config (X.Grp 0) n) :
    Integrable (fun V => f (Fin.cases q V)) (X.liftFutureLaw g b q) := by
  have : IsProbabilityMeasure (X.liftFutureLaw (J := J) g b q) :=
    Tools.liftFutureLaw_probability X g b A hn hr q
  let : CompactSpace (Sph n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  exact (hf.comp ((continuous_assemble X).comp
    (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

/-- The forward mean of a continuous test is measurable and bounded on the
full microscopic space. -/
theorem forward_measurable_bounded (A : ℕ → ℝ) (hn : 2 ≤ n) (β : ℝ)
    (hr : ∀ k < J, (g k).IsRegular A ∧ 0 < b k)
    (f : X.LocHistory J n → ℝ) (hf : Continuous f) :
    Measurable (X.liftHat g b f) ∧ ∃ C, ∀ q, ‖X.liftHat g b f q‖ ≤ C := by
  obtain ⟨κ, hκ, eκ, _⟩ := Tools.liftFutureLaw_kernel (n := n) (J := J) X g b A hn β hr
  let F (z : Config (X.Grp 0) n × (∀ j : Fin J, Config (X.Grp (j.val + 1)) n)) :=
    f (Fin.cases z.1 z.2)
  have hF : Continuous F := hf.comp (continuous_assemble X)
  have he : (fun q => ∫ v, F (q, v) ∂κ q) = X.liftHat g b f := by
    funext q
    rw [eκ q]
    rfl
  refine ⟨he ▸ (hF.measurable.stronglyMeasurable.integral_kernel_prod_right'
    (κ := κ)).measurable, ?_⟩
  let : CompactSpace (Sph n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max C 0, fun q => ?_⟩
  have : IsProbabilityMeasure (X.liftFutureLaw (J := J) g b q) :=
    Tools.liftFutureLaw_probability X g b A hn hr q
  unfold TorusChain.liftHat
  simpa only [Measure.real, measure_univ, ENNReal.toReal_one, mul_one] using
    norm_integral_le_of_norm_le_const (μ := X.liftFutureLaw g b q)
      (C := max C 0) (Filter.Eventually.of_forall fun V =>
        (hC (Fin.cases q V) (Set.mem_univ _)).trans (le_max_left _ _))

/-- Conditional Jensen for a single real component, before passing to a form class. -/
theorem forward_square_le (A : ℕ → ℝ) (hn : 2 ≤ n)
    (hr : ∀ k < J, (g k).IsRegular A ∧ 0 < b k)
    (f : X.LocHistory J n → ℝ) (hf : Continuous f) (q : Config (X.Grp 0) n) :
    (X.liftHat g b f q) ^ 2 ≤ X.liftHat g b (fun ω => f ω ^ 2) q := by
  have : IsProbabilityMeasure (X.liftFutureLaw (J := J) g b q) :=
    Tools.liftFutureLaw_probability X g b A hn hr q
  exact (even_two.convexOn_pow (𝕜 := ℝ)).map_integral_le
    (continuous_pow 2).continuousOn isClosed_univ
    (Filter.Eventually.of_forall fun _ => Set.mem_univ _)
    (future_integrable X g b A hn hr f hf q)
    (future_integrable X g b A hn hr (fun ω => f ω ^ 2) (hf.pow 2) q)

end Forward

end SigmaModel.CostTraceLow
