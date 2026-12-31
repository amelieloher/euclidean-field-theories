module

public import SigmaModel.Proofs.Euclid.Recursion.JetWords

/-!
# Mixed partial derivatives at a point as values of the Fréchet derivative

For `PolePolynomials` (P2:L2712–2716). `PoleCoreJets` gives smoothness at the points of the
parameter `0` only, so the passage from `euclidJet` to `iteratedFDeriv` is made at one point.
-/

public section

open Filter SigmaModel.Bg.RotationWords SigmaModel.EuclidRecursion
open scoped Topology ContDiff

namespace SigmaModel.PolePolynomials

variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] {d : ℕ}

/-- The iterated mixed partial derivative is the word of directional derivatives near every point
of differentiability of the length of the word. -/
theorem euclidMixed_eventuallyEq_word {F : (κ → ℝ) → EuclidCoords ι d → ℝ}
    (L : List (κ ⊕ EuclidCoord ι d)) (p : (κ → ℝ) × EuclidCoords ι d)
    (h : ContDiffAt ℝ (L.length : ℕ) (Function.uncurry F) p) :
    Function.uncurry (euclidMixed F L) =ᶠ[𝓝 p]
      directionWord (L.map jetDirection) (Function.uncurry F) := by
  induction L generalizing p with
  | nil => exact Eventually.of_forall fun _ => rfl
  | cons j L ih =>
    have hev : ∀ᶠ q in 𝓝 p,
        ContDiffAt ℝ ((L.length + 1 : ℕ)) (Function.uncurry F) q :=
      h.eventually (by simp)
    have heq := ih p (h.of_le (by simp))
    filter_upwards [hev, heq.eventuallyEq_nhds] with q hq hq'
    set w : Fin (L.map (jetDirection (κ := κ) (ι := ι) (d := d))).length →
        (κ → ℝ) × EuclidCoords ι d := (L.map jetDirection).get with hw
    have hn : (L.map (jetDirection (κ := κ) (ι := ι) (d := d))).length = L.length :=
      List.length_map _
    have hq1 : ContDiffAt ℝ (((L.map (jetDirection (κ := κ) (ι := ι) (d := d))).length + 1 : ℕ))
        (Function.uncurry F) q := by rwa [hn]
    have hword : directionWord (L.map jetDirection) (Function.uncurry F) =ᶠ[𝓝 q]
        fun y => iteratedFDeriv ℝ _ (Function.uncurry F) y w := by
      filter_upwards [hq1.eventually (by simp)] with y hy
      conv_lhs => rw [← List.ofFn_get (L.map jetDirection)]
      exact directionWord_ofFn_at _ w _ y (hy.of_le (by exact_mod_cast Nat.le_succ _))
    have hdw : DifferentiableAt ℝ
        (directionWord (L.map jetDirection) (Function.uncurry F)) q := by
      refine DifferentiableAt.congr_of_eventuallyEq ?_ hword
      have h1 := hq1.differentiableAt_iteratedFDeriv
        (m := (L.map (jetDirection (κ := κ) (ι := ι) (d := d))).length)
        (by exact_mod_cast Nat.lt_succ_self _)
      exact h1.continuousMultilinear_apply_const w
    have hd : DifferentiableAt ℝ (Function.uncurry (euclidMixed F L)) q :=
      hdw.congr_of_eventuallyEq hq'
    have hd' : HasFDerivAt (Function.uncurry (euclidMixed F L))
        (fderiv ℝ (Function.uncurry (euclidMixed F L)) q) (q.1, q.2) := hd.hasFDerivAt
    cases j with
    | inl k =>
      have h := hd'.comp q.1
        ((hasFDerivAt_id (𝕜 := ℝ) q.1).prodMk (hasFDerivAt_const q.2 q.1))
      change fderiv ℝ (Function.uncurry (euclidMixed F L) ∘ fun x => (id x, q.2))
        q.1 (Pi.single k 1) = _
      rw [h.fderiv]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, zero_apply,
        List.map_cons, directionWord, jetDirection, hq'.fderiv_eq]
    | inr c =>
      have h := hd'.comp q.2
        ((hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) q.2))
      change fderiv ℝ (Function.uncurry (euclidMixed F L) ∘ Prod.mk q.1)
        q.2 (Pi.single c 1) = _
      rw [h.fderiv]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, zero_apply,
        List.map_cons, directionWord, jetDirection, hq'.fderiv_eq]

/-- A list of mixed labels is a permutation of its parameters followed by its coordinates. -/
theorem perm_lefts_rights {α β : Type*} (l : List (α ⊕ β)) :
    l.Perm ((l.filterMap Sum.getLeft?).map Sum.inl ++
      (l.filterMap Sum.getRight?).map Sum.inr) := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    rcases a with a | a
    · simp only [List.filterMap_cons, Sum.getLeft?_inl, Sum.getRight?_inl, List.map_cons,
        List.cons_append]
      exact ih.cons (Sum.inl a)
    · simp only [List.filterMap_cons, Sum.getLeft?_inr, Sum.getRight?_inr, List.map_cons]
      exact (ih.cons (Sum.inr a)).trans List.perm_middle.symm

/-- A value of the Fréchet derivative on coordinate directions is the mixed partial derivative
with the parameters first. -/
theorem iteratedFDeriv_eq_euclidJet {F : (κ → ℝ) → EuclidCoords ι d → ℝ}
    {p : (κ → ℝ) × EuclidCoords ι d} (h : ContDiffAt ℝ ∞ (Function.uncurry F) p)
    {n : ℕ} (I : Fin n → κ ⊕ EuclidCoord ι d) :
    iteratedFDeriv ℝ n (Function.uncurry F) p (fun m => jetDirection (I m)) =
      euclidJet F ((List.ofFn I).filterMap Sum.getLeft?)
        ((List.ofFn I).filterMap Sum.getRight?) p.1 p.2 := by
  have hperm := perm_lefts_rights (List.ofFn I)
  set L := ((List.ofFn I).filterMap Sum.getLeft?).map Sum.inl ++
    ((List.ofFn I).filterMap Sum.getRight?).map Sum.inr with hL
  have hlen : L.length = n := by rw [← hperm.length_eq, List.length_ofFn]
  have hsm (m : ℕ) : ContDiffAt ℝ (m : ℕ) (Function.uncurry F) p :=
    h.of_le (by exact_mod_cast le_top)
  have h1 := directionWord_ofFn_at n (fun m => jetDirection (I m)) (Function.uncurry F) p (hsm n)
  have h2 : List.ofFn (fun m => jetDirection (I m)) =
      (List.ofFn I).map (jetDirection (κ := κ) (ι := ι) (d := d)) := by
    rw [List.map_ofFn]
    rfl
  rw [← h1, h2]
  refine ((directionWord_perm _ (hperm.map jetDirection) p (hsm _)).eq_of_nhds).trans ?_
  exact (euclidMixed_eventuallyEq_word L p (hsm _)).eq_of_nhds.symm

end SigmaModel.PolePolynomials
