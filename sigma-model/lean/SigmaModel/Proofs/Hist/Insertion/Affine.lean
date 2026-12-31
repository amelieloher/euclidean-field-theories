module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries

/-!
General facts on iterated derivatives, used for the histories of P2:L2220–2241 and
L2293–2296: pull-back under an affine map on an open set, vanishing of a derivative along a
direction which the function does not read, and the expansion of a multilinear map on a
product space into single coordinates.
-/

public section

open Filter Set
open scoped Topology

namespace SigmaModel.HistoryAffine

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Derivatives of `s ↦ f (a + L s)` for `f` smooth on an open set. -/
theorem iteratedFDeriv_comp_affine {f : E → G} {O : Set E} (hO : IsOpen O) {k : ℕ}
    (hf : ContDiffOn ℝ k f O) (a : E) (L : F →L[ℝ] E) (t : F) (ht : a + L t ∈ O)
    (e : Fin k → F) :
    iteratedFDeriv ℝ k (fun s => f (a + L s)) t e =
      iteratedFDeriv ℝ k f (a + L t) fun i => L (e i) := by
  set U : Set E := (fun z => a + z) ⁻¹' O with hU
  have hUo : IsOpen U := hO.preimage (continuous_const.add continuous_id)
  have hg : ContDiffOn ℝ k (fun z => f (a + z)) U :=
    hf.comp (contDiff_const.add contDiff_id).contDiffOn fun z hz => hz
  have hPo : IsOpen (L ⁻¹' U) := hUo.preimage L.continuous
  have h := L.iteratedFDerivWithin_comp_right (f := fun z => f (a + z)) hg hUo.uniqueDiffOn
    hPo.uniqueDiffOn (x := t) (show L t ∈ U from ht) (i := k) le_rfl
  rw [iteratedFDerivWithin_of_isOpen k hPo (show t ∈ L ⁻¹' U from ht),
    iteratedFDerivWithin_of_isOpen k hUo (show L t ∈ U from ht),
    iteratedFDeriv_comp_add_left] at h
  exact congrArg (fun M => M e) h

/-- A function which near `x` reads only the coordinates in `S` has vanishing derivatives
along every family of directions one of which vanishes on `S`. -/
theorem iteratedFDeriv_eq_zero_of_unread {ι V : Type*} [Fintype ι] [NormedAddCommGroup V]
    [NormedSpace ℝ V] {f : (ι → V) → G} {O : Set (ι → V)} (hO : IsOpen O) {k : ℕ}
    (hf : ContDiffOn ℝ k f O) {x : ι → V} (hx : x ∈ O) (S : ι → Prop) [DecidablePred S]
    (hfac : ∀ᶠ v in 𝓝 x, f v = f fun w => if S w then v w else x w)
    (e : Fin k → ι → V) (he : ∃ i, ∀ w, S w → e i w = 0) :
    iteratedFDeriv ℝ k f x e = 0 := by
  let P : (ι → V) →L[ℝ] (ι → V) :=
    ContinuousLinearMap.pi fun w => if S w then ContinuousLinearMap.proj w else 0
  have hP : ∀ v w, P v w = if S w then v w else 0 := fun v w => by
    by_cases h : S w <;> simp [P, h]
  have haff : ∀ v, x - P x + P v = fun w => if S w then v w else x w := by
    intro v
    funext w
    simp only [Pi.add_apply, Pi.sub_apply, hP]
    split <;> simp
  have hx' : x - P x + P x = x := sub_add_cancel _ _
  have heq : f =ᶠ[𝓝 x] fun v => f (x - P x + P v) := by
    filter_upwards [hfac] with v hv
    rw [hv, haff]
  rw [(heq.iteratedFDeriv ℝ k).eq_of_nhds,
    iteratedFDeriv_comp_affine hO hf _ P x (by rw [hx']; exact hx), hx']
  obtain ⟨i, hi⟩ := he
  refine (iteratedFDeriv ℝ k f x).map_coord_zero i ?_
  funext w
  rw [hP]
  split_ifs with h
  exacts [hi w h, rfl]

/-- A multilinear map on a product space, expanded in single coordinates. -/
theorem multilinear_eq_sum_single {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin k => ι → V) G)
    (A : Fin k → Finset ι) (h : Fin k → ι → V) (hA : ∀ i w, w ∉ A i → h i w = 0) :
    M h = ∑ z ∈ Fintype.piFinset A, M fun i => Pi.single (z i) (h i (z i)) := by
  have hh : h = fun i => ∑ w ∈ A i, Pi.single w (h i w) := by
    funext i u
    rw [Finset.sum_apply, Finset.sum_pi_single]
    split_ifs with hu
    exacts [rfl, hA i u hu]
  conv_lhs => rw [hh]
  exact M.toMultilinearMap.map_sum_finset (fun i w => Pi.single w (h i w)) A

end SigmaModel.HistoryAffine
