module

public import SigmaModel.Statements.Reflection.Edge
public import SigmaModel.Proofs.Reflection.Neighbour.Local
public import SigmaModel.Proofs.Reflection.Limits.Symmetry
public import SigmaModel.Proofs.Bg.Laws.Tower.ExteriorField

/-!
# `PlaneNeighbourCorrelation` (L6606)

Conditioning at the origin gives a tilted sphere law (L239–L241). The mean
projection on the neighbour field is positive whenever that field is nonzero.
The local Gibbs law gives such fields positive probability.
-/

public section

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace SigmaModel
namespace ReflectionNeighbour

private def east : Site 0 0 := (1, 0)
private def west : Site 0 0 := (-1, 0)
private def north : Site 0 0 := (0, 1)
private def south : Site 0 0 := (0, -1)
private def origin : Site 0 0 := (0, 0)

private noncomputable def neighbours {n : ℕ} (q : Config (Site 0 0) n) : Amb n :=
  ((q east : Amb n) + q west) + ((q north : Amb n) + q south)

private theorem neighbours_continuous {n : ℕ} :
    Continuous (neighbours : Config (Site 0 0) n → Amb n) := by
  unfold neighbours
  fun_prop

private theorem neighbours_norm_integral_pos {n : ℕ} {hn : 0 < n} {β : ℝ}
    {μ : ProbabilityMeasure (Config (Site 0 0) n)} (hμ : IsDyadicPlaneLimit hn β μ) :
    0 < ∫ q, ‖neighbours q‖ ∂μ.1 := by
  let v : Sph n := ⟨EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ), by simp⟩
  have hv : ‖(v : Amb n)‖ = 1 := by simp
  have hq : neighbours (fun _ => v) = (4 : ℝ) • (v : Amb n) := by
    simp only [neighbours]
    module
  refine dyadic_local_integral_pos hμ {east, west, north, south} neighbours_continuous.norm
    (fun _ _ h => ?_) (fun _ => norm_nonneg _) (fun _ => v) ?_
  · unfold neighbours
    rw [h east (by simp : east ∈ ({east, west, north, south} : Finset _)),
      h west (by simp : west ∈ ({east, west, north, south} : Finset _)),
      h north (by simp : north ∈ ({east, west, north, south} : Finset _)),
      h south (by simp : south ∈ ({east, west, north, south} : Finset _))]
  · rw [hq, norm_smul, hv]
    norm_num

private theorem origin_update {n : ℕ} (hn : 0 < n) {β : ℝ}
    (η : Config (Site 0 0) n) :
    let Q : Finset (Site 0 0) := {origin}
    (∫ q, ⟪(glue Q q η origin : Amb n), neighbours (glue Q q η)⟫ ∂condLaw β Q η) =
      (∫ u : Sph n, Real.exp (β * ⟪(u : Amb n), neighbours η⟫) ∂sphUnif n)⁻¹ *
      ∫ u : Sph n, Real.exp (β * ⟪(u : Amb n), neighbours η⟫) *
        ⟪(u : Amb n), neighbours η⟫ ∂sphUnif n := by
  dsimp only
  let Q : Finset (Site 0 0) := {origin}
  let o : Q := ⟨origin, Finset.mem_singleton_self _⟩
  let : Unique Q := ⟨⟨o⟩, fun x => Subtype.ext (Finset.mem_singleton.mp x.2)⟩
  let := isProbabilityMeasure_sphUnif hn
  let : IsProbabilityMeasure (productUnif Q n) := by unfold productUnif; infer_instance
  have hfield (q : Config Q n) : neighbours (glue Q q η) = neighbours η := by
    unfold neighbours
    rw [glue_of_notMem _ _ (by decide : east ∉ Q), glue_of_notMem _ _ (by decide : west ∉ Q),
      glue_of_notMem _ _ (by decide : north ∉ Q), glue_of_notMem _ _ (by decide : south ∉ Q)]
  have hlaw := Bg.CondLawExteriorField.proof n 0 0 hn β Q η
  have hs (q : Config Q n) :
      -(∑ i : Fin 2, ∑ x : Q, if h : (x : Site 0 0) + step 0 0 i ∈ Q then
        β / 2 * ‖(q x : Amb n) - (q ⟨(x : Site 0 0) + step 0 0 i, h⟩ : Amb n)‖ ^ 2
        else 0) + β * ∑ x : Q, ⟪(q x : Amb n), Bg.exteriorField Q η x⟫ =
        β * ⟪(q o : Amb n), neighbours η⟫ := by
    have h₁ : origin + step 0 0 0 ∉ Q := by decide
    have h₂ : origin + step 0 0 1 ∉ Q := by decide
    have h₃ : origin - step 0 0 0 ∉ Q := by decide
    have h₄ : origin - step 0 0 1 ∉ Q := by decide
    simp only [Fin.sum_univ_two, Fintype.sum_unique, Unique.default_eq o,
      Bg.exteriorField, o, h₁, h₂, h₃, h₄, dite_false, ite_false, add_zero, neg_zero, zero_add]
    rfl
  change (∫ q, ⟪(glue Q q η origin : Amb n), neighbours (glue Q q η)⟫ ∂condLaw β Q η) = _
  have horigin (q : Config Q n) : glue Q q η origin = q o := glue_of_mem q η o.2
  simp_rw [hlaw, hs, hfield, horigin]
  let t (u : Sph n) := ⟪(u : Amb n), neighbours η⟫
  have ht : Continuous t := continuous_subtype_val.inner continuous_const
  have hEval := measurePreserving_eval (fun _ : Q => sphUnif n) o
  have hmap (f : Sph n → ℝ) (hf : Continuous f) :
      (∫ q : Config Q n, f (q o) ∂productUnif Q n) = ∫ u, f u ∂sphUnif n := by
    change (∫ q, f (Function.eval o q) ∂Measure.pi (fun _ : Q => sphUnif n)) = _
    rw [← integral_map hEval.measurable.aemeasurable hf.aestronglyMeasurable, hEval.map_eq]
  have he : Continuous fun q : Config Q n => β * t (q o) :=
    continuous_const.mul (ht.comp (continuous_apply o))
  change (∫ q, t (q o) ∂normalize ((productUnif Q n).withDensity fun q =>
    ENNReal.ofReal (Real.exp (β * t (q o))))) = _
  rw [expDensity_integral _ he]
  rw [hmap (fun u => Real.exp (β * t u)) (continuous_const.mul ht).rexp,
    hmap (fun u => Real.exp (β * t u) * t u) ((continuous_const.mul ht).rexp.mul ht)]

private theorem origin_spin_field_pos {n : ℕ} {hn : 0 < n} {β : ℝ} (hβ : 0 < β)
    {μ : ProbabilityMeasure (Config (Site 0 0) n)} (hμ : IsDyadicPlaneLimit hn β μ) :
    0 < ∫ q, ⟪(q origin : Amb n), neighbours q⟫ ∂μ.1 := by
  let : IsProbabilityMeasure μ.1 := μ.2
  let := isProbabilityMeasure_sphUnif hn
  let F (q : Config (Site 0 0) n) := ⟪(q origin : Amb n), neighbours q⟫
  have hF : Continuous F :=
    (continuous_subtype_val.comp (continuous_apply origin)).inner neighbours_continuous
  let Q : Finset (Site 0 0) := {origin}
  have hInt := (Bg.CondLawFubini.proof n 0 0 hn β μ.1 Q ((dyadicGibbs hμ).2 Q)
    ℝ F (compact_integrable hF)).2
  let J (η : Config (Site 0 0) n) := ∫ q, F (glue Q q η) ∂condLaw β Q η
  change 0 < ∫ q, F q ∂μ.1
  rw [← hInt.2]
  have hb (η : Config (Site 0 0) n) : 0 ≤ J η ∧ (neighbours η ≠ 0 → 0 < J η) := by
    change 0 ≤ (∫ q, F (glue Q q η) ∂condLaw β Q η) ∧ _
    have he := origin_update hn (β := β) η
    dsimp only at he
    change J η = _ at he
    change 0 ≤ J η ∧ _
    rw [he]
    have hp : 0 < ∫ u : Sph n, Real.exp (β * ⟪(u : Amb n), neighbours η⟫) ∂sphUnif n :=
      integral_exp_pos (continuous_const.mul (continuous_subtype_val.inner continuous_const))
    exact ⟨mul_nonneg (inv_pos.mpr hp).le (spin_field_integral hn hβ _).1,
      fun hv => mul_pos (inv_pos.mpr hp) ((spin_field_integral hn hβ _).2 hv)⟩
  apply (integral_pos_iff_support_of_nonneg (fun η => (hb η).1) hInt.1).2
  have hv := (integral_pos_iff_support_of_nonneg (fun q => norm_nonneg (neighbours q))
    (compact_integrable neighbours_continuous.norm)).mp (neighbours_norm_integral_pos hμ)
  refine hv.trans_le (measure_mono fun q hq => ?_)
  exact ((hb q).2 (norm_ne_zero_iff.mp hq)).ne'

private theorem spin_field_integral_eq_four {n : ℕ} {hn : 0 < n} {β : ℝ}
    {μ : ProbabilityMeasure (Config (Site 0 0) n)} (hμ : IsDyadicPlaneLimit hn β μ) :
    (∫ q, ⟪(q origin : Amb n), neighbours q⟫ ∂μ.1) = 4 * axialCorr μ.1 1 := by
  let : IsProbabilityMeasure μ.1 := μ.2
  let f (x : Site 0 0) (q : Config (Site 0 0) n) := ⟪(q origin : Amb n), (q x : Amb n)⟫
  have hc (x : Site 0 0) : Continuous (f x) :=
    (continuous_subtype_val.comp (continuous_apply origin)).inner
      (continuous_subtype_val.comp (continuous_apply x))
  have hi (x : Site 0 0) : Integrable (f x) μ.1 := compact_integrable (hc x)
  have hsym (g : Bool × Bool × Bool) (x : Site 0 0) (hx : sqMap g east = x) :
      (∫ q, f x q ∂μ.1) = ∫ q, f east q ∂μ.1 := by
    let T (q : Config (Site 0 0) n) (y : Site 0 0) := q (0 + sqMap g y)
    have hp : MeasurePreserving T μ.1 μ.1 := DyadicPlaneSpatialSymmetry.proof n hn β μ hμ 0 g
    have hzero : sqMap g origin = origin := by
      rcases g with ⟨a, b, c⟩
      cases a <;> cases b <;> cases c <;> simp [sqMap, origin]
    calc
      (∫ q, f x q ∂μ.1) = ∫ q, f east (T q) ∂μ.1 := by simp [f, T, hzero, hx]
      _ = ∫ q, f east q ∂μ.1 := by
        rw [← integral_map hp.measurable.aemeasurable (hc east).aestronglyMeasurable, hp.map_eq]
  have hwest := hsym (false, true, false) west rfl
  have hnorth := hsym (true, false, false) north rfl
  have hsouth := hsym (true, false, true) south rfl
  simp only [neighbours, inner_add_right]
  change (∫ q, f east q + f west q + (f north q + f south q) ∂μ.1) = _
  rw [integral_add (f := fun q => f east q + f west q) (g := fun q => f north q + f south q)
    ((hi east).add (hi west)) ((hi north).add (hi south)),
    integral_add (hi east) (hi west), integral_add (hi north) (hi south), hwest, hnorth, hsouth]
  change _ = 4 * ∫ q, f east q ∂μ.1
  ring

end ReflectionNeighbour

theorem PlaneNeighbourCorrelation.proof : PlaneNeighbourCorrelation.Stmt := by
  intro n hn β hβ μ hμ
  have h := ReflectionNeighbour.origin_spin_field_pos hβ hμ
  rw [ReflectionNeighbour.spin_field_integral_eq_four hμ] at h
  linarith

end SigmaModel
