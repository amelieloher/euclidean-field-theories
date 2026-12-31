module

public import SigmaModel.Proofs.Prob.Substitution.Local
public import SigmaModel.Proofs.Prob.Jacobian.Measurable
public import SigmaModel.Proofs.Prob.Jacobian.Positive

/-! Global product-sphere substitution (P2:L1839–1845). -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace SigmaModel

universe u v

namespace ProbSubstitution

private theorem continuous_spinMap {I : Type*} [Fintype I] {n : ℕ}
    {S : Config I n → Config I n} {G : (I → Amb n) → I → Amb n}
    (hG : ∀ q, ContDiffAt ℝ 1 G (Bg.ambientConfig q))
    (hS : ∀ q, G (Bg.ambientConfig q) = Bg.ambientConfig (S q)) :
    Continuous S := by
  have hA : Continuous (Bg.ambientConfig : Config I n → I → Amb n) := by
    apply continuous_pi
    intro i
    exact continuous_subtype_val.comp (continuous_apply i)
  have h : Continuous (G ∘ Bg.ambientConfig : Config I n → I → Amb n) :=
    continuous_iff_continuousAt.mpr fun q =>
      (hG q).continuousAt.comp hA.continuousAt
  apply continuous_pi
  intro i
  apply Continuous.subtype_mk
  have he : (fun q : Config I n => (S q i : Amb n)) =
      (fun q => (G (Bg.ambientConfig q)) i) := by
    funext q
    exact (congrFun (hS q) i).symm
  rw [he]
  exact (continuous_apply i).comp h

private def hemisphere {I : Type*} {n : ℕ} (a : Config I n) : Set (Config I n) :=
  {q | ∀ i, 0 < inner ℝ (a i : Amb n) (q i : Amb n)}

private theorem isOpen_hemisphere {I : Type*} [Fintype I] {n : ℕ} (a : Config I n) :
    IsOpen (hemisphere a) := by
  classical
  have he : hemisphere a =
      ⋂ i : I, {q : Config I n | 0 < inner ℝ (a i : Amb n) (q i : Amb n)} := by
    ext q
    simp [hemisphere]
  rw [he]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt continuous_const
      (continuous_const.inner (continuous_subtype_val.comp (continuous_apply i)))

private theorem mem_hemisphere_self {I : Type*} {n : ℕ} (a : Config I n) :
    a ∈ hemisphere a := by
  intro i
  rw [real_inner_self_eq_norm_sq]
  have h : ‖(a i : Amb n)‖ = 1 := by simp
  rw [h]
  positivity

private theorem glue_charts (hc : ProbSphereChartSubstitution.Stmt.{u})
    {I : Type u} [Fintype I] {n : ℕ} (hn : 2 ≤ n)
    (T S : Config I n → Config I n) (F G : (I → Amb n) → I → Amb n)
    (hd : ∀ q, ContDiffAt ℝ 1 F (Bg.ambientConfig q) ∧
      ContDiffAt ℝ 1 G (Bg.ambientConfig q))
    (hmT : Measurable T) (hmS : Measurable S)
    (ha : ∀ q, F (Bg.ambientConfig q) = Bg.ambientConfig (T q) ∧
      G (Bg.ambientConfig q) = Bg.ambientConfig (S q))
    (hl : Function.LeftInverse S T) (hr : Function.RightInverse S T) :
    (productUnif I n).map T = (productUnif I n).withDensity
      (fun q => ENNReal.ofReal (probSphereJacobian S G q)) := by
  classical
  let U (b : Config I n) := hemisphere b ∩ S ⁻¹' hemisphere (S b)
  have hs := continuous_spinMap (fun q => (hd q).2) (fun q => (ha q).2)
  have ho (b : Config I n) : IsOpen (U b) :=
    (isOpen_hemisphere b).inter ((isOpen_hemisphere (S b)).preimage hs)
  have hcover : (Set.univ : Set (Config I n)) ⊆ ⋃ b, U b := by
    intro b _
    exact mem_iUnion.mpr ⟨b, mem_hemisphere_self b, mem_hemisphere_self (S b)⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U ho hcover
  have hu : ⋃ b ∈ t, U b = univ := eq_univ_of_univ_subset ht
  have hlocal (b : Config I n) :
      ((productUnif I n).map T).restrict (U b) =
      ((productUnif I n).withDensity
        (fun q => ENNReal.ofReal (probSphereJacobian S G q))).restrict (U b) := by
    rw [Measure.restrict_map hmT (ho b).measurableSet,
      restrict_withDensity (ho b).measurableSet]
    have he : T ⁻¹' U b = hemisphere (S b) ∩ T ⁻¹' hemisphere b := by
      ext q
      simp [U, hl q, and_comm]
    rw [he]
    exact hc I n hn T S F G hd hmT hmS ha hl hr (S b) b
  have he : ((productUnif I n).map T).restrict (⋃ b ∈ t, U b) =
      ((productUnif I n).withDensity
        (fun q => ENNReal.ofReal (probSphereJacobian S G q))).restrict (⋃ b ∈ t, U b) :=
    Measure.restrict_biUnion_finset_congr.mpr (fun b _ => hlocal b)
  simpa only [hu, Measure.restrict_univ] using he

end ProbSubstitution

private theorem substitution (hm : ProbSphereJacobianMeasurable.Stmt.{u,v})
    (hp : ProbSphereJacobianPositive.Stmt.{u})
    (hc : ProbSphereChartSubstitution.Stmt.{u}) : ProbSphereSubstitution.Stmt.{u,v} := by
  intro I A _ _ n hn T S F G hT hS _ hG hd ha hi
  refine ⟨hm I A n S G hS hG (fun a q => (hd a q).2), ?_, ?_⟩
  · intro a q
    exact (hp I n hn (T a) (S a) (F a) (G a) (hd a) (ha a)
      (hi a).1 (hi a).2 q).2
  · intro a
    exact ProbSubstitution.glue_charts hc hn (T a) (S a) (F a) (G a)
      (hd a) (hT.comp measurable_prodMk_left) (hS.comp measurable_prodMk_left)
      (ha a) (hi a).1 (hi a).2

theorem ProbSphereSubstitution.proof : ProbSphereSubstitution.Stmt :=
  substitution ProbSphereJacobianMeasurable.proof ProbSphereJacobianPositive.proof
    ProbSphereChartSubstitution.proof

end SigmaModel
