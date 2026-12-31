module

public import SigmaModel.Defs.FieldLimit.Drift
public import SigmaModel.Proofs.Spin.Divergence.SphereWeak
public import SigmaModel.Proofs.Tools.History.RotationDerivative
public import SigmaModel.Proofs.Loc.Far.ShiftedJet
public import SigmaModel.Proofs.Loc.History.Marginals

/-! The marginal score is the weak adjoint of the coarse rotation (L8036–L8051). -/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace SigmaModel.FieldDyadicDrift

open Bg

private theorem proj_tangent {n : ℕ} (q : Sph n) (v : Amb n) :
    inner ℝ (q : Amb n) (spinProj q v) = 0 := by
  simp [spinProj, inner_sub_right, real_inner_smul_right]

theorem rotation_projection {G : Type*} {n : ℕ} (q : Config G n) (u : G → Amb n) (x : G) :
    liftGenerator (pointRotation q u) x (q x) = spinProj (q x) (u x) := by
  have hc (a : RotPlane n) : pointRotation q u (x,a) =
      inner ℝ (planeGenerator a (q x)) (u x) := by
    unfold pointRotation planeGenerator
    rw [LocFreeMoment.spinGenerator_apply, inner_sub_left, real_inner_smul_left,
      real_inner_smul_left, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left,
      EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]
    simp
    ring
  unfold liftGenerator
  simp only [sum_apply, smul_apply, hc]
  exact (SphereCalculus.proof.{0} n (q x)).1 (u x)

private theorem projection_trace {G : Type} [Fintype G] [DecidableEq G] {n : ℕ}
    (u : G → Amb n) (p : G → Amb n) (x : G) :
    (∑ a : RotPlane n, rotDeriv x (planeGenerator a)
      (fun v => inner ℝ (planeGenerator a (v x)) (spinProj (v x) (u x))) p) =
      -((n : ℝ) - 1) * inner ℝ (p x) (u x) := by
  have hc (a : RotPlane n) : (fun v : G → Amb n =>
      inner ℝ (planeGenerator a (v x)) (spinProj (v x) (u x))) =
        fun v => inner ℝ (planeGenerator a (v x)) (u x) := by
    funext v
    have hz : inner ℝ (planeGenerator a (v x)) (v x) = 0 := by
      have h := Harmonics.plane_skew a (v x) (v x)
      have he := real_inner_comm (v x) (planeGenerator a (v x))
      linarith
    simp [spinProj, inner_sub_right, real_inner_smul_right, hz]
  simp_rw [hc]
  have hder (a : RotPlane n) :
      rotDeriv x (planeGenerator a) (fun v : G → Amb n =>
        inner ℝ (planeGenerator a (v x)) (u x)) p =
        inner ℝ (planeGenerator a (planeGenerator a (p x))) (u x) := by
    let L : (G → Amb n) →L[ℝ] ℝ := ((innerSL ℝ (u x)).comp (planeGenerator a)).comp
      (ContinuousLinearMap.proj x)
    have h : (fun v : G → Amb n => inner ℝ (planeGenerator a (v x)) (u x)) = L := by
      funext v
      simp [L, real_inner_comm]
    rw [h, rotDeriv, L.fderiv]
    simp [L, siteGenerator, real_inner_comm]
  simp_rw [hder]
  rw [← sum_inner, Harmonics.sum_plane_squares, real_inner_smul_left]

/-- Smooth spherical linear tests have the elementary radial and tangential score. -/
theorem linear_weak_score {G : Type} [Fintype G] [DecidableEq G] {n : ℕ}
    (D : (G → Amb n) → ℝ) (hD : ContDiff ℝ 1 D) (u : G → Amb n) :
    let μ := (productUnif G n).withDensity (fun q => ENNReal.ofReal
      (Real.exp (-D (ambientConfig q))))
    SpinWeakDivergence μ (fun q x => spinProj (q x) (u x))
      (fun q => (∑ x, ((n : ℝ) - 1) * inner ℝ (q x : Amb n) (u x)) +
        fderiv ℝ D (ambientConfig q) (fun x => spinProj (q x) (u x))) := by
  have hs : ContDiff ℝ 1 (fun p : G → Amb n => fun x => spinProj (p x) (u x)) := by
    apply contDiff_pi.mpr
    intro x
    unfold spinProj
    exact contDiff_const.sub (((contDiff_apply ℝ (Amb n) x).inner ℝ contDiff_const).smul
      (contDiff_apply ℝ (Amb n) x))
  have h := SpinDivergence.sphere_weak_divergence_trace D hD _ hs
    (fun q x => proj_tangent (q x) (u x))
  simpa only [projection_trace, neg_mul, Finset.sum_neg_distrib, sub_neg_eq_add,
    add_comm, ambientConfig] using h

open Classical in
theorem fieldScore_component {X : TorusChain} {n k : ℕ} (g : ℕ → StepGrid)
    (b : ℕ → ℝ) (β : ℝ) (D : (X.Grp k → Amb n) → ℝ) (hD : ContDiff ℝ 1 D)
    (hA : ∀ q : Config (X.Grp k) n, X.locAction g b β k q = D (ambientConfig q))
    (q : Config (X.Grp k) n) (x : X.Grp k) (i : Fin n) :
    X.fieldScore g b β k x q i = ((n : ℝ) - 1) * (q x : Amb n) i +
      fderiv ℝ D (ambientConfig q) (Pi.single x (spinProj (q x) (EuclideanSpace.single i 1))) := by
  classical
  let e : Amb n := EuclideanSpace.single i 1
  let A := spinGenerator (q x) e
  have he : A (q x) = spinProj (q x) e := by
    simp [A, LocFreeMoment.spinGenerator_apply, spinProj, real_inner_comm e (q x : Amb n)]
  change _ + locWordDeriv [(x,A)] (X.locAction g b β k) q = _
  rw [funext hA, Tools.locWordDeriv_singleton_eq_rotDeriv x A
    (LocFreeMoment.spinGenerator_skew _ _) (hD.differentiable one_ne_zero)]
  congr 1
  unfold rotDeriv siteGenerator
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.single_apply, ambientConfig, he]
  congr 1

theorem marginal_score {X : TorusChain} {n k : ℕ} (hn : 3 ≤ n) (g : ℕ → StepGrid)
    (b : ℕ → ℝ) (β : ℝ) (Ag : ℕ → ℝ) (hc : X.IsCompatible g k)
    (hs : ∀ j < k, (g j).IsRegular Ag ∧ 0 < b j) (w : X.Grp k → ℝ) (i : Fin n) :
    Continuous (fun q : Config (X.Grp k) n => ∑ x, w x * X.fieldScore g b β k x q i) ∧
    SpinWeakDivergence (X.locMarginal g b β k)
      (fun q x => liftGenerator (pointRotation q (fun y => w y •
        EuclideanSpace.single i 1)) x (q x))
      (fun q => ∑ x, w x * X.fieldScore g b β k x q i) := by
  classical
  obtain ⟨D,hD,hA⟩ := LocFar.actionExtension hn X g b β Ag k hs
  have hD₁ : ContDiff ℝ 1 D := hD.of_le (by simp)
  have hpos := (LocHistoryMarginals.proof n hn g Ag b β k X hc hs).2 (Fin.last k)
  have hμ : X.locMarginal (n := n) g b β k =
      (productUnif (X.Grp k) n).withDensity (fun q => ENNReal.ofReal
        (Real.exp (-D (ambientConfig q)))) := by
    unfold TorusChain.locMarginal
    congr 1
    funext q
    rw [← hA q, TorusChain.locAction, neg_neg,
      Real.exp_log (show 0 < X.locDensity g b β k q from hpos.2.1 q)]
  let e : Amb n := EuclideanSpace.single i 1
  have heq (q : Config (X.Grp k) n) :
      (∑ x, w x * X.fieldScore g b β k x q i) =
        (∑ x, ((n : ℝ) - 1) * inner ℝ (q x : Amb n) (w x • e)) +
          fderiv ℝ D (ambientConfig q) (fun x => spinProj (q x) (w x • e)) := by
    simp_rw [fieldScore_component g b β D hD₁ hA, mul_add, Finset.sum_add_distrib]
    congr 1
    · apply Finset.sum_congr rfl
      intro x _
      simp [e, real_inner_smul_right, EuclideanSpace.inner_single_right]
      ring
    · have hh : (fun x => spinProj (q x) (w x • e)) =
          ∑ x, w x • Pi.single x (spinProj (q x) e) := by
        funext x
        simp [spinProj, Finset.sum_apply, Pi.single_apply, real_inner_smul_right,
          smul_sub, smul_smul]
      rw [hh, map_sum]
      simp only [map_smul, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro x _
      congr 2

  refine ⟨?_, ?_⟩
  · simp_rw [heq]
    have hq : Continuous (ambientConfig : Config (X.Grp k) n → X.Grp k → Amb n) :=
      LocFreeMoment.continuous_ambientConfig
    apply Continuous.add
    · apply continuous_finsetSum
      intro x _
      exact continuous_const.mul ((continuous_subtype_val.comp (continuous_apply x)).inner
        continuous_const)
    · apply ((hD₁.continuous_fderiv one_ne_zero).comp hq).clm_apply
      apply continuous_pi
      intro x
      unfold spinProj
      have hx : Continuous (fun q : Config (X.Grp k) n => (q x : Amb n)) :=
        continuous_subtype_val.comp (continuous_apply x)
      exact continuous_const.sub
        ((Continuous.inner (𝕜 := ℝ) hx (continuous_const (y := w x • e))).smul hx)
  · simp_rw [rotation_projection, heq, hμ]
    exact linear_weak_score D hD₁ (fun x => w x • e)

theorem coarse_score_sum {X : TorusChain} {k : ℕ} (o : Lattice)
    (w : Lattice →₀ ℝ) (S : X.Grp k → ℝ) :
    (∑ x, X.fieldCoarseWeight k o w x * S x) =
      ∑ z ∈ w.support, w z * S ((X.per k).proj (o + z)) := by
  classical
  let f := fun z => (X.per k).proj (o + z)
  let F := fun z => w z * S (f z)
  have hs : Summable F := summable_of_ne_finset_zero (s := w.support)
    (fun z hz => by simp [F, Finsupp.notMem_support_iff.mp hz])
  have h := (hs.hasSum.tsum_fiberwise f).tsum_eq
  rw [tsum_fintype, tsum_eq_sum (s := w.support)
    (fun z hz => by simp [F, Finsupp.notMem_support_iff.mp hz])] at h
  refine Eq.trans ?_ h
  apply Finset.sum_congr rfl
  intro x _
  unfold TorusChain.fieldCoarseWeight
  rw [← tsum_mul_right]
  apply tsum_congr
  intro z
  change w z * S x = w z * S (f z)
  rw [show f z = x from z.property]

theorem fieldScore_continuous {X : TorusChain} {n k : ℕ} (hn : 3 ≤ n)
    (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ) (Ag : ℕ → ℝ) (hc : X.IsCompatible g k)
    (hs : ∀ j < k, (g j).IsRegular Ag ∧ 0 < b j) (x : X.Grp k) :
    Continuous (X.fieldScore (n := n) g b β k x) := by
  classical
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  have h := (marginal_score hn g b β Ag hc hs (Pi.single x 1) i).1
  change Continuous (fun q : Config (X.Grp k) n => X.fieldScore g b β k x q i)
  simpa [Pi.single_apply] using h

end SigmaModel.FieldDyadicDrift

