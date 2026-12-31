module

public import SigmaModel.Proofs.Euclid.Flow.FlowPath
public import SigmaModel.Proofs.Euclid.Flow.Jacobian
public import SigmaModel.Proofs.Euclid.Noise.Moments
public import SigmaModel.Proofs.Euclid.VectorHeat.PathSource
public import SigmaModel.Proofs.Euclid.VectorHeat.AffineAverage
public import SigmaModel.Proofs.Euclid.VectorHeat.FiniteResponse
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-!
# Spatial derivatives of the vector heat operator
EuclidVectorHeatEquation, P2:L2581–2584, L2616, L2635.
The finite-horizon flow is smooth in its continuous forcing path. Averaging its
directional derivative times the source gives the spatial jets of vector heat
as continuous time paths, with uniform polynomial growth.
-/

public section

open MeasureTheory Finset Set
open scoped ENNReal NNReal Topology

namespace SigmaModel.EuclidVectorHeatTools

noncomputable section

open EuclidFlowTools

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
variable {γ b : ℝ} {N : EuclidNoise ι d} {X : EuclidFlow N} {W : EuclidCoords ι d → ℝ}

/-- The vector semigroup on a bounded time interval is obtained by evaluating
a smooth map into the space of continuous paths. -/
theorem vector_heat_path_jets (hb : 0 < b) (hN : N.IsBrownian b)
    (hW : EuclidPotential W γ) (hX : X.IsSolution N W)
    {f : EuclidCoords ι d → EuclidCoords ι d}
    (hf : ∀ e, Bg.HasPolynomialJets (fun z => f z e)) (R : ℝ) (hR : 0 ≤ R) :
    letI := N.space
    ∀ G : EuclidPropagator (N.Ω × EuclidCoords ι d) ι d,
      G.IsSolution W (fun p => X p.1 p.2) →
      ∀ c, ∃ V : EuclidCoords ι d → C(Set.Icc 0 R, ℝ),
        ContDiff ℝ (⊤ : ℕ∞) V ∧
        (∀ r : ℕ, ∃ C : ℝ, ∃ k : ℕ, 0 ≤ C ∧
          ∀ z, ‖iteratedFDeriv ℝ r V z‖ ≤ C*(1+‖z‖)^k) ∧
        ∀ z (t : Set.Icc 0 R), V z t = euclidVectorHeat N X G f t z c := by
  let _ := N.space
  have : IsProbabilityMeasure N.law := hN.1
  intro G hG c
  obtain ⟨S,hrep,hSs,hSj⟩ := flowPath_representation hN hW hX hR
  obtain ⟨m,hm,hmp,hmb⟩ := EuclidNoiseMoments.proof d b N hb hN R hR
  have hm0 (ξ : N.Ω) : 0 ≤ m ξ :=
    (norm_nonneg (N.path ξ 0)).trans (hmb ξ 0 ⟨le_rfl,hR⟩)
  let L : EuclidCoords ι d →L[ℝ] C(Set.Icc 0 R, EuclidCoords ι d) := constPathCLM
  let a := noisePath (T := R) hN
  let H := pathSource S (L (Pi.single c 1)) f hf
  have hH := pathSource_jets S (L (Pi.single c 1)) f hf hSs hSj
  have ha : Measurable a := ContinuousMap.measurable_iff_eval.mpr fun t => by
    simp only [a, noisePath_apply]
    exact hN.2.1.comp (measurable_id.prodMk (measurable_const (a := (t : ℝ))))
  have hab (ξ : N.Ω) : ‖a ξ‖ ≤ m ξ :=
    (ContinuousMap.norm_le _ (hm0 ξ)).mpr fun t => by
      rw [show a ξ t = N.path ξ t from noisePath_apply hN ξ t]
      exact hmb ξ t t.2
  have hA (z : EuclidCoords ι d) :
      AEStronglyMeasurable (fun ξ => H (L z + a ξ)) N.law := by
    have hma : Measurable (fun ξ => L z + a ξ) :=
      ContinuousMap.measurable_iff_eval.mpr fun t => by
        exact measurable_const.add ((ContinuousMap.measurable_iff_eval.mp ha) t)
    exact hH.1.continuous.comp_aestronglyMeasurable hma.aestronglyMeasurable
  have hmp' (k : ℕ) : MemLp m (k : ℝ≥0∞) N.law := by
    simpa using hmp (k : ℝ≥0)
  obtain ⟨hi,hs,hj⟩ := affine_average_jets H L a hH.1 hH.2 hA m hm0 hab hmp'
  refine ⟨fun z => ∫ ξ, H (L z + a ξ) ∂N.law, hs, hj, ?_⟩
  intro z t
  change (ContinuousMap.evalCLM ℝ t) (∫ ξ, H (L z + a ξ) ∂N.law) = _
  rw [← ContinuousLinearMap.integral_comp_comm _ (hi z)]
  unfold euclidVectorHeat
  apply integral_congr_ae
  filter_upwards with ξ
  rw [ContinuousMap.evalCLM_apply, pathSource_apply]
  have hval : S (L z + a ξ) t = X ξ z t := by
    rw [← hrep ξ z, flowPath_apply]
  rw [hval]
  apply sum_congr rfl
  intro e _
  congr 1
  let Q : C(Set.Icc 0 R, EuclidCoords ι d) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : EuclidCoord ι d => ℝ) e).comp
      (ContinuousMap.evalCLM ℝ t)
  have hfa : HasFDerivAt (fun u => L u + a ξ) L z := L.hasFDerivAt.add_const _
  have hd : HasFDerivAt (fun u => X ξ u t e)
      (Q.comp ((fderiv ℝ S (L z + a ξ)).comp L)) z := by
    have hd := Q.hasFDerivAt.comp z
      (((hSs.differentiable (by simp)) _).hasFDerivAt.comp z hfa)
    convert hd using 1
    funext u
    change X ξ u t e = S (L u + a ξ) t e
    rw [← hrep ξ u, flowPath_apply]
  have hJ := EuclidFlowJacobian.proof d γ b W N X hb hN hW hX G hG ξ z t e c t.2.1
  rw [Bg.coordDeriv, hd.fderiv] at hJ
  exact hJ

omit [DecidableEq ι] in
private theorem eval_jet_bound {R : ℝ} {V : EuclidCoords ι d → C(Set.Icc 0 R, ℝ)}
    (hs : ContDiff ℝ (⊤ : ℕ∞) V) {C : ℝ} {k r : ℕ}
    (h : ∀ z, ‖iteratedFDeriv ℝ r V z‖ ≤ C*(1+‖z‖)^k)
    (z : EuclidCoords ι d) (t : Set.Icc 0 R) :
    ‖iteratedFDeriv ℝ r (fun u => V u t) z‖ ≤ C*(1+‖z‖)^k := by
  let L : C(Set.Icc 0 R, ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ t
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun p => by simpa [L] using ContinuousMap.norm_coe_le_norm p t)
  exact (L.norm_iteratedFDeriv_comp_left hs.contDiffAt (by simp)).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hL).trans (h z))

private theorem eval_coordDeriv {R : ℝ} {V : EuclidCoords ι d → C(Set.Icc 0 R, ℝ)}
    (hs : Differentiable ℝ V) (z : EuclidCoords ι d) (e : EuclidCoord ι d)
    (t : Set.Icc 0 R) :
    Bg.coordDeriv e (fun u => V u t) z = (fderiv ℝ V z (Pi.single e 1)) t := by
  unfold Bg.coordDeriv
  let L : C(Set.Icc 0 R, ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ t
  rw [show (fun u => V u t) = L ∘ V from rfl, fderiv_comp z L.differentiableAt (hs z)]
  rw [L.fderiv]
  rfl

/-- Vector heat has smooth polynomial jets, uniformly on bounded time intervals.
The generator applied to vector heat is continuous on each of those intervals. -/
theorem vector_heat_regular (hb : 0 < b) (hN : N.IsBrownian b)
    (hW : EuclidPotential W γ) (hX : X.IsSolution N W)
    {f : EuclidCoords ι d → EuclidCoords ι d}
    (hf : ∀ e, Bg.HasPolynomialJets (fun z => f z e)) :
    letI := N.space
    ∀ G : EuclidPropagator (N.Ω × EuclidCoords ι d) ι d,
      G.IsSolution W (fun p => X p.1 p.2) →
      let T := euclidVectorHeat N X G f
      (∀ t, 0 ≤ t → ∀ c, Bg.HasPolynomialJets (fun z => T t z c)) ∧
        (∀ r : ℕ, ∀ R : ℝ, 0 ≤ R → ∃ C : ℝ, ∃ k : ℕ, 0 ≤ C ∧
          ∀ z t c, t ∈ Set.Icc 0 R →
            ‖iteratedFDeriv ℝ r (fun u => T t u c) z‖ ≤ C*(1+‖z‖)^k) ∧
        ∀ R : ℝ, 0 ≤ R → ∀ z c,
          ContinuousOn (fun t => vectorAction b W (T t) z c) (Set.Icc 0 R) ∧
          ContinuousOn (fun t => T t z c) (Set.Icc 0 R) := by
  let _ := N.space
  intro G hG
  dsimp only
  let T := euclidVectorHeat N X G f
  refine ⟨?_, ?_, ?_⟩
  · intro t ht c
    obtain ⟨V,hs,hj,he⟩ := vector_heat_path_jets hb hN hW hX hf t ht G hG c
    let s : Set.Icc (0 : ℝ) t := ⟨t,ht,le_rfl⟩
    have hEq : (fun z => T t z c) = (fun z => V z s) := funext fun z => (he z s).symm
    rw [hEq]
    exact ⟨(ContinuousMap.evalCLM ℝ s : C(Set.Icc 0 t, ℝ) →L[ℝ] ℝ).contDiff.comp hs,
      fun r => by
      obtain ⟨C,k,hC,hb⟩ := hj r
      exact ⟨C,k,hC,fun z => eval_jet_bound hs hb z s⟩⟩
  · intro r R hR
    choose V hs hj he using vector_heat_path_jets hb hN hW hX hf R hR G hG
    choose C k hC hCb using fun c => hj c r
    refine ⟨∑ c, C c, ∑ c, k c, sum_nonneg (fun c _ => hC c), fun z t c ht => ?_⟩
    let s : Set.Icc (0 : ℝ) R := ⟨t,ht⟩
    rw [show (fun u => T t u c) = fun u => V c u s from funext fun u => (he c u s).symm]
    refine (eval_jet_bound (hs c) (hCb c) z s).trans (mul_le_mul ?_ ?_ (by positivity)
      (sum_nonneg fun c _ => hC c))
    · exact single_le_sum (fun c _ => hC c) (mem_univ c)
    · exact pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg z))
        (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ c))
  · intro R hR z c
    choose V hs hj he using vector_heat_path_jets hb hN hW hX hf R hR G hG
    have h0 (e : EuclidCoord ι d) :
        Continuous (fun t : Set.Icc 0 R => T t z e) := by
      rw [show (fun t : Set.Icc (0 : ℝ) R => T t z e) = V e z from
        funext fun t => (he e z t).symm]
      exact (V e z).continuous
    have h1 (e : EuclidCoord ι d) :
        Continuous (fun t : Set.Icc 0 R => Bg.coordDeriv e (fun u => T t u c) z) := by
      have h (t : Set.Icc 0 R) : Bg.coordDeriv e (fun u => T t u c) z =
          (fderiv ℝ (V c) z (Pi.single e 1)) t := by
        rw [show (fun u => T t u c) = fun u => V c u t from funext fun u => (he c u t).symm]
        exact eval_coordDeriv ((hs c).differentiable (by simp)) z e t
      simp_rw [h]
      exact (fderiv ℝ (V c) z (Pi.single e 1)).continuous
    have h2 (e : EuclidCoord ι d) :
        Continuous (fun t : Set.Icc 0 R =>
          Bg.coordDeriv e (Bg.coordDeriv e (fun u => T t u c)) z) := by
      let D u := fderiv ℝ (V c) u (Pi.single e 1)
      have h (t : Set.Icc 0 R) : Bg.coordDeriv e (Bg.coordDeriv e (fun u => T t u c)) z =
          (fderiv ℝ D z (Pi.single e 1)) t := by
        rw [show (fun u => T t u c) = fun u => V c u t from funext fun u => (he c u t).symm]
        rw [show Bg.coordDeriv e (fun u => V c u t) = fun u => D u t from
          funext fun u => eval_coordDeriv ((hs c).differentiable (by simp)) u e t]
        have hd : ContDiff ℝ (⊤ : ℕ∞) D :=
          ((hs c).fderiv_right (by simp)).clm_apply contDiff_const
        exact eval_coordDeriv (hd.differentiable (by simp)) z e t
      simp_rw [h]
      exact (fderiv ℝ D z (Pi.single e 1)).continuous
    rw [continuousOn_iff_continuous_domRestrict, continuousOn_iff_continuous_domRestrict]
    refine ⟨?_,h0 c⟩
    change Continuous (fun t : Set.Icc 0 R => vectorAction b W (T t) z c)
    unfold vectorAction euclidGenerator euclidGrad
    exact (continuous_finsetSum _ fun e _ => (continuous_const.mul (h1 e)).sub
      (continuous_const.mul (h2 e))).add
      (continuous_finsetSum _ fun e _ => continuous_const.mul (h0 e))

end
end SigmaModel.EuclidVectorHeatTools
