module

public import SigmaModel.Proofs.Screen.GridRotation.Energy
public import SigmaModel.Proofs.Screen.GridRotation.Planes
public import SigmaModel.Proofs.Screen.GridRotation.Integral
public import SigmaModel.Proofs.Cluster.Grid.Marginal
public import SigmaModel.Proofs.Bg.Sphere.Group.Uniform
public import SigmaModel.Proofs.Bg.Laws.Kernel.Continuous
public import SigmaModel.Proofs.Bg.Laws.Tower.Fubini
public import SigmaModel.Proofs.Bg.Sphere.Rotations.Flow

/-! Smooth marginal density and projected derivative, L6096 and L6114. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.ScreenGridRotation

open Bg FormCalc

noncomputable section

variable {n t w : ℕ}

def merge (X G : Finset (Site t w)) (u : G → Amb n)
    (v : (X \ G : Finset (Site t w)) → Amb n) : X → Amb n :=
  fun x => if hx : (x : Site t w) ∈ G then u ⟨x, hx⟩
    else v ⟨x, Finset.mem_sdiff.mpr ⟨x.property, hx⟩⟩

theorem merge_smooth (X G : Finset (Site t w)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : (G → Amb n) × ((X \ G : Finset _) → Amb n) =>
      merge X G p.1 p.2) := by
  apply contDiff_pi.mpr
  intro x
  by_cases hx : (x : Site t w) ∈ G
  · simpa [merge, hx, Function.comp_def] using (contDiff_apply ℝ (Amb n) ⟨x, hx⟩).comp
      (contDiff_fst : ContDiff ℝ (⊤ : ℕ∞) (Prod.fst :
        (G → Amb n) × ((X \ G : Finset _) → Amb n) → (G → Amb n)))
  · simpa [merge, hx, Function.comp_def] using
      (contDiff_apply ℝ (Amb n) (⟨x, Finset.mem_sdiff.mpr ⟨x.property, hx⟩⟩ :
        (X \ G : Finset _))).comp
      (contDiff_snd : ContDiff ℝ (⊤ : ℕ∞) (Prod.snd :
        (G → Amb n) × ((X \ G : Finset _) → Amb n) → ((X \ G : Finset _) → Amb n)))

theorem merge_glue (X G : Finset (Site t w))
    (η : Config (Site t w) n) (σ : Config G n) (q : Config (X \ G : Finset _) n) :
    merge X G (ambientConfig σ) (ambientConfig q) =
      ambient (X.restrict (glue (X \ G) q (glue G σ η))) := by
  funext x
  by_cases hx : (x : Site t w) ∈ G
  · simp [merge, hx, ambientConfig, ambient, glue]
  · simp [merge, hx, x.property, ambientConfig, ambient, glue]

theorem continuous_ambient {ι : Type*} [Fintype ι] :
    Continuous (ambientConfig (ι := ι) (n := n)) :=
  continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)

def potential (β : ℝ) (X : Finset (Site t w)) (g u : X → Amb n) : ℝ :=
    pairPotential β (bondCount (Subtype.val : X → Site t w)) g u

theorem potential_smooth (β : ℝ) (X : Finset (Site t w)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : (X → Amb n) × (X → Amb n) =>
      potential β X p.1 p.2) := by
  unfold potential pairPotential
  have hg (x : X) := (contDiff_apply ℝ (Amb n) x).comp
    (contDiff_fst : ContDiff ℝ (⊤ : ℕ∞) (Prod.fst : (X → Amb n) × (X → Amb n) → _))
  have hu (x : X) := (contDiff_apply ℝ (Amb n) x).comp
    (contDiff_snd : ContDiff ℝ (⊤ : ℕ∞) (Prod.snd : (X → Amb n) × (X → Amb n) → _))
  exact (contDiff_const.mul (((ContDiff.sum fun x _ => ContDiff.sum fun y _ =>
    contDiff_const.mul ((hu x).inner ℝ (hu y))).div_const 2).add
      (ContDiff.sum fun x _ => (hg x).inner ℝ (hu x)))).neg

/-- The exterior field is a continuous function of the boundary spins, including on the plane. -/
theorem continuous_exteriorField (X : Finset (Site t w)) :
    Continuous (exteriorField (n := n) X) := by
  apply continuous_pi
  intro x
  unfold exteriorField
  apply continuous_finsetSum
  intro i _
  apply Continuous.add
  · split_ifs
    · exact continuous_const
    · exact continuous_subtype_val.comp (continuous_apply _)
  · split_ifs
    · exact continuous_const
    · exact continuous_subtype_val.comp (continuous_apply _)

theorem exteriorField_glue {X G : Finset (Site t w)} (hG : G ⊆ X)
    (η : Config (Site t w) n) (σ : Config G n) :
    exteriorField X (glue G σ η) = exteriorField X η := by
  funext x
  unfold exteriorField
  apply Finset.sum_congr rfl
  intro i _
  by_cases hp : (x : Site t w) + step t w i ∈ X <;>
    by_cases hm : (x : Site t w) - step t w i ∈ X <;>
    simp [hp, hm, glue, show ∀ z ∉ X, z ∉ G from fun z hz hg => hz (hG hg)]

theorem glue_restrict_merge {X G : Finset (Site t w)} (hG : G ⊆ X)
    (η : Config (Site t w) n) (σ : Config G n) (q : Config (X \ G : Finset _) n) :
    glue X (X.restrict (glue (X \ G) q (glue G σ η))) η =
      glue (X \ G) q (glue G σ η) := by
  funext x
  by_cases hx : x ∈ X
  · simp [glue, hx]
  · simp [glue, hx, show x ∉ G from fun h => hx (hG h)]

def numerator (β : ℝ) (X G : Finset (Site t w)) (g : X → Amb n) (u : G → Amb n) : ℝ :=
  ∫ q : Config (X \ G : Finset _) n,
    Real.exp (-potential β X g (merge X G u (ambientConfig q)))
      ∂productUnif (X \ G : Finset _) n

def denominator (β : ℝ) (X : Finset (Site t w)) (g : X → Amb n) : ℝ :=
  ∫ q : Config X n, Real.exp (-potential β X g (ambientConfig q)) ∂productUnif X n

theorem numerator_smooth (hn : 0 < n) (β : ℝ) (X G : Finset (Site t w)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : (X → Amb n) × (G → Amb n) =>
      numerator β X G p.1 p.2) := by
  let := isProbabilityMeasure_sphUnif hn
  let : IsProbabilityMeasure (productUnif (X \ G : Finset _) n) := by
    unfold productUnif; infer_instance
  let E := (X → Amb n) × (G → Amb n)
  let D := (X \ G : Finset _) → Amb n
  have h : ContDiff ℝ (⊤ : ℕ∞) (fun p : E × D =>
      Real.exp (-potential β X p.1.1 (merge X G p.1.2 p.2))) :=
    ((potential_smooth (n := n) β X).comp ((contDiff_fst.comp contDiff_fst).prodMk
      ((merge_smooth (n := n) X G).comp
        ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)))).neg.exp
  exact (LocDerivative.compact_integral _ h continuous_ambient).1

theorem denominator_smooth (hn : 0 < n) (β : ℝ) (X : Finset (Site t w)) :
    ContDiff ℝ (⊤ : ℕ∞) (denominator (n := n) β X) := by
  let := isProbabilityMeasure_sphUnif hn
  let : IsProbabilityMeasure (productUnif X n) := by unfold productUnif; infer_instance
  exact (LocDerivative.compact_integral _ (potential_smooth (n := n) β X).neg.exp
    continuous_ambient).1

theorem numerator_pos (hn : 0 < n) (β : ℝ) (X G : Finset (Site t w))
    (g : X → Amb n) (u : G → Amb n) : 0 < numerator β X G g u := by
  let := isProbabilityMeasure_sphUnif hn
  let : IsProbabilityMeasure (productUnif (X \ G : Finset _) n) := by
    unfold productUnif; infer_instance
  apply integral_exp_pos
  have ha : Continuous (ambientConfig (ι := (X \ G : Finset _)) (n := n)) :=
    continuous_ambient
  have hm : Continuous (fun q : Config (X \ G : Finset _) n =>
      merge X G u (ambientConfig q)) :=
    (merge_smooth (n := n) X G).continuous.comp (continuous_const.prodMk ha)
  have h : Continuous (fun q : Config (X \ G : Finset _) n =>
      potential β X g (merge X G u (ambientConfig q))) :=
    (Tools.pairPotential_contDiff β (bondCount (Subtype.val : X → Site t w)) g).continuous.comp hm
  exact (Real.continuous_exp.comp h.neg).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem denominator_pos (hn : 0 < n) (β : ℝ) (X : Finset (Site t w))
    (g : X → Amb n) : 0 < denominator β X g := by
  let := isProbabilityMeasure_sphUnif hn
  let : IsProbabilityMeasure (productUnif X n) := by unfold productUnif; infer_instance
  apply integral_exp_pos
  have ha : Continuous (ambientConfig (ι := X) (n := n)) := continuous_ambient
  have h : Continuous (fun q : Config X n => potential β X g (ambientConfig q)) :=
    (Tools.pairPotential_contDiff β (bondCount (Subtype.val : X → Site t w)) g).continuous.comp ha
  exact (Real.continuous_exp.comp h.neg).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- An ambient extension of the grid density, positive even away from the spheres. -/
def density (β : ℝ) (X G : Finset (Site t w)) (g : X → Amb n) (u : G → Amb n) : ℝ :=
  numerator β X G g u / denominator β X g

theorem density_pos (hn : 0 < n) (β : ℝ) (X G : Finset (Site t w))
    (g : X → Amb n) (u : G → Amb n) :
    0 < density β X G g u :=
  div_pos (numerator_pos hn β X G g u) (denominator_pos hn β X g)

theorem density_smooth (hn : 0 < n) (β : ℝ) (X G : Finset (Site t w)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : (X → Amb n) × (G → Amb n) =>
      density β X G p.1 p.2) :=
  (numerator_smooth (n := n) hn β X G).div ((denominator_smooth (n := n) hn β X).comp contDiff_fst)
    (fun p => (denominator_pos hn β X p.1).ne')

theorem density_eq (_hn : 0 < n) (β : ℝ) {X G : Finset (Site t w)} (hG : G ⊆ X)
    (η : Config (Site t w) n) (σ : Config G n) :
    screenGridDensity β X G η σ = density β X G (exteriorField X η) (ambientConfig σ) := by
  obtain ⟨c, hc⟩ := energyOn_pairPotential (n := n) β X
  have hnum (q : Config (X \ G : Finset _) n) :
      Real.exp (-energyOn β X (glue (X \ G) q (glue G σ η))) =
        Real.exp (-c) * Real.exp (-potential β X (exteriorField X η)
          (merge X G (ambientConfig σ) (ambientConfig q))) := by
    rw [← glue_restrict_merge hG η σ q, hc, ← merge_glue X G η σ q]
    rw [← Real.exp_add]
    congr 1
    unfold potential
    ring
  have hden (q : Config X n) :
      Real.exp (-energyOn β X (glue X q η)) =
        Real.exp (-c) * Real.exp (-potential β X (exteriorField X η) (ambientConfig q)) := by
    rw [hc, ← Real.exp_add]
    congr 1
    unfold potential
    change -(pairPotential β (bondCount (Subtype.val : X → Site t w))
      (exteriorField X η) (ambientConfig q) + c) = -c + -_
    ring
  unfold screenGridDensity density numerator denominator
  simp_rw [hnum, hden, integral_const_mul]
  exact mul_div_mul_left _ _ (Real.exp_pos (-c)).ne'

theorem continuous_gridDensity (hn : 0 < n) (β : ℝ) {X G : Finset (Site t w)} (hG : G ⊆ X) :
    Continuous (fun p : Config (Site t w) n × Config G n =>
      screenGridDensity β X G p.1 p.2) := by
  have he : (fun p : Config (Site t w) n × Config G n => screenGridDensity β X G p.1 p.2) =
      fun p => density β X G (exteriorField X p.1) (ambientConfig p.2) :=
    funext fun p => density_eq hn β hG p.1 p.2
  rw [he]
  have h : Continuous (fun p : Config (Site t w) n × Config G n =>
      (exteriorField X p.1, ambientConfig p.2)) :=
    ((continuous_exteriorField X).comp continuous_fst).prodMk
      (continuous_ambient.comp continuous_snd)
  have hd : Continuous (fun p : (X → Amb n) × (G → Amb n) =>
      density β X G p.1 p.2) := (density_smooth (n := n) hn β X G).continuous
  simpa only [Function.comp_def] using hd.comp h



def meanScore (β : ℝ) (X G : Finset (Site t w)) (g : X → Amb n) (u : G → Amb n)
    (A : Matrix (Fin n) (Fin n) ℝ) (f : X → ℝ) : ℝ :=
  (∫ q : Config (X \ G : Finset _) n,
    Real.exp (-potential β X g (merge X G u (ambientConfig q))) *
      rotScore β (bondCount (Subtype.val : X → Site t w)) g f A
        (merge X G u (ambientConfig q)) ∂productUnif (X \ G : Finset _) n) /
    numerator β X G g u

private theorem continuous_score {ι : Type*} [Fintype ι] (β : ℝ) (c : ι → ι → ℝ)
    (f : ι → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (fun p : (ι → Amb n) × (ι → Amb n) =>
      rotScore β c p.1 f A p.2) := by
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  have hu (x : ι) := (continuous_apply x).comp
    (continuous_snd : Continuous (Prod.snd : (ι → Amb n) × (ι → Amb n) → _))
  have hg (x : ι) := (continuous_apply x).comp
    (continuous_fst : Continuous (Prod.fst : (ι → Amb n) × (ι → Amb n) → _))
  change Continuous (fun p : (ι → Amb n) × (ι → Amb n) =>
    -(β * ((∑ x, ∑ y, c x y * (f x - f y) * inner ℝ (L (p.2 x)) (p.2 y)) / 2 +
      ∑ x, f x * inner ℝ (L (p.2 x)) (p.1 x))))
  exact (continuous_const.mul (((continuous_finsetSum _ fun x _ =>
    continuous_finsetSum _ fun y _ => continuous_const.mul
      ((L.continuous.comp (hu x)).inner (hu y))).div_const 2).add
    (continuous_finsetSum _ fun x _ => continuous_const.mul
      ((L.continuous.comp (hu x)).inner (hg x))))).neg

theorem continuous_meanScore (hn : 0 < n) (β : ℝ) (X G : Finset (Site t w))
    (A : Matrix (Fin n) (Fin n) ℝ) (f : X → ℝ) :
    Continuous (fun p : (X → Amb n) × (G → Amb n) => meanScore β X G p.1 p.2 A f) := by
  let := isProbabilityMeasure_sphUnif hn
  let : IsProbabilityMeasure (productUnif (X \ G : Finset _) n) := by
    unfold productUnif; infer_instance
  let E := (X → Amb n) × (G → Amb n)
  let Ω := Config (X \ G : Finset _) n
  have hmerge : Continuous (fun p : E × Ω => merge X G p.1.2 (ambientConfig p.2)) :=
    (merge_smooth (n := n) X G).continuous.comp
      ((continuous_snd.comp continuous_fst).prodMk
        ((continuous_ambient (ι := (X \ G : Finset _)) (n := n)).comp
          continuous_snd))
  have hgu : Continuous (fun p : E × Ω => (p.1.1, merge X G p.1.2 (ambientConfig p.2))) :=
    (continuous_fst.comp continuous_fst).prodMk hmerge
  have h := (Real.continuous_exp.comp ((potential_smooth (n := n) β X).continuous.comp hgu).neg).mul
    ((continuous_score β (bondCount (Subtype.val : X → Site t w)) f A).comp hgu)
  let K (p : E) (q : Ω) := Real.exp (-potential β X p.1
      (merge X G p.2 (ambientConfig q))) *
    rotScore β (bondCount (Subtype.val : X → Site t w)) p.1 f A
      (merge X G p.2 (ambientConfig q))
  have hK : Continuous (Function.uncurry K) := by
    convert h using 1
    funext p
    rfl
  have hI := continuous_parametric_integral_of_continuous
    (μ := productUnif (X \ G : Finset _) n) hK isCompact_univ
  unfold meanScore
  rw [Measure.restrict_univ] at hI
  convert hI.div (numerator_smooth (n := n) hn β X G).continuous
      (fun p => (numerator_pos hn β X G p.1 p.2).ne') using 1

theorem meanScore_eq (hn : 0 < n) (β : ℝ) {X G : Finset (Site t w)} (hG : G ⊆ X)
    (η : Config (Site t w) n) (σ : Config G n)
    (A : Matrix (Fin n) (Fin n) ℝ) (f : Site t w → ℝ) :
    meanScore β X G (exteriorField X η) (ambientConfig σ) A (fun x => f x) =
      ∫ q, screenBoxScore β X A f (glue (X \ G) q (glue G σ η))
        ∂condLaw β (X \ G) (glue G σ η) := by
  classical
  let Y := X \ G
  let η' := glue G σ η
  let := isProbabilityMeasure_sphUnif hn
  let : IsProbabilityMeasure (productUnif Y n) := by unfold productUnif; infer_instance
  let weight (q : Config Y n) := Real.exp (-energyOn β Y (glue Y q η'))
  let F (q : Config Y n) := screenBoxScore β X A f (glue Y q η')
  have hw : Continuous weight :=
    Real.continuous_exp.comp (((continuous_energyOn β Y).comp (continuous_glue Y η')).neg)
  obtain ⟨c, hc⟩ := energyOn_pairPotential (n := n) β X
  have hY : Y ⊆ X := Finset.sdiff_subset
  obtain ⟨d, hd⟩ := energyOn_difference β hY η'
  have he (q : Config Y n) :
      potential β X (exteriorField X η) (merge X G (ambientConfig σ) (ambientConfig q)) =
        energyOn β Y (glue Y q η') + d - c := by
    have h := hc η (X.restrict (glue Y q η'))
    rw [glue_restrict_merge hG, hd, ← merge_glue X G η σ q] at h
    change _ = _ + c at h
    unfold potential
    linarith
  have hweight (q : Config Y n) :
      Real.exp (-potential β X (exteriorField X η)
        (merge X G (ambientConfig σ) (ambientConfig q))) = Real.exp (c - d) * weight q := by
    rw [he]
    change _ = Real.exp (c - d) * Real.exp (-energyOn β Y (glue Y q η'))
    rw [← Real.exp_add]
    congr 1
    ring
  have hscore (q : Config Y n) :
      rotScore β (bondCount (Subtype.val : X → Site t w)) (exteriorField X η)
        (fun x : X => f x) A (merge X G (ambientConfig σ) (ambientConfig q)) = F q := by
    unfold F screenBoxScore
    rw [merge_glue, exteriorField_glue hY, exteriorField_glue hG]
  change _ = ∫ q, F q ∂normalize ((productUnif Y n).withDensity
    (fun q => ENNReal.ofReal (weight q)))
  rw [integral_normalize_weight _ hw (fun q => (Real.exp_pos _).le)]
  unfold meanScore numerator
  simp_rw [hweight, hscore, mul_assoc, integral_const_mul]
  exact mul_div_mul_left _ _ (Real.exp_pos (c - d)).ne'

abbrev SpinMap (n : ℕ) := Amb n →L[ℝ] Amb n

def rotationWeight (β : ℝ) (X G : Finset (Site t w)) (g : X → Amb n) (u : G → Amb n)
    (p : (X → SpinMap n) × ((X \ G : Finset _) → Amb n)) : ℝ :=
  Real.exp (-potential β X g (fun x => p.1 x (merge X G u p.2 x)))

private theorem rotationWeight_smooth (β : ℝ) (X G : Finset (Site t w))
    (g : X → Amb n) (u : G → Amb n) :
    ContDiff ℝ (⊤ : ℕ∞) (rotationWeight β X G g u) := by
  let E := (X → SpinMap n) × ((X \ G : Finset _) → Amb n)
  have hm : ContDiff ℝ (⊤ : ℕ∞) (fun p : E => merge X G u p.2) :=
    (merge_smooth (n := n) X G).comp (contDiff_const.prodMk contDiff_snd)
  have h : ContDiff ℝ (⊤ : ℕ∞) (fun p : E => fun x => p.1 x (merge X G u p.2 x)) := by
    apply contDiff_pi.mpr
    intro x
    have h₁ : ContDiff ℝ (⊤ : ℕ∞) (fun p : E => p.1 x) :=
      (contDiff_apply ℝ (SpinMap n) x).comp contDiff_fst
    have h₂ : ContDiff ℝ (⊤ : ℕ∞) (fun p : E => merge X G u p.2 x) :=
      (contDiff_apply ℝ (Amb n) x).comp hm
    exact h₁.clm_apply h₂
  exact ((potential_smooth (n := n) β X).comp (contDiff_const.prodMk h)).neg.exp

private theorem rotationWeight_fderiv (β : ℝ) (X G : Finset (Site t w))
    (g : X → Amb n) (u : G → Amb n) (v : (X \ G : Finset _) → Amb n)
    (T : X → SpinMap n) (A : X → SpinMap n) (hA : ∀ x, SpinSkew (A x)) :
    fderiv ℝ (fun T => rotationWeight β X G g u (T, v)) T (fun x => (A x).comp (T x)) =
      -rotationWeight β X G g u (T, v) *
        ∑ p ∈ planes n, rotScore β (bondCount (Subtype.val : X → Site t w)) g
          (fun x => spinMatrix (A x) p.1 p.2) (planeGen p.1 p.2)
          (fun x => T x (merge X G u v x)) := by
  let W := fun x => T x (merge X G u v x)
  let D := fun x => (A x).comp (T x)
  let c := fun s : ℝ => T + s • D
  have hc : HasDerivAt c D 0 := by
    simpa [c] using ((hasDerivAt_id (0 : ℝ)).smul_const D).const_add T
  have hU : HasDerivAt (fun s => fun x => c s x (merge X G u v x))
      (fun x => A x (W x)) 0 := by
    apply hasDerivAt_pi.mpr
    intro x
    change HasDerivAt (fun s : ℝ => (T x + s • D x) (merge X G u v x)) _ 0
    simpa only [add_apply, smul_apply, D, W, ContinuousLinearMap.comp_apply, id_eq, one_smul] using
      ((hasDerivAt_id (0 : ℝ)).smul_const (A x (W x))).const_add (W x)
  have h0 : W = (fun x => c 0 x (merge X G u v x)) := by simp [W, c]
  have hp : HasFDerivAt (pairPotential β (bondCount (Subtype.val : X → Site t w)) g)
      (fderiv ℝ (pairPotential β (bondCount (Subtype.val : X → Site t w)) g) W)
      (fun x => c 0 x (merge X G u v x)) := by
    rw [← h0]
    exact ((Tools.pairPotential_contDiff β _ g).differentiable (by simp) W).hasFDerivAt
  have h := (hp.comp_hasDerivAt 0 hU).neg.exp
  have hs : ContDiff ℝ (⊤ : ℕ∞) (fun T => rotationWeight β X G g u (T, v)) :=
    (rotationWeight_smooth β X G g u).comp (contDiff_id.prodMk contDiff_const)
  have hz : c 0 = T := by
    funext x
    change T x + (0 : ℝ) • D x = T x
    rw [show (0 : ℝ) • D x = 0 from zero_smul ℝ (D x), add_zero]
  have hd : HasFDerivAt (fun T => rotationWeight β X G g u (T, v))
      (fderiv ℝ (fun T => rotationWeight β X G g u (T, v)) T) (c 0) := by
    rw [hz]
    exact (hs.differentiable (by simp) T).hasFDerivAt
  have hh := (hd.comp_hasDerivAt 0 hc).unique h
  change fderiv ℝ (fun T => rotationWeight β X G g u (T, v)) T D =
    Real.exp (-pairPotential β (bondCount (Subtype.val : X → Site t w)) g
      (fun x => c 0 x (merge X G u v x))) * -fderiv ℝ
        (pairPotential β (bondCount (Subtype.val : X → Site t w)) g) W
        (fun x => A x (W x)) at hh
  rw [← h0] at hh
  rw [hh, pairPotential_planes β _ g W A hA]
  simp only [rotationWeight, potential, W]
  ring

def fullRotationMap (X G : Finset (Site t w))
    (R : G → Amb n ≃ₗᵢ[ℝ] Amb n) (S : (X \ G : Finset _) → Amb n ≃ₗᵢ[ℝ] Amb n) :
    X → SpinMap n :=
  fun x => if hx : (x : Site t w) ∈ G then
    (R ⟨x, hx⟩).toContinuousLinearEquiv.toContinuousLinearMap
  else (S ⟨x, Finset.mem_sdiff.mpr ⟨x.property, hx⟩⟩).toContinuousLinearEquiv.toContinuousLinearMap

private theorem fullRotationMap_merge (X G : Finset (Site t w))
    (R : G → Amb n ≃ₗᵢ[ℝ] Amb n) (S : (X \ G : Finset _) → Amb n ≃ₗᵢ[ℝ] Amb n)
    (u : G → Amb n) (v : (X \ G : Finset _) → Amb n) :
    (fun x => fullRotationMap X G R S x (merge X G u v x)) =
      merge X G (fun x => R x (u x)) (fun x => S x (v x)) := by
  funext x
  by_cases hx : (x : Site t w) ∈ G <;> simp [fullRotationMap, merge, hx]

private theorem integral_rotationWeight (β : ℝ) (X G : Finset (Site t w))
    (g : X → Amb n) (u : G → Amb n) (R : G → Amb n ≃ₗᵢ[ℝ] Amb n)
    (S : (X \ G : Finset _) → Amb n ≃ₗᵢ[ℝ] Amb n) :
    (∫ q, rotationWeight β X G g u (fullRotationMap X G R S, ambientConfig q)
      ∂productUnif (X \ G : Finset _) n) = numerator β X G g (fun x => R x (u x)) := by
  let Y := X \ G
  let wgt (q : Config Y n) := Real.exp (-potential β X g
    (merge X G (fun x => R x (u x)) (ambientConfig q)))
  have he (q : Config Y n) :
      rotationWeight β X G g u (fullRotationMap X G R S, ambientConfig q) =
        wgt (siteRot S q) := by
    unfold rotationWeight wgt
    rw [fullRotationMap_merge]
    rfl
  simp_rw [he]
  have hp := ProductRotation.proof n S
  have hm : Continuous wgt := by
    have hm : Continuous (fun q : Config Y n =>
        merge X G (fun x => R x (u x)) (ambientConfig q)) :=
      (merge_smooth (n := n) X G).continuous.comp
        ((continuous_const : Continuous (fun _ : Config Y n => fun x => R x (u x))).prodMk
          continuous_ambient)
    exact Real.continuous_exp.comp
      (((Tools.pairPotential_contDiff β (bondCount (Subtype.val : X → Site t w))
        g).continuous.comp hm).neg)
  rw [← integral_map hp.measurable.aemeasurable hm.aestronglyMeasurable, hp.map_eq]
  rfl

private theorem integral_score_sum (hn : 0 < n) (β : ℝ) (X G : Finset (Site t w))
    (g : X → Amb n) (u : G → Amb n) (A : X → SpinMap n) :
    (∫ q : Config (X \ G : Finset _) n,
      -Real.exp (-potential β X g (merge X G u (ambientConfig q))) *
        ∑ p ∈ planes n, rotScore β (bondCount (Subtype.val : X → Site t w)) g
          (fun x => spinMatrix (A x) p.1 p.2) (planeGen p.1 p.2)
          (merge X G u (ambientConfig q)) ∂productUnif (X \ G : Finset _) n) =
      -numerator β X G g u * ∑ p ∈ planes n, meanScore β X G g u
        (planeGen p.1 p.2) (fun x => spinMatrix (A x) p.1 p.2) := by
  classical
  let Y := X \ G
  let := isProbabilityMeasure_sphUnif hn
  let : IsProbabilityMeasure (productUnif Y n) := by unfold productUnif; infer_instance
  let v (q : Config Y n) := merge X G u (ambientConfig q)
  let weight (q : Config Y n) := Real.exp (-potential β X g (v q))
  let F (p : Fin n × Fin n) (q : Config Y n) :=
    rotScore β (bondCount (Subtype.val : X → Site t w)) g
      (fun x => spinMatrix (A x) p.1 p.2) (planeGen p.1 p.2) (v q)
  have hv : Continuous v :=
    (merge_smooth (n := n) X G).continuous.comp
      ((continuous_const : Continuous (fun _ : Config Y n => u)).prodMk continuous_ambient)
  have hw : Continuous weight := Real.continuous_exp.comp
    (((Tools.pairPotential_contDiff β (bondCount (Subtype.val : X → Site t w))
      g).continuous.comp hv).neg)
  have hF (p : Fin n × Fin n) : Continuous (F p) := by
    have h := (continuous_score β (bondCount (Subtype.val : X → Site t w))
      (fun x => spinMatrix (A x) p.1 p.2) (planeGen p.1 p.2)).comp
      ((continuous_const : Continuous (fun _ : Config Y n => g)).prodMk hv)
    simpa only [Function.comp_def, F] using h
  have hi (p : Fin n × Fin n) :
      Integrable (fun q => weight q * F p q) (productUnif Y n) :=
    (hw.mul (hF p)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ q, -weight q * ∑ p ∈ planes n, F p q ∂productUnif Y n) = _
  simp_rw [neg_mul]
  rw [integral_neg]
  apply congrArg Neg.neg
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ (fun p _ => hi p)]
  apply Finset.sum_congr rfl
  intro p _
  unfold meanScore
  change _ = numerator β X G g u *
    ((∫ q, weight q * F p q ∂productUnif Y n) / numerator β X G g u)
  field_simp [(numerator_pos hn β X G g u).ne']

/-- The time derivative of the unnormalized grid density is its projected score. -/
theorem numerator_hasDerivAt (hn : 0 < n) (β : ℝ) (X G : Finset (Site t w))
    (g : X → Amb n) (u : G → Amb n) (hG : G ⊆ X)
    (R : ℝ → G → Amb n ≃ₗᵢ[ℝ] Amb n) (A : X → SpinMap n) (hA : ∀ x, SpinSkew (A x))
    (τ : ℝ)
    (hR : ∀ x : G, HasDerivAt (fun s =>
      (R s x).toContinuousLinearEquiv.toContinuousLinearMap)
      ((A ⟨x, hG x.property⟩).comp
        ((R τ x).toContinuousLinearEquiv.toContinuousLinearMap)) τ) :
    let uτ := fun x => R τ x (u x)
    HasDerivAt (fun s => numerator β X G g (fun x => R s x (u x)))
      (-numerator β X G g uτ * ∑ p ∈ planes n, meanScore β X G g uτ
        (planeGen p.1 p.2) (fun x => spinMatrix (A x) p.1 p.2)) τ := by
  intro uτ
  let Y := X \ G
  let := isProbabilityMeasure_sphUnif hn
  let : IsProbabilityMeasure (productUnif Y n) := by unfold productUnif; infer_instance
  let S (s : ℝ) (y : Y) :=
    rotationExpIso (A ⟨y, (Finset.mem_sdiff.mp y.property).1⟩)
      (hA ⟨y, (Finset.mem_sdiff.mp y.property).1⟩) (s - τ)
  let T (s : ℝ) := fullRotationMap X G (R s) (S s)
  have hS (y : Y) : (S τ y).toContinuousLinearEquiv.toContinuousLinearMap = 1 := by
    ext1 v
    change NormedSpace.exp ((τ - τ) • A ⟨y, (Finset.mem_sdiff.mp y.property).1⟩) v = v
    rw [sub_self, rotationExp_zero]
    rfl
  have hT : HasDerivAt T (fun x => (A x).comp (T τ x)) τ := by
    apply hasDerivAt_pi.mpr
    intro x
    by_cases hx : (x : Site t w) ∈ G
    · simpa [T, fullRotationMap, hx, S] using hR ⟨x, hx⟩
    · let y : Y := ⟨x, Finset.mem_sdiff.mpr ⟨x.property, hx⟩⟩
      have hd := HasDerivAt.comp_sub_const τ τ
        (hasDerivAt_exp_smul_const' (A x) (τ - τ))
      have he : (fun s : ℝ => T s x) = fun s => NormedSpace.exp ((s - τ) • A x) := by
        funext s
        simp only [T, fullRotationMap, dite_eq_right hx]
        rfl
      rw [he]
      have hcomp : (A x).comp (T τ x) = A x := by
        have h : T τ x = 1 := by
          simpa only [T, fullRotationMap, dite_eq_right hx] using hS y
        rw [h]
        ext1 v
        rfl
      rw [hcomp]
      simpa [sub_self, rotationExp_zero] using hd
  have hmerge (q : Config Y n) :
      (fun x => T τ x (merge X G u (ambientConfig q) x)) =
        merge X G uτ (ambientConfig q) := by
    change (fun x => fullRotationMap X G (R τ) (S τ) x
      (merge X G u (ambientConfig q) x)) = _
    rw [fullRotationMap_merge]
    congr 1
    funext y
    change (S τ y).toContinuousLinearEquiv.toContinuousLinearMap (q y : Amb n) = _
    rw [hS]
    rfl
  have hd := compact_integral_hasDerivAt (productUnif Y n)
    (rotationWeight_smooth β X G g u) (continuous_ambient (ι := Y) (n := n)) hT
  have hInt : (fun s => ∫ q, rotationWeight β X G g u (T s, ambientConfig q)
        ∂productUnif Y n) =
      fun s => numerator β X G g (fun x => R s x (u x)) :=
    funext fun s => integral_rotationWeight β X G g u (R s) (S s)
  rw [hInt] at hd
  have he (q : Config Y n) :
      fderiv ℝ (fun T => rotationWeight β X G g u (T, ambientConfig q)) (T τ)
        (fun x => (A x).comp (T τ x)) =
      -Real.exp (-potential β X g (merge X G uτ (ambientConfig q))) *
        ∑ p ∈ planes n, rotScore β (bondCount (Subtype.val : X → Site t w)) g
          (fun x => spinMatrix (A x) p.1 p.2) (planeGen p.1 p.2)
          (merge X G uτ (ambientConfig q)) := by
    rw [rotationWeight_fderiv β X G g u _ _ A hA]
    unfold rotationWeight
    rw [hmerge]
  simp_rw [he] at hd
  rw [integral_score_sum hn β X G g uτ A] at hd
  exact hd

theorem sqrt_density_hasDerivAt (hn : 0 < n) (β : ℝ) (X G : Finset (Site t w))
    (g : X → Amb n) (u : G → Amb n) (hG : G ⊆ X)
    (R : ℝ → G → Amb n ≃ₗᵢ[ℝ] Amb n) (A : X → SpinMap n) (hA : ∀ x, SpinSkew (A x))
    (τ : ℝ)
    (hR : ∀ x : G, HasDerivAt (fun s =>
      (R s x).toContinuousLinearEquiv.toContinuousLinearMap)
      ((A ⟨x, hG x.property⟩).comp
        ((R τ x).toContinuousLinearEquiv.toContinuousLinearMap)) τ) :
    let uτ := fun x => R τ x (u x)
    HasDerivAt (fun s => Real.sqrt (density β X G g (fun x => R s x (u x))))
      (-Real.sqrt (density β X G g uτ) / 2 * ∑ p ∈ planes n, meanScore β X G g uτ
        (planeGen p.1 p.2) (fun x => spinMatrix (A x) p.1 p.2)) τ := by
  intro uτ
  have hp := density_pos hn β X G g uτ
  have h := (numerator_hasDerivAt hn β X G g u hG R A hA τ hR).div_const
    (denominator β X g)
  have hd := h.sqrt hp.ne'
  let m := ∑ p ∈ planes n, meanScore β X G g uτ (planeGen p.1 p.2)
    (fun x => spinMatrix (A x) p.1 p.2)
  have he : (-numerator β X G g uτ * m / denominator β X g) =
      -density β X G g uτ * m := by unfold density; ring
  have hsq := Real.sq_sqrt hp.le
  have hne := (Real.sqrt_pos.2 hp).ne'
  convert hd using 1
  · funext s
    rfl
  · change -Real.sqrt (density β X G g uτ) / 2 * m =
      (-numerator β X G g uτ * m / denominator β X g) /
        (2 * Real.sqrt (density β X G g uτ))
    rw [he, ← hsq]
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    field_simp [hne]

end

end SigmaModel.ScreenGridRotation
