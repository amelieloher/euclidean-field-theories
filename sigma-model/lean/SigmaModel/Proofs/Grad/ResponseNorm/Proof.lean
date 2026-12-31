module

public import SigmaModel.Statements.Grad.ResponseParts
public import SigmaModel.Proofs.Euclid.Inverse.Energy
public import SigmaModel.Proofs.Grad.CoordinateMoments.Geometry

/-!
# GradResponseNorm: the norm of the response, by the weighted inverse
P2:L3190–3192. The source of the response has the norm of `GradSourceBound` (first clause).
The weighted inverse of the regular input (`ConditionalInverseBound`, p.cpt.inverse) solves the
weak equation with this source, and uniqueness identifies that solution with the response. The
sum over the source sites closes because the local scale and the edge average change by at most
`exp (α · block distance)` while the inverse decays at the rate `a / L`.
-/

public section

open MeasureTheory Finset
open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Grad
open scoped NNReal ENNReal

namespace SigmaModel

namespace GradResponseNorm

variable {g : Grid} {d : ℕ}

/-- A tensor block of order one is the site vector. -/
private noncomputable def blockEquiv (d : ℕ) :
    EuclideanSpace ℝ (Fin 1 → Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.funUnique (Fin 1) (Fin d))

private theorem blockEquiv_block (w : EuclidCoords g.X d) (x : g.X) :
    blockEquiv d (euclidBlock (j := 1) (fun A => w (A 0)) (fun _ => x)) = euclidSite w x := by
  ext a
  simp [blockEquiv, euclidBlock, euclidSite]

/-- The norms of a field of site vectors and of the field of its order one blocks agree. -/
private theorem block_site {μ : Measure (EuclidCoords g.X d)} {p : ℝ≥0}
    (w : EuclidCoords g.X d → EuclidCoords g.X d) (x : g.X)
    (hw : MemLp (fun z => euclidSite (w z) x) (p : ℝ≥0∞) μ) :
    MemLp (fun z => euclidBlock (j := 1) (fun A => w z (A 0)) (fun _ => x)) (p : ℝ≥0∞) μ ∧
      euclidLp μ p (fun z => euclidBlock (j := 1) (fun A => w z (A 0)) (fun _ => x)) =
        euclidLp μ p (fun z => euclidSite (w z) x) := by
  have he : (fun z => euclidBlock (j := 1) (fun A => w z (A 0)) (fun _ => x)) =
      fun z => (blockEquiv d).symm (euclidSite (w z) x) := by
    funext z
    rw [← blockEquiv_block (w z) x, LinearIsometryEquiv.symm_apply_apply]
  have hm : MemLp (fun z => (blockEquiv d).symm (euclidSite (w z) x)) (p : ℝ≥0∞) μ :=
    (blockEquiv d).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp' hw
  rw [he]
  refine ⟨hm, ?_⟩
  unfold euclidLp
  exact congrArg ENNReal.toReal (eLpNorm_congr_norm_ae hm.aestronglyMeasurable
    hw.aestronglyMeasurable (Filter.Eventually.of_forall fun z =>
      (blockEquiv d).symm.norm_map _))

/-- The local scale changes at most by the exponential of the shift. -/
private theorem localScale_shift (D : ConditionalData g d) (hb : 0 ≤ D.b) {α : ℝ} (hα : 0 ≤ α)
    (V : Config g.Y (d+1)) (x y : g.X) :
    localScale D α V y ≤
      Real.exp (α * siteDist (g.index x) (g.index y)) * localScale D α V x := by
  unfold localScale
  rw [mul_add]
  refine add_le_add ?_ (GradCoordinateMoments.edgeAverage_shift hα _ _ _)
  exact le_mul_of_one_le_left (Real.rpow_nonneg hb _)
    (Real.one_le_exp (mul_nonneg hα (Nat.cast_nonneg _)))

/-- The sum of the inverse kernel against the product of the two slowly varying scales. -/
private theorem scale_sum (hg : g.Legal) (D : ConditionalData g d) (hb : 0 ≤ D.b)
    {α a S : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hαa : 4 * α ≤ a) (V : Config g.Y (d+1))
    (F : g.Y → Amb (d+1) →L[ℝ] Amb (d+1)) (x : g.X)
    (hS : ∑ y : g.X, Real.exp (-(a / (2 * g.L)) * siteDist x y) ≤ S) :
    ∑ y : g.X, Real.exp (-a * siteDist x y / g.L) *
        (localScale D α V y * edgeAverage α F (g.index y)) ≤
      Real.exp 4 * S * (localScale D α V x * edgeAverage α F (g.index x)) := by
  set P := localScale D α V x * edgeAverage α F (g.index x) with hP
  have hP0 : 0 ≤ P := mul_nonneg
    (add_nonneg (Real.rpow_nonneg hb _) (GradCoordinateMoments.edgeAverage_nonneg _ _ _))
    (GradCoordinateMoments.edgeAverage_nonneg _ _ _)
  have hterm (y : g.X) : Real.exp (-a * siteDist x y / g.L) *
      (localScale D α V y * edgeAverage α F (g.index y)) ≤
      Real.exp 4 * P * Real.exp (-(a / (2 * g.L)) * siteDist x y) := by
    set D' : ℝ := (siteDist (g.index x) (g.index y) : ℝ) with hD'
    set t : ℝ := (siteDist x y : ℝ) / g.L with ht
    have ht0 : 0 ≤ t := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hDt : D' ≤ t + 2 := GradCoordinateMoments.index_dist_le g hg x y
    have h1 := localScale_shift D hb hα V x y
    have h2 := GradCoordinateMoments.edgeAverage_shift hα F (g.index x) (g.index y)
    have h3 : localScale D α V y * edgeAverage α F (g.index y) ≤
        Real.exp (α * D') * Real.exp (α * D') * P := by
      refine (mul_le_mul h1 h2 (GradCoordinateMoments.edgeAverage_nonneg _ _ _)
        (mul_nonneg (Real.exp_nonneg _) (add_nonneg (Real.rpow_nonneg hb _)
          (GradCoordinateMoments.edgeAverage_nonneg _ _ _)))).trans_eq ?_
      rw [hP, hD']
      ring
    refine (mul_le_mul_of_nonneg_left h3 (Real.exp_nonneg _)).trans ?_
    have h4 : -a * siteDist x y / g.L = -a * t := by rw [ht]; ring
    have h5 : -(a / (2 * g.L)) * siteDist x y = -(a / 2) * t := by rw [ht]; ring
    rw [h4, h5, show Real.exp (-a * t) * (Real.exp (α * D') * Real.exp (α * D') * P) =
        Real.exp (-a * t + α * D' + α * D') * P by rw [Real.exp_add, Real.exp_add]; ring,
      show Real.exp 4 * P * Real.exp (-(a / 2) * t) =
        Real.exp (4 + -(a / 2) * t) * P by rw [Real.exp_add]; ring]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hP0
    have h6 := mul_le_mul_of_nonneg_left hDt hα
    have h7 := mul_le_mul_of_nonneg_right hαa ht0
    linarith
  refine (sum_le_sum fun y _ => hterm y).trans ?_
  rw [← mul_sum, mul_right_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS (Real.exp_nonneg _)) hP0

/-- The weighted inverse applied to a source with site bounds: every solution of the weak
equation with the source `-f` obeys the weighted sum of the bounds (P2:L3190–3192). -/
private theorem inverse_bound {b a B γ : ℝ} (hb : 0 < b)
    {W : EuclidCoords g.X d → ℝ} (hW : EuclidPotential W (γ / (g.L : ℝ)^2))
    (hI : ConditionalInverseBound b a B W) (hB : 0 ≤ B) {p : ℝ≥0} (hp : 2 ≤ p)
    (f u : EuclidCoords g.X d → EuclidCoords g.X d)
    {du : EuclidCoords g.X d → EuclidIndex g.X d 1 → EuclidCoord g.X d → ℝ}
    (hu : EuclidSolves (j := 1) b W (fun z A => -f z (A 0)) (fun z A => u z (A 0)) du)
    (F : g.X → ℝ) (hf : ∀ y, MemLp (fun z => euclidSite (f z) y) (p : ℝ≥0∞) (euclidLaw b W))
    (hF : ∀ y, euclidLp (euclidLaw b W) p (fun z => euclidSite (f z) y) ≤ F y) (x : g.X) :
    MemLp (fun z => euclidSite (u z) x) (p : ℝ≥0∞) (euclidLaw b W) ∧
      euclidLp (euclidLaw b W) p (fun z => euclidSite (u z) x) ≤
        B * (g.L : ℝ)^2 * ∑ y, Real.exp (-a * siteDist x y / g.L) * F y := by
  set μ := euclidLaw b W with hμ
  have hsrc (y : Fin 1 → g.X) :
      MemLp (fun z => euclidBlock (j := 1) (fun A => -f z (A 0)) y) (p : ℝ≥0∞) μ ∧
        euclidLp μ p (fun z => euclidBlock (j := 1) (fun A => -f z (A 0)) y) ≤ F (y 0) := by
    have hy : y = fun _ => y 0 := funext fun i => by rw [Subsingleton.elim i 0]
    have hs (z : EuclidCoords g.X d) : euclidSite (-f z) (y 0) = -euclidSite (f z) (y 0) := rfl
    have hm : MemLp (fun z => euclidSite (-f z) (y 0)) (p : ℝ≥0∞) μ := (hf (y 0)).neg
    have h := block_site (fun z => -f z) (y 0) hm
    rw [hy]
    refine ⟨h.1, h.2.trans_le (le_of_eq_of_le ?_ (hF (y 0)))⟩
    exact congrArg ENNReal.toReal (eLpNorm_neg (fun z => euclidSite (f z) (y 0)) (p : ℝ≥0∞) μ)
  obtain ⟨u', du', hsol, hbound⟩ := hI 1 le_rfl (by norm_num) p hp
    (fun z A => -f z (A 0)) fun y => (hsrc y).1
  have hae : (fun z (A : Fin 1 → g.X × Fin d) => u z (A 0)) =ᵐ[μ] u' :=
    ((EuclidInverseEnergy.proof d 1 (γ / (g.L : ℝ)^2) b W one_pos hb hW _ _ _ hu).2
      u' du' hsol).1
  have hbl : (fun z => euclidBlock (j := 1) (u' z) (fun _ => x)) =ᵐ[μ]
      fun z => euclidBlock (j := 1) (fun A => u z (A 0)) (fun _ => x) :=
    hae.mono fun z hz => by
      change euclidBlock (u' z) _ = _
      rw [← hz]
  obtain ⟨hmem, hle⟩ := hbound fun _ => x
  have hmem' := hmem.ae_eq hbl
  have hsite : MemLp (fun z => euclidSite (u z) x) (p : ℝ≥0∞) μ := by
    have h := (blockEquiv d).toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp' hmem'
    have he : (fun z => euclidSite (u z) x) = fun z => blockEquiv d
        (euclidBlock (j := 1) (fun A => u z (A 0)) (fun _ => x)) :=
      funext fun z => (blockEquiv_block (u z) x).symm
    rw [he]
    exact h
  refine ⟨hsite, ?_⟩
  have h1 : euclidLp μ p (fun z => euclidSite (u z) x) =
      euclidLp μ p (fun z => euclidBlock (j := 1) (u' z) (fun _ => x)) := by
    rw [← (block_site u x hsite).2]
    exact congrArg ENNReal.toReal (eLpNorm_congr_ae hbl.symm)
  rw [h1]
  refine hle.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hB (sq_nonneg _)))
  rw [← (Equiv.funUnique (Fin 1) g.X).symm.sum_comp]
  refine sum_le_sum fun y _ => ?_
  refine mul_le_mul (le_of_eq ?_) (hsrc _).2 ENNReal.toReal_nonneg (Real.exp_nonneg _)
  simp

end GradResponseNorm

open GradResponseNorm in
/-- The norm of the response, by the weighted inverse (P2:L3190–3192), from the bound of the
source. -/
theorem GradResponseNorm.proof_of (source : GradSourceBound.Stmt) : GradResponseNorm.Stmt := by
  intro d L hd hL trunc M M' p a B γ csp ha hB hγ hcsp
  obtain ⟨α₁, τ₀, c, hα₁, hτ₀, -, source⟩ :=
    source d L hd hL trunc M M' p a B γ csp ha hB hγ hcsp
  have hLr : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  obtain ⟨S, hS1, hS⟩ := CompactLocalCentres.exp_siteDist_sum
    (a := a / (2 * L)) (by positivity)
  refine ⟨min α₁ (min 1 (a / 4)), τ₀,
    lt_min hα₁ (lt_min one_pos (by positivity)), hτ₀, fun α hα hαα r hr => ?_⟩
  simp only [le_min_iff] at hαα
  obtain ⟨Cs, hCs, source⟩ := source α hα hαα.1 r hr
  have hS0 : 0 < S := lt_of_lt_of_le one_pos hS1
  refine ⟨B * (L : ℝ)^2 * Cs * (Real.exp 4 * S), by positivity, fun τ hτ hττ => ?_⟩
  obtain ⟨b₀, hb₀, source⟩ := source τ hτ hττ
  refine ⟨b₀, hb₀, fun g D hgL hDτ hDt hb V hV E hI w hw u _ hu x => ?_⟩
  have hbp : 0 < D.b := lt_of_lt_of_le one_pos (hb₀.trans hb)
  have hsrc := (source g D hgL hDτ hDt hb V hV E hI w hw).1
  obtain ⟨hleg, -, -, -, -, -, -, -, -, -, -, -, hpot, hinv⟩ := hI
  obtain ⟨du, hu⟩ := hu
  have hgLr : (0 : ℝ) < g.L := by rw [hgL]; exact hLr
  have h := inverse_bound hbp hpot hinv hB.le hr
    (fun z => euclidGrad (dotPotential D V E w) z) u hu
    (fun y => Cs * localScale D α V y * edgeAverage α (generator V w) (g.index y))
    (fun y => (hsrc y).1) (fun y => (hsrc y).2) x
  refine ⟨h.1, h.2.trans ?_⟩
  have h4α : 4 * α ≤ a := by linarith [hαα.2.2]
  have hsum := scale_sum hleg D hbp.le hα.le hαα.2.1 h4α V (generator V w) x (S := S)
    (by rw [hgL]; exact hS g.fine x)
  have he : ∑ y : g.X, Real.exp (-a * siteDist x y / g.L) *
        (Cs * localScale D α V y * edgeAverage α (generator V w) (g.index y)) =
      Cs * ∑ y : g.X, Real.exp (-a * siteDist x y / g.L) *
        (localScale D α V y * edgeAverage α (generator V w) (g.index y)) := by
    rw [mul_sum]
    exact sum_congr rfl fun y _ => by ring
  rw [he]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum hCs.le)
    (by positivity)).trans_eq ?_
  rw [hgL]
  ring

end SigmaModel
