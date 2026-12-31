module

public import SigmaModel.Proofs.Lift.Lag.Correction
public import SigmaModel.Proofs.Lift.Lag.Scales

/-! One-step bounds for an arbitrary continuous site field, L4258 and L4277–L4284. -/

public section

open MeasureTheory
open scoped ENNReal Matrix

namespace SigmaModel.LiftLag

open Bg.MixedNorm (squareNorm)

noncomputable section

variable {n L J : ℕ} [NeZero L] {X : TorusChain}
  {g : ℕ → StepGrid} {Cfree : ℕ → Lattice → Lattice → ℝ}
  {D : ℕ → LiftStepData n L}

abbrev Sites (X : TorusChain) (J n i : ℕ) :=
  X.Grp i → X.LocHistory J n → EuclideanSpace ℝ (Bg.RotPlane n)

/-- Apply the difference of the lift and the free step to a Euclidean site field. -/
@[expose] def correction (X : TorusChain) (g : ℕ → StepGrid) (Cfree : ℕ → Lattice → Lattice → ℝ)
    (D : ℕ → LiftStepData n L) (i : ℕ) (f : Sites X J n (i+1)) : Sites X J n i :=
  fun x q => liftAtSite
    ((X.liftHistoryStep D q i - liftPlaneKernel (freeStep X g Cfree i)) *ᵥ
      fun y => (f y.1 q) y.2) x

theorem correction_add (i : ℕ) (f h : Sites X J n (i+1)) :
    correction X g Cfree D i (f+h) =
      correction X g Cfree D i f + correction X g Cfree D i h := by
  funext x q
  ext τ
  change ((X.liftHistoryStep D q i - liftPlaneKernel (freeStep X g Cfree i)) *ᵥ
    ((fun y : LiftLabel (X.Grp (i+1)) n => f y.1 q y.2) +
      fun y : LiftLabel (X.Grp (i+1)) n => h y.1 q y.2)) (x, τ) = _
  rw [Matrix.mulVec_add]
  rfl

theorem correction_continuous {k i : ℕ} (hi : i < k)
    (hs : ∀ j < k, LiftSmoothKernel ((D j).kernel X j))
    (f : Sites X J n (i+1)) (hf : ∀ y, Continuous (f y)) (x : X.Grp i) :
    Continuous (correction X g Cfree D i f x) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro τ
  change Continuous (fun q : X.LocHistory J n =>
    ∑ y : LiftLabel (X.Grp (i+1)) n,
      (X.liftHistoryStep D q i (x,τ) y - liftPlaneKernel (freeStep X g Cfree i) (x,τ) y) *
        f y.1 q y.2)
  exact continuous_finsetSum _ fun y _ =>
    ((step_continuous D hs hi (x,τ) y).sub continuous_const).mul
      ((PiLp.continuous_apply 2 _ y.2).comp (hf y.1))

theorem siteField_step {k i : ℕ} (hi : i < k) (a : LiftLabel (X.Grp k) n → ℝ) :
    siteField (J := J) D a i =
      liftKernelAct (freeStep X g Cfree i) (siteField D a (i+1)) +
        correction X g Cfree D i (siteField D a (i+1)) := by
  funext x q
  have he : (fun y : LiftLabel (X.Grp (i+1)) n => siteField D a (i+1) y.1 q y.2) =
      field D a (i+1) q := by
    funext y
    rcases y with ⟨y,τ⟩
    rw [siteField, liftAtSite]
  simp only [Pi.add_apply, correction]
  rw [he]
  unfold siteField
  change liftAtSite (field D a i q) x = _ + liftAtSite
    ((X.liftHistoryStep D q i - liftPlaneKernel (freeStep X g Cfree i)) *ᵥ _) x
  have hp := LiftGradientProof.plane_act (freeStep X g Cfree i) (field D a (i+1) q) x
  rw [field_step D a hi, Matrix.sub_mulVec, LiftGradientProof.site_sub, hp]
  change _ = (∑ y, freeStep X g Cfree i x y • liftAtSite (field D a (i+1) q) y) + _
  abel

/-- The single-step input estimates with their common history and constants. -/
structure StepControl (X : TorusChain) (g : ℕ → StepGrid)
    (Cfree : ℕ → Lattice → Lattice → ℝ) (D : ℕ → LiftStepData n L)
    (μ : Measure (X.LocHistory J n)) (b : ℕ → ℝ) (k : ℕ)
    (p Kedge R A c C₁ : ℝ) (z : ∀ i, X.Grp i → X.LocHistory J n → ℝ) : Prop where
  smooth : ∀ i < k, LiftSmoothKernel ((D i).kernel X i)
  strength : ∀ i < k, 0 < b i
  log_nonneg : ∀ i < k, 0 ≤ Real.log (b i)
  clipped : ∀ i < k, ∀ x q, z i x q ≤ Real.log (b i)
  row : ∀ i < k, ∀ x,
    ∑ e, (edgeWeight (g i) (X.per i) (X.per (i+1)) x e : ℝ) ≤ 2*R
  col : ∀ i < k, ∀ e,
    ∑ x, (edgeWeight (g i) (X.per i) (X.per (i+1)) x e : ℝ) ≤ (L : ℝ)^2*R
  pointwise : ∀ i < k, ∀ (f : Sites X J n (i+1)) x q,
    ‖correction X g Cfree D i f x q‖ ≤ Kedge * spinNoise (b i) * z i x q *
      ∑ e, (edgeWeight (g i) (X.per i) (X.per (i+1)) x e : ℝ) *
        ‖liftSpatialGrad (X.per (i+1)).step f e q‖
  chord : ∀ i < k, ∀ (f : X.LocHistory J n → ℝ),
    X.IsLocFuture (i+2+locLag (2*C₁) (b i)) f →
    MemLp f (ENNReal.ofReal (2*p)) μ → ∀ x,
      MemLp (fun q => z i x q * f q) (ENNReal.ofReal p) μ ∧
      eLpNorm (fun q => z i x q * f q) (ENNReal.ofReal p) μ ≤
        ENNReal.ofReal A * eLpNorm f (ENNReal.ofReal p) μ +
          ENNReal.ofReal (A * Real.exp (-c * Real.log (b i)^5)) *
            eLpNorm f (ENNReal.ofReal (2*p)) μ

variable {μ : Measure (X.LocHistory J n)} {b : ℕ → ℝ}
  {k : ℕ} {p Ke R A c C₁ : ℝ} {z : ∀ i, X.Grp i → X.LocHistory J n → ℝ}

theorem continuous_memLp [IsFiniteMeasure μ] {E : Type} [NormedAddCommGroup E]
    {f : X.LocHistory J n → E} (hf : Continuous f) (r : ℝ≥0∞) : MemLp f r μ := by
  let : CompactSpace (Sph n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable B (ae_of_all _ fun q => hB q trivial)

theorem correction_crude [IsFiniteMeasure μ]
    (S : StepControl X g Cfree D μ b k p Ke R A c C₁ z)
    (hp : 1 ≤ p) (hKe : 0 ≤ Ke) (hR : 0 ≤ R)
    {i : ℕ} (hi : i < k) (f : Sites X J n (i+1)) (hf : ∀ y, Continuous (f y)) :
    squareNorm μ p (correction X g Cfree D i f) ≤
      (Ke * Real.sqrt ((2*R)*((L : ℝ)^2*R))) * spinNoise (b i) * Real.log (b i) *
        squareNorm μ p (liftSpatialGrad (X.per (i+1)).step f) := by
  let df := liftSpatialGrad (X.per (i+1)).step f
  let W := edgeWeight (g i) (X.per i) (X.per (i+1))
  let t := Ke * spinNoise (b i) * Real.log (b i)
  have ht : 0 ≤ t := mul_nonneg (mul_nonneg hKe
    (SpinPredictionBounds.noise_pos (S.strength i hi)).le) (S.log_nonneg i hi)
  have hdf (e : EdgeOf (X.Grp (i+1))) : MemLp (df e) (ENNReal.ofReal p) μ :=
    continuous_memLp ((hf _).sub (hf _)) _
  have hpt (x : X.Grp i) (q : X.LocHistory J n) :
      ‖correction X g Cfree D i f x q‖ ≤
        ∑ e, (t * W x e) * ‖df e q‖ := by
    have hs : 0 ≤ ∑ e, (W x e : ℝ) * ‖df e q‖ := by positivity
    calc
      _ ≤ Ke * spinNoise (b i) * z i x q * ∑ e, (W x e : ℝ) * ‖df e q‖ :=
        S.pointwise i hi f x q
      _ ≤ t * ∑ e, (W x e : ℝ) * ‖df e q‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (S.clipped i hi x q)
          (mul_nonneg hKe (SpinPredictionBounds.noise_pos (S.strength i hi)).le)) hs
      _ = _ := by rw [Finset.mul_sum]; simp only [mul_assoc]
  have hrow (x : X.Grp i) : ∑ e, t * (W x e : ℝ) ≤ t*(2*R) := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (S.row i hi x) ht
  have hcol (e : EdgeOf (X.Grp (i+1))) :
      ∑ x, t * (W x e : ℝ) ≤ t*((L : ℝ)^2*R) := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (S.col i hi e) ht
  obtain ⟨_, hb⟩ := Tools.schur_of_real_sums μ hp (by positivity) (by positivity)
    (fun x e => t*(W x e : ℝ)) (fun _ _ => by positivity) hrow hcol df
    (correction X g Cfree D i f) hdf
    (fun x => (correction_continuous hi S.smooth f hf x).aestronglyMeasurable)
    (fun x => ae_of_all _ (hpt x))
  rw [show t*(2*R)*(t*((L : ℝ)^2*R)) = t^2*((2*R)*((L : ℝ)^2*R)) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ht] at hb
  exact hb.trans_eq (by dsimp [t]; ring)

theorem correction_remote [IsFiniteMeasure μ]
    (S : StepControl X g Cfree D μ b k p Ke R A c C₁ z)
    (hp : 1 ≤ p) (hKe : 0 ≤ Ke) (hR : 0 ≤ R) (hA : 0 ≤ A)
    {i : ℕ} (hi : i < k) (f : Sites X J n (i+1)) (hf : ∀ y, Continuous (f y))
    (hfuture : ∀ y, X.IsLocFuture (i+2+locLag (2*C₁) (b i)) (f y)) :
    squareNorm μ p (correction X g Cfree D i f) ≤
      (Ke * Real.sqrt ((2*R)*((L : ℝ)^2*R))) * spinNoise (b i) *
        (A * squareNorm μ p (liftSpatialGrad (X.per (i+1)).step f) +
          A * Real.exp (-c * Real.log (b i)^5) *
            squareNorm μ (2*p) (liftSpatialGrad (X.per (i+1)).step f)) := by
  let df := liftSpatialGrad (X.per (i+1)).step f
  let W := edgeWeight (g i) (X.per i) (X.per (i+1))
  have hdf (e : EdgeOf (X.Grp (i+1))) : Continuous (df e) := (hf _).sub (hf _)
  have htest (e : EdgeOf (X.Grp (i+1))) :
      X.IsLocFuture (i+2+locLag (2*C₁) (b i)) (fun q => ‖df e q‖) := by
    refine ⟨(hdf e).norm.measurable, ?_⟩
    intro q q' he
    change ‖f (e.1 + (X.per (i+1)).step e.2) q - f e.1 q‖ =
      ‖f (e.1 + (X.per (i+1)).step e.2) q' - f e.1 q'‖
    rw [(hfuture _).2 he, (hfuture e.1).2 he]
  have hch (x : X.Grp i) (e : EdgeOf (X.Grp (i+1))) :=
    S.chord i hi (fun q => ‖df e q‖) (htest e) (continuous_memLp (hdf e).norm _) x
  have h := weighted_edge_bound hp W df (correction X g Cfree D i f) (z i)
    (show 0 ≤ 2*R by positivity) hA (by positivity : 0 ≤ A*Real.exp (-c*Real.log (b i)^5))
    (mul_nonneg hKe (SpinPredictionBounds.noise_pos (S.strength i hi)).le)
    (S.row i hi) (S.col i hi)
    (fun x => (correction_continuous hi S.smooth f hf x).aestronglyMeasurable)
    (fun x e => (hch x e).1)
    (fun x e => two_moment_toReal hA (by positivity)
      (continuous_memLp (hdf e) _) (continuous_memLp (hdf e) _) (hch x e).2)
    (S.pointwise i hi f)
  exact h.trans_eq (by ring)

end

end SigmaModel.LiftLag
