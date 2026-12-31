module

public import SigmaModel.Proofs.Pin.Leading.WideVelocity
public import SigmaModel.Statements.Pin.Auxiliary
public import SigmaModel.Proofs.Spin.Divergence.MeasurableDerivative
public import SigmaModel.Proofs.Lift.SourceExpansion.StepChart

/-! PinTensorLeading, L4409–L4411 and L4474–L4477. The source and its physical
derivatives are evaluated before the radial clip in the input chart. -/

public section

namespace SigmaModel.PinLeading

open Bg LiftUncutSmoothProof LiftFlatScore LocFreeMoment Filter
open scoped Matrix RealInnerProductSpace Topology

noncomputable section

variable {n L : ℕ} [NeZero L] (D : LiftStepData n L)

abbrev FineLabel := LiftLabel (Fine D) n
abbrev CoarseLabel := LiftLabel (Coarse D) n

@[expose] def ambientKernel (e : Sph n) (u : AmbientPair D) :
    Matrix (FineLabel D) (CoarseLabel D) ℝ :=
  Matrix.of fun a b => ambientUncut D e a b u

@[expose] def ambientAlong (e : Sph n) (a : CoarseLabel D)
    (f : AmbientPair D → ℝ) (u : AmbientPair D) : ℝ :=
  (∑ i : FineLabel D, ambientKernel D e u i a *
    rotDeriv (Sum.inl i.1) (planeGenerator i.2) f u) +
    rotDeriv (Sum.inr a.1) (planeGenerator a.2) f u

@[expose] def ambientPin (e : Sph n) (V : Config (Coarse D) n)
    (S : PinSource (Coarse D) n) (u : AmbientPair D) : FineLabel D → ℝ :=
  match S with
  | .inl a => ambientKernel D e u *ᵥ pinVertical V (pinBasis a)
  | .inr (a,b) => fun i =>
    (ambientKernel D e u *ᵥ pinComm (pinBasis a) (pinBasis b)) i -
      pinComm (fun j => ambientKernel D e u j a) (fun j => ambientKernel D e u j b) i +
      ambientAlong D e a (fun u => ambientKernel D e u i b) u -
      ambientAlong D e b (fun u => ambientKernel D e u i a) u

private theorem basis_mul {I J : Type} [Fintype J] (U : Matrix I J ℝ) (a : J) :
    U *ᵥ pinBasis a = fun i => U i a := by
  classical
  ext i
  simp [pinBasis, Matrix.mulVec_single, Matrix.col]

open Classical in
/-- Equality of the basis derivative on the spin product with the derivative of a
local ambient trace, for the input slot. -/
theorem left_trace_deriv {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y]
    (q : Config X n) (V : Config Y n) (a : LiftLabel X n)
    (f : ((X ⊕ Y) → Amb n) → ℝ) (F : Config X n → Config Y n → ℝ)
    (hf : DifferentiableAt ℝ f (ambientConfig (Sum.elim q V)))
    (he : ∀ᶠ p in 𝓝 (Sum.elim q V), f (ambientConfig p) =
      F (p ∘ Sum.inl) (p ∘ Sum.inr)) :
    liftBasisDeriv a (fun q => F q V) q = rotDeriv (Sum.inl a.1) (planeGenerator a.2)
      f (ambientConfig (Sum.elim q V)) := by
  classical
  let R := planeGenerator a.2
  have hR : SpinSkew R := spinGenerator_skew _ _
  let p := Sum.elim q V
  let path := fun t => rotateSite (Sum.inl a.1) R hR t p
  have hf' : DifferentiableAt ℝ f (ambientConfig (rotateSite (Sum.inl a.1) R hR 0 p)) := by
    rw [rotateSite_zero]
    exact hf
  have hd := (hf'.hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_ambientRotate (Sum.inl a.1) R hR p))
  rw [rotateSite_zero] at hd
  have hs : siteGenerator (Sum.inl a.1) R (ambientConfig p) =
      Function.update (fun _ => 0) (Sum.inl a.1) (R (p (Sum.inl a.1))) := by
    ext i k
    by_cases hi : i = Sum.inl a.1
    · subst i
      simp [siteGenerator, ambientConfig]
    · simp [siteGenerator, ambientConfig, hi]
  have hpath : ContinuousAt path 0 := by
    apply continuousAt_pi.mpr
    intro i
    rw [ContinuousAt, tendsto_subtype_rng]
    exact (continuous_apply i).continuousAt.comp
      (hasDerivAt_ambientRotate (Sum.inl a.1) R hR p).continuousAt
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), f (ambientConfig (path t)) =
      F (rotateSite a.1 R hR t q) V := by
    have h0 : path 0 = p := rotateSite_zero _ _ _ _
    change ∀ᶠ v in 𝓝 p, f (ambientConfig v) = F (v ∘ Sum.inl) (v ∘ Sum.inr) at he
    change ∀ᶠ v in 𝓝 p, f (ambientConfig v) = F (v ∘ Sum.inl) (v ∘ Sum.inr) at he
    have he' : ∀ᶠ v in 𝓝 (path 0), f (ambientConfig v) = F (v ∘ Sum.inl) (v ∘ Sum.inr) :=
      h0.symm ▸ he
    filter_upwards [hpath he'] with t ht
    rw [ht]
    congr 1
    · funext i
      by_cases hi : i = a.1
      · subst i
        apply Subtype.ext
        simp [path, p, rotateSite_apply]
      · dsimp only [path, Function.comp_apply]
        rw [rotateSite_of_ne, rotateSite_of_ne]
        · rfl
        · exact hi
        · simpa using hi
    · funext i
      dsimp only [path, Function.comp_apply]
      rw [rotateSite_of_ne]
      · rfl
      · simp
  unfold liftBasisDeriv
  apply locWordDeriv_eq_of_hasDeriv _ _ hR
  rw [← EventuallyEq.hasDerivAt_iff hev]
  unfold rotDeriv
  rw [hs]
  convert hd using 1
  · rfl
  apply congrArg (fderiv ℝ f (ambientConfig p))
  funext i
  by_cases hi : i = Sum.inl a.1 <;> simp [hi]

open Classical in
/-- The corresponding local trace formula for the output slot. -/
theorem right_trace_deriv {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y]
    (q : Config X n) (V : Config Y n) (a : LiftLabel Y n)
    (f : ((X ⊕ Y) → Amb n) → ℝ) (F : Config X n → Config Y n → ℝ)
    (hf : DifferentiableAt ℝ f (ambientConfig (Sum.elim q V)))
    (he : ∀ᶠ p in 𝓝 (Sum.elim q V), f (ambientConfig p) =
      F (p ∘ Sum.inl) (p ∘ Sum.inr)) :
    liftBasisDeriv a (F q) V = rotDeriv (Sum.inr a.1) (planeGenerator a.2)
      f (ambientConfig (Sum.elim q V)) := by
  classical
  let R := planeGenerator a.2
  have hR : SpinSkew R := spinGenerator_skew _ _
  let p := Sum.elim q V
  let path := fun t => rotateSite (Sum.inr a.1) R hR t p
  have hf' : DifferentiableAt ℝ f (ambientConfig (rotateSite (Sum.inr a.1) R hR 0 p)) := by
    rw [rotateSite_zero]
    exact hf
  have hd := (hf'.hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_ambientRotate (Sum.inr a.1) R hR p))
  rw [rotateSite_zero] at hd
  have hs : siteGenerator (Sum.inr a.1) R (ambientConfig p) =
      Function.update (fun _ => 0) (Sum.inr a.1) (R (p (Sum.inr a.1))) := by
    ext i k
    by_cases hi : i = Sum.inr a.1
    · subst i
      simp [siteGenerator, ambientConfig]
    · simp [siteGenerator, ambientConfig, hi]
  have hpath : ContinuousAt path 0 := by
    apply continuousAt_pi.mpr
    intro i
    rw [ContinuousAt, tendsto_subtype_rng]
    exact (continuous_apply i).continuousAt.comp
      (hasDerivAt_ambientRotate (Sum.inr a.1) R hR p).continuousAt
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), f (ambientConfig (path t)) =
      F q (rotateSite a.1 R hR t V) := by
    have h0 : path 0 = p := rotateSite_zero _ _ _ _
    have he' : ∀ᶠ v in 𝓝 (path 0), f (ambientConfig v) = F (v ∘ Sum.inl) (v ∘ Sum.inr) :=
      h0.symm ▸ he
    filter_upwards [hpath he'] with t ht
    rw [ht]
    congr 1
    · funext i
      dsimp only [path, Function.comp_apply]
      rw [rotateSite_of_ne]
      · rfl
      · simp
    · funext i
      by_cases hi : i = a.1
      · subst i
        apply Subtype.ext
        simp [path, p, rotateSite_apply]
      · dsimp only [path, Function.comp_apply]
        rw [rotateSite_of_ne, rotateSite_of_ne]
        · rfl
        · exact hi
        · simpa using hi
  unfold liftBasisDeriv
  apply locWordDeriv_eq_of_hasDeriv _ _ hR
  rw [← EventuallyEq.hasDerivAt_iff hev]
  unfold rotDeriv
  rw [hs]
  convert hd using 1
  · rfl
  apply congrArg (fderiv ℝ f (ambientConfig p))
  funext i
  by_cases hi : i = Sum.inr a.1 <;> simp [hi]

theorem ambientKernel_trace (e : Sph n) (hr : RawReady D)
    (q : Config (Fine D) n) (V : Config (Coarse D) n)
    (hV : ∀ j, 0 < inner ℝ (e : Amb n) (V j : Amb n))
    (hq : ∀ x, 0 < inner ℝ (V (D.chart.parent x) : Amb n) (q x : Amb n)) :
    ambientKernel D e (ambientConfig (Sum.elim q V)) = D.uncut q V := by
  ext i j
  exact ambientUncut_trace D hr e i j (Sum.elim q V) hV hq

theorem ambientKernel_eventually (e : Sph n) (hr : RawReady D)
    (q : Config (Fine D) n) (V : Config (Coarse D) n)
    (hV : ∀ j, 0 < inner ℝ (e : Amb n) (V j : Amb n))
    (hq : ∀ x, 0 < inner ℝ (V (D.chart.parent x) : Amb n) (q x : Amb n)) :
    ∀ᶠ p in 𝓝 (Sum.elim q V), ambientKernel D e (ambientConfig p) =
      D.uncut (p ∘ Sum.inl) (p ∘ Sum.inr) := by
  have hsite (i : JointSite D) :
      Continuous (fun v : Config (JointSite D) n => (v i : Amb n)) :=
    continuous_subtype_val.comp (continuous_apply i)
  have hV' (j : Coarse D) : ∀ᶠ v in 𝓝 (Sum.elim q V), 0 <
      inner ℝ (e : Amb n) (v (Sum.inr j) : Amb n) :=
    (continuous_const.inner (hsite _)).continuousAt.eventually (lt_mem_nhds (hV j))
  have hq' (i : Fine D) : ∀ᶠ v in 𝓝 (Sum.elim q V), 0 <
      inner ℝ (v (Sum.inr (D.chart.parent i)) : Amb n) (v (Sum.inl i) : Amb n) :=
    ((hsite _).inner (hsite _)).continuousAt.eventually (lt_mem_nhds (hq i))
  filter_upwards [Filter.eventually_all.mpr hV', Filter.eventually_all.mpr hq'] with v hv hqv
  ext i j
  exact ambientUncut_trace D hr e i j v hv hqv

open Classical in
theorem basis_along_trace {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y]
    (q : Config X n) (V : Config Y n) (a : LiftLabel Y n)
    (U : LiftKernel X Y n) (F : Config X n → Config Y n → ℝ)
    (f : ((X ⊕ Y) → Amb n) → ℝ)
    (hsm : DifferentiableAt ℝ f (ambientConfig (Sum.elim q V)))
    (hev : ∀ᶠ p in 𝓝 (Sum.elim q V), f (ambientConfig p) =
      F (p ∘ Sum.inl) (p ∘ Sum.inr)) :
    (∑ i : LiftLabel X n, U q V i a *
      rotDeriv (Sum.inl i.1) (planeGenerator i.2) f (ambientConfig (Sum.elim q V))) +
      rotDeriv (Sum.inr a.1) (planeGenerator a.2) f (ambientConfig (Sum.elim q V)) =
      liftAlong U (pinBasis a) F q V := by
  rw [liftAlong, basis_mul]
  simp only [left_trace_deriv q V _ f F hsm hev |>.symm,
    right_trace_deriv q V a f F hsm hev |>.symm]
  congr 1
  simp [pinBasis, Pi.single_apply]

theorem ambientAlong_trace (e : Sph n) (hr : RawReady D)
    (q : Config (Fine D) n) (V : Config (Coarse D) n)
    (hV : ∀ j, 0 < inner ℝ (e : Amb n) (V j : Amb n))
    (hq : ∀ x, 0 < inner ℝ (V (D.chart.parent x) : Amb n) (q x : Amb n))
    (i : FineLabel D) (a b : CoarseLabel D)
    (hsm : DifferentiableAt ℝ (fun u => ambientKernel D e u i b)
      (ambientConfig (Sum.elim q V))) :
    ambientAlong D e a (fun u => ambientKernel D e u i b) (ambientConfig (Sum.elim q V)) =
      liftAlong D.uncut (pinBasis a) (fun q V => D.uncut q V i b) q V := by
  rw [ambientAlong, ambientKernel_trace D e hr q V hV hq]
  exact basis_along_trace q V a D.uncut (fun q V => D.uncut q V i b) _ hsm
    ((ambientKernel_eventually D e hr q V hV hq).mono
      fun p hp => congrArg (fun M => M i b) hp)

theorem ambientPin_trace (e : Sph n) (hr : RawReady D)
    (q : Config (Fine D) n) (V : Config (Coarse D) n)
    (hV : ∀ j, 0 < inner ℝ (e : Amb n) (V j : Amb n))
    (hq : ∀ x, 0 < inner ℝ (V (D.chart.parent x) : Amb n) (q x : Amb n))
    (hsm : ∀ i j, DifferentiableAt ℝ (fun u => ambientKernel D e u i j)
      (ambientConfig (Sum.elim q V)))
    (S : PinSource (Coarse D) n) :
    ambientPin D e V S (ambientConfig (Sum.elim q V)) = pinSource D.uncut q V S := by
  classical
  have he := ambientKernel_trace D e hr q V hV hq
  cases S with
  | inl a => simp only [ambientPin, pinSource, he]
  | inr pair =>
    rcases pair with ⟨a,b⟩
    ext i
    simp only [ambientPin, pinSource, pinBracket, basis_mul]
    rw [ambientAlong_trace D e hr q V hV hq i a b (hsm i b),
      ambientAlong_trace D e hr q V hV hq i b a (hsm i a), he]

private theorem generator_smooth {X E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E → LiftLabel X n → ℝ} {u : E}
    (hA : ∀ a, ContDiffAt ℝ (⊤ : ENat) (fun v => A v a) u) (x : X) :
    ContDiffAt ℝ (⊤ : ENat) (fun v => liftGenerator (A v) x) u := by
  unfold liftGenerator
  exact ContDiffAt.sum fun j _ => (hA (x,j)).smul contDiffAt_const

private theorem comm_smooth {X E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : E → LiftLabel X n → ℝ} {u : E}
    (hA : ∀ a, ContDiffAt ℝ (⊤ : ENat) (fun v => A v a) u)
    (hB : ∀ a, ContDiffAt ℝ (⊤ : ENat) (fun v => B v a) u) (a : LiftLabel X n) :
    ContDiffAt ℝ (⊤ : ENat) (fun v => pinComm (A v) (B v) a) u := by
  have h₁ := generator_smooth hA a.1
  have h₂ := generator_smooth hB a.1
  have h := (h₁.clm_comp h₂).sub (h₂.clm_comp h₁)
  unfold pinComm liftPlaneCoord spinMatrix
  exact (EuclideanSpace.proj (𝕜 := ℝ) a.2.1.2).contDiff.contDiffAt.comp u
    (h.clm_apply (contDiffAt_const (c := EuclideanSpace.single a.2.1.1 1)))

/-- Smoothness of the ambient source at every point where the lift columns are smooth. -/
theorem ambientPin_smooth (e : Sph n) (V : Config (Coarse D) n)
    (u : AmbientPair D) (S : PinSource (Coarse D) n)
    (h : ∀ i j, ContDiffAt ℝ (⊤ : ENat) (fun v => ambientKernel D e v i j) u)
    (i : FineLabel D) :
    ContDiffAt ℝ (⊤ : ENat) (fun v => ambientPin D e V S v i) u := by
  classical
  have hm (a : CoarseLabel D → ℝ) :
      ContDiffAt ℝ (⊤ : ENat) (fun v => (ambientKernel D e v *ᵥ a) i) u :=
    ContDiffAt.sum fun j _ => (h i j).mul contDiffAt_const
  have halong (a b : CoarseLabel D) :
      ContDiffAt ℝ (⊤ : ENat) (ambientAlong D e a (fun v => ambientKernel D e v i b)) u := by
    have hd := (h i b).fderiv_right (by simp :
      ((⊤ : ENat) : WithTop ENat) + 1 ≤ (⊤ : ENat))
    have hrot (j : JointSite D) (τ : RotPlane n) :
        ContDiffAt ℝ (⊤ : ENat)
          (rotDeriv j (planeGenerator τ) (fun v => ambientKernel D e v i b)) u :=
      hd.clm_apply (siteGenerator j (planeGenerator τ)).contDiff.contDiffAt
    exact (ContDiffAt.sum fun j _ => (h j a).mul (hrot (Sum.inl j.1) j.2)).add
      (hrot (Sum.inr a.1) a.2)
  cases S with
  | inl a => exact hm _
  | inr pair =>
    rcases pair with ⟨a,b⟩
    exact (((hm _).sub (comm_smooth (fun j => h j a) (fun j => h j b) i)).add
      (halong a b)).sub (halong b a)

theorem planeCoord_bound (a : RotPlane n) (R : Amb n →L[ℝ] Amb n) :
    |liftPlaneCoord a R| ≤ ‖R‖ := by
  change ‖R (EuclideanSpace.single a.1.1 1) a.1.2‖ ≤ _
  exact (PiLp.norm_apply_le _ _).trans ((R.le_opNorm _).trans (by simp))

theorem generator_bound {X : Type} (A : LiftLabel X n → ℝ) (x : X) (K : ℝ)
    (h : ∀ a, |A a| ≤ K) :
    ‖liftGenerator A x‖ ≤ Fintype.card (RotPlane n) * K := by
  unfold liftGenerator
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j : RotPlane n, K := Finset.sum_le_sum fun j _ => by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (abs_nonneg _) (LiftSource.plane_norm_le j)).trans (h _)
    _ = _ := by simp

theorem comm_bound {X : Type} (A B : LiftLabel X n → ℝ) (a : LiftLabel X n) (K T : ℝ)
    (hK : 0 ≤ K) (hT : 0 ≤ T) (hA : ∀ a, |A a| ≤ K) (hB : ∀ a, |B a| ≤ T) :
    |pinComm A B a| ≤ 2 * (Fintype.card (RotPlane n) : ℝ)^2 * K*T := by
  unfold pinComm
  refine (planeCoord_bound _ _).trans ((norm_sub_le _ _).trans ?_)
  have h₁ := generator_bound A a.1 K hA
  have h₂ := generator_bound B a.1 T hB
  calc
    _ ≤ ‖liftGenerator A a.1‖ * ‖liftGenerator B a.1‖ +
      ‖liftGenerator B a.1‖ * ‖liftGenerator A a.1‖ :=
      add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ ≤ (Fintype.card (RotPlane n)*K)*(Fintype.card (RotPlane n)*T) +
      (Fintype.card (RotPlane n)*T)*(Fintype.card (RotPlane n)*K) := by gcongr
    _ = _ := by ring

theorem basis_bound {X : Type} (a i : X) : |pinBasis a i| ≤ 1 := by
  classical
  by_cases h : i = a <;> simp [pinBasis, h]

theorem vertical_bound {X : Type} (q : Config X n) (A : LiftLabel X n → ℝ)
    (i : LiftLabel X n) (K : ℝ) (hK : 0 ≤ K) (hA : ∀ a, |A a| ≤ K) :
    |pinVertical q A i| ≤ (1+2*n) * Fintype.card (RotPlane n) * K := by
  let R := Bg.spinMatrix (liftGenerator A i.1)
  let v : Amb n := q i.1
  let B := (Fintype.card (RotPlane n) : ℝ) * K
  have hB : 0 ≤ B := by positivity
  have hv (j : Fin n) : |v j| ≤ 1 :=
    (PiLp.norm_apply_le v j).trans (by simp [v])
  have hR (j k : Fin n) : |R j k| ≤ B := by
    change ‖liftGenerator A i.1 (EuclideanSpace.single k 1) j‖ ≤ B
    exact (PiLp.norm_apply_le _ _).trans (((liftGenerator A i.1).le_opNorm _).trans
      (by simpa using generator_bound A i.1 K hA))
  have hRv (j : Fin n) : |(R *ᵥ v) j| ≤ n*B := by
    change |∑ k : Fin n, R j k * v k| ≤ _
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _k : Fin n, B := Finset.sum_le_sum fun k _ => by
        rw [abs_mul]
        exact (mul_le_mul (hR j k) (hv k) (abs_nonneg _) hB).trans_eq (mul_one _)
      _ = _ := by simp
  change |(R - (Matrix.vecMulVec (R *ᵥ v) v - Matrix.vecMulVec v (R *ᵥ v)))
    i.2.1.2 i.2.1.1| ≤ _
  simp only [Matrix.sub_apply, Matrix.vecMulVec_apply]
  have ht₁ : |(R *ᵥ v) i.2.1.2 * v i.2.1.1| ≤ n*B := by
    rw [abs_mul]
    exact (mul_le_mul (hRv _) (hv _) (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
  have ht₂ : |v i.2.1.2 * (R *ᵥ v) i.2.1.1| ≤ n*B := by
    rw [abs_mul]
    exact (mul_le_mul (hv _) (hRv _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  linarith [abs_sub (R i.2.1.2 i.2.1.1) ((R *ᵥ v) i.2.1.2 * v i.2.1.1 -
      v i.2.1.2 * (R *ᵥ v) i.2.1.1), abs_sub ((R *ᵥ v) i.2.1.2 * v i.2.1.1)
      (v i.2.1.2 * (R *ᵥ v) i.2.1.1), hR i.2.1.2 i.2.1.1]

open Classical in
theorem rotation_bound {I : Type} [Fintype I] [DecidableEq I]
    (p : Config I n) (f : (I → Amb n) → ℝ) (K : ℝ)
    (h : LiftFlatScore.JetAt 1 f (ambientConfig p) K) (i : I) (τ : RotPlane n) :
    |rotDeriv i (planeGenerator τ) f (ambientConfig p)| ≤ K := by
  unfold rotDeriv
  have hder := h.norm_le 1 (by decide)
  rw [norm_iteratedFDeriv_one] at hder
  have hsite : ‖siteGenerator i (planeGenerator τ) (ambientConfig p)‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro j
    by_cases hji : j = i
    · subst j
      simpa [siteGenerator, ambientConfig] using
        ((planeGenerator τ).le_opNorm (p i : Amb n)).trans
          (by simpa using LiftSource.plane_norm_le τ)
    · simp [siteGenerator, hji]
  exact ((fderiv ℝ f (ambientConfig p)).le_opNorm _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hsite).trans hder)

private theorem mulVec_bound {I J : Type} [Fintype J] (U : Matrix I J ℝ)
    (v : J → ℝ) (i : I) (B K : ℝ) (hB : 0 ≤ B)
    (hU : ∀ j, |U i j| ≤ B) (hv : ∀ j, |v j| ≤ K) :
    |(U *ᵥ v) i| ≤ Fintype.card J * B * K := by
  change |∑ j, U i j * v j| ≤ _
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j : J, B*K := Finset.sum_le_sum fun j _ => by
      rw [abs_mul]
      exact mul_le_mul (hU j) (hv j) (abs_nonneg _) hB
    _ = _ := by simp; ring

theorem ambientPin_bound (e : Sph n) (q : Config (Fine D) n) (V : Config (Coarse D) n)
    (R : ℝ) (hR : 1 ≤ R) (hn : (n : ℝ) ≤ R)
    (hplanes : (Fintype.card (RotPlane n) : ℝ) ≤ R)
    (hfine : (Fintype.card (FineLabel D) : ℝ) ≤ R)
    (hcoarse : (Fintype.card (CoarseLabel D) : ℝ) ≤ R)
    (h : ∀ i j, LiftFlatScore.JetAt 1 (fun v => ambientKernel D e v i j)
      (ambientConfig (Sum.elim q V)) R)
    (S : PinSource (Coarse D) n) (i : FineLabel D) :
    |ambientPin D e V S (ambientConfig (Sum.elim q V)) i| ≤ 8*R^4 := by
  classical
  let u := ambientConfig (Sum.elim q V)
  let U := ambientKernel D e u
  have hU (i j) : |U i j| ≤ R := by
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using (h i j).norm_le 0 (by decide)
  have hrot (i : FineLabel D) (b : CoarseLabel D) (j : JointSite D) (τ : RotPlane n) :
      |rotDeriv j (planeGenerator τ) (fun u => ambientKernel D e u i b) u| ≤ R :=
    rotation_bound _ _ R (h i b) j τ
  have halong (a b : CoarseLabel D) :
      |ambientAlong D e a (fun v => ambientKernel D e v i b) u| ≤ R^3 + R := by
    unfold ambientAlong
    refine (abs_add_le _ _).trans (add_le_add ?_ (hrot _ _ _ _))
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _j : FineLabel D, R*R := Finset.sum_le_sum fun j _ => by
        rw [abs_mul]
        exact mul_le_mul (hU _ _) (hrot _ _ _ _) (abs_nonneg _) (by linarith)
      _ = Fintype.card (FineLabel D) * (R*R) := by simp
      _ ≤ R*(R*R) := mul_le_mul_of_nonneg_right hfine (by positivity)
      _ = _ := by ring
  have hR₄ : R ≤ R^4 := le_self_pow₀ hR (by decide)
  have hR₃ : R^3 ≤ R^4 := pow_le_pow_right₀ hR (by decide)
  cases S with
  | inl a =>
    change |(U *ᵥ pinVertical V (pinBasis a)) i| ≤ _
    have hV (j : CoarseLabel D) : |pinVertical V (pinBasis a) j| ≤ (1+2*n) *
        Fintype.card (RotPlane n) * 1 :=
      vertical_bound V (pinBasis a) j 1 zero_le_one (basis_bound a)
    calc
      _ ≤ Fintype.card (CoarseLabel D) * R * ((1+2*n)*Fintype.card (RotPlane n)*1) :=
        mulVec_bound U _ i R _ (by linarith) (hU i) hV
      _ ≤ R*R*((3*R)*R*1) := by
        gcongr
        linarith
      _ ≤ _ := by nlinarith
  | inr pair =>
    rcases pair with ⟨a,b⟩
    have h₁ : |(U *ᵥ pinComm (pinBasis a) (pinBasis b)) i| ≤ 2*R^4 := by
      refine (mulVec_bound U _ i R _ (by linarith) (hU i) fun j =>
        comm_bound _ _ j 1 1 zero_le_one zero_le_one (basis_bound a) (basis_bound b)).trans ?_
      calc
        _ ≤ R*R*(2*R^2*1*1) := by gcongr
        _ = _ := by ring
    have h₂ : |pinComm (fun j => U j a) (fun j => U j b) i| ≤ 2*R^4 := by
      refine (comm_bound _ _ i R R (by linarith) (by linarith)
        (fun j => hU j a) (fun j => hU j b)).trans ?_
      calc
        _ ≤ 2*R^2*R*R := by gcongr
        _ = _ := by ring
    change |(U *ᵥ pinComm (pinBasis a) (pinBasis b)) i -
      pinComm (fun j => U j a) (fun j => U j b) i +
      ambientAlong D e a (fun v => ambientKernel D e v i b) u -
      ambientAlong D e b (fun v => ambientKernel D e v i a) u| ≤ _
    have h₃ := halong a b
    have h₄ := halong b a
    have ha := abs_sub ((U *ᵥ pinComm (pinBasis a) (pinBasis b)) i)
      (pinComm (fun j => U j a) (fun j => U j b) i)
    have hb := abs_add_le ((U *ᵥ pinComm (pinBasis a) (pinBasis b)) i -
      pinComm (fun j => U j a) (fun j => U j b) i)
      (ambientAlong D e a (fun v => ambientKernel D e v i b) u)
    have hc := abs_sub ((U *ᵥ pinComm (pinBasis a) (pinBasis b)) i -
      pinComm (fun j => U j a) (fun j => U j b) i +
      ambientAlong D e a (fun v => ambientKernel D e v i b) u)
      (ambientAlong D e b (fun v => ambientKernel D e v i a) u)
    linarith

end

end SigmaModel.PinLeading

