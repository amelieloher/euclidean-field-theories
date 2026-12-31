module

public import SigmaModel.Proofs.Point.Telescope.Smooth
public import SigmaModel.Proofs.Loc.History.Bayes

/-! The one-step adjoint identity for PointAdjointTelescope, L7547–L7556. -/

public section

open MeasureTheory
open scoped ENNReal Matrix

namespace SigmaModel.PointTelescope

open Bg Tools
noncomputable section

variable {G H : Type} [Fintype G] [Fintype H] {n : ℕ}

structure KernelCOne (U : LiftKernel G H n) where
  extension : ((G → Amb n) × (H → Amb n)) → Matrix (LiftLabel G n) (LiftLabel H n) ℝ
  smooth : ∀ x y, ContDiff ℝ 1 (fun p => extension p x y)
  trace : ∀ q v x y, extension (ambientConfig q, ambientConfig v) x y = U q v x y

theorem kernelCOne_nonempty {U : LiftKernel G H n}
    (hU : ∀ a d, ∃ V : ((G ⊕ H) → Amb n) → ℝ,
      SpinCOne V ∧ ∀ q p, U q p a d =
        V (Sum.elim (fun x => (q x : Amb n)) fun x => (p x : Amb n))) :
    Nonempty (KernelCOne U) := by
  choose f hf he using kernel_extension hU
  exact ⟨⟨fun p a d => f a d p, hf, fun q p a d => he a d q p⟩⟩

namespace KernelCOne

variable {U : LiftKernel G H n} (K : KernelCOne U)

include K

theorem continuous_coeff (a : LiftLabel G n) (d : LiftLabel H n) :
    Continuous (fun z : Config G n × Config H n => U z.1 z.2 a d) := by
  have h := (K.smooth a d).continuous.comp
    ((LocDerivative.ambientConfig_continuous.comp continuous_fst).prodMk
      (LocDerivative.ambientConfig_continuous.comp continuous_snd))
  simpa only [Function.comp_def, K.trace] using h

theorem mulVec_smooth (a : LiftLabel G n) (c : LiftLabel H n → ℝ) :
    ContDiff ℝ 1 (fun p => (K.extension p *ᵥ c) a) := by
  unfold Matrix.mulVec dotProduct
  exact ContDiff.sum fun d _ => (K.smooth a d).mul contDiff_const

theorem mulVec_trace (q : Config G n) (v : Config H n)
    (c : LiftLabel H n → ℝ) (a : LiftLabel G n) :
    (K.extension (ambientConfig q, ambientConfig v) *ᵥ c) a = (U q v *ᵥ c) a := by
  simp only [Matrix.mulVec, dotProduct, K.trace]

theorem coeffDeriv_eq (q : Config G n) (v : Config H n)
    (c : LiftLabel H n → ℝ) (a : LiftLabel G n) :
    liftBasisDeriv a (fun p => (U p v *ᵥ c) a) q =
      ∑ d, c d * liftBasisDeriv a (fun p => U p v a d) q := by
  classical
  have h (d : LiftLabel H n) : Differentiable ℝ
      (fun p : G → Amb n => K.extension (p, ambientConfig v) a d) :=
    ((K.smooth a d).comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)
  rw [show (fun p => (U p v *ᵥ c) a) =
    fun p => (K.extension (ambientConfig p, ambientConfig v) *ᵥ c) a from
      funext fun p => (K.mulVec_trace p v c a).symm]
  rw [liftBasisDeriv_eq_rotDeriv a
    (F := fun p => (K.extension (p, ambientConfig v) *ᵥ c) a)
    (((K.mulVec_smooth a c).comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp))]
  have e (d : LiftLabel H n) : liftBasisDeriv a (fun p => U p v a d) q =
      rotDeriv a.1 (planeGenerator a.2) (fun p => K.extension (p, ambientConfig v) a d)
        (ambientConfig q) := by
    rw [show (fun p => U p v a d) =
      fun p => K.extension (ambientConfig p, ambientConfig v) a d from
      funext fun p => (K.trace p v a d).symm]
    exact liftBasisDeriv_eq_rotDeriv a (h d) q
  simp_rw [e, rotDeriv]
  change fderiv ℝ (fun p : G → Amb n =>
    ∑ d, K.extension (p, ambientConfig v) a d * c d) (ambientConfig q) _ = _
  rw [show (fun p : G → Amb n => ∑ d, K.extension (p, ambientConfig v) a d * c d) =
      ∑ d, (fun p : G → Amb n => K.extension (p, ambientConfig v) a d * c d) from
    funext fun _ => by simp]
  rw [fderiv_sum (fun d _ => ((h d).mul_const (c d)).differentiableAt)]
  simp only [sum_apply]
  apply Finset.sum_congr rfl
  intro d _
  rw [fderiv_mul_const (h d).differentiableAt]
  simp

/-- The defect is a continuous linear expression in the frozen outgoing coefficients. -/
theorem error_eq_sum (D : Config G n → Config H n → ℝ)
    (c : LiftLabel H n → ℝ) (q : Config G n) (v : Config H n) :
    liftJointDiv D U c q v =
      ∑ d, c d * (∑ a, (U q v a d * liftBasisDeriv a (fun p => D p v) q -
        liftBasisDeriv a (fun p => U p v a d) q) + liftBasisDeriv d (D q) v) := by
  unfold liftJointDiv liftDiv
  simp_rw [K.coeffDeriv_eq]
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (LiftLabel G n)))]
  rw [Finset.sum_comm (f := fun a d => c d * liftBasisDeriv a (fun p => U p v a d) q)]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  simp only [mul_add, mul_sub, Finset.mul_sum]
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  ring

end KernelCOne

/-- A rotation pairing for a smooth test on one spin product. -/
@[expose] def testDeriv (F : Config G n → ℝ) (q : Config G n) (c : LiftLabel G n → ℝ) : ℝ :=
  ∑ a, c a * liftBasisDeriv a F q

theorem testDeriv_fderiv (F : (G → Amb n) → ℝ)
    (hF : Differentiable ℝ F) (q : Config G n) (c : LiftLabel G n → ℝ) :
    testDeriv (fun q => F (ambientConfig q)) q c =
      fderiv ℝ F (ambientConfig q) (fun x => liftGenerator c x (q x)) := by
  classical
  unfold testDeriv
  simp_rw [liftBasisDeriv_eq_rotDeriv _ hF, rotDeriv, ← smul_eq_mul, ← map_smul, ← map_sum]
  congr 1
  funext x
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_apply, siteGenerator, liftGenerator, sum_apply]
  rw [Finset.sum_eq_single x]
  · simp [ambientConfig]
  · intro y _ hy
    apply Finset.sum_eq_zero
    intro τ _
    simp [Pi.single_eq_of_ne (Ne.symm hy)]
  · simp

theorem continuous_testDeriv_coeff (F : (G → Amb n) → ℝ) (hF : ContDiff ℝ 1 F)
    (a : LiftLabel G n) :
    Continuous (liftBasisDeriv a (fun q => F (ambientConfig q))) := by
  classical
  simp_rw [show liftBasisDeriv a (fun q => F (ambientConfig q)) =
      fun q => rotDeriv a.1 (planeGenerator a.2) F (ambientConfig q) from
    funext (liftBasisDeriv_eq_rotDeriv a (hF.differentiable (by simp)))]
  exact ((hF.continuous_fderiv one_ne_zero).clm_apply
    (siteGenerator a.1 (planeGenerator a.2)).continuous).comp
      LocDerivative.ambientConfig_continuous

theorem step_identity {X : TorusChain} (g : ℕ → StepGrid) (C : ℕ → ℝ)
    (b : ℕ → ℝ) (β : ℝ) (k : ℕ) (hn : 2 ≤ n)
    (hr : ∀ j < k + 1, (g j).IsRegular C ∧ 0 < b j)
    {U : LiftKernel (X.Grp k) (X.Grp (k+1)) n} (K : KernelCOne U)
    (F : (X.Grp k → Amb n) → ℝ) (hF : ContDiff ℝ (⊤ : ENat) F)
    (E : (X.Grp (k+1) → Amb n) → ℝ)
    (hE : ∀ a V, liftBasisDeriv a (fun v => E (ambientConfig v)) V =
      ∫ q, -liftBasisDeriv a (X.liftReverseAction g b β k q) V *
        F (ambientConfig q) ∂X.locBelow g b β k V)
    (c : LiftLabel (X.Grp (k+1)) n → ℝ) (V : Config (X.Grp (k+1)) n) :
    let π := X.locBelow g b β k V
    (∫ q, testDeriv (fun q => F (ambientConfig q)) q (U q V *ᵥ c) -
      X.liftError g b β k U c q V * F (ambientConfig q) ∂π) =
      testDeriv (fun v => E (ambientConfig v)) V c := by
  intro π
  let : CompactSpace (Sph n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let B := LocHistoryProof.bayesKernel (n := n) X g b β k
  let : ProbabilityTheory.IsMarkovKernel B :=
    LocHistoryProof.bayes_markov X g b β BlockKernel.proof C hn hr k (by omega)
  let : IsProbabilityMeasure π := by
    change IsProbabilityMeasure (X.locBelow g b β k V)
    rw [← LocHistoryProof.bayes_eq_below X g b β BlockKernel.proof C hn hr k (by omega) V]
    exact inferInstanceAs (IsProbabilityMeasure (B V))
  let A := X.liftReverseAction (n := n) g b β k
  let f := fun q : Config (X.Grp k) n => F (ambientConfig q)
  let L (a : LiftLabel (X.Grp k) n) q := (U q V *ᵥ c) a * liftBasisDeriv a f q
  let M (a : LiftLabel (X.Grp k) n) q := ((U q V *ᵥ c) a *
    liftBasisDeriv a (fun p => A p V) q - liftBasisDeriv a (fun p => (U p V *ᵥ c) a) q) * f q
  let R (a : LiftLabel (X.Grp (k+1)) n) q := c a *
    (-liftBasisDeriv a (A q) V * f q)
  have hA := LiftTwisted.reverse_smooth (n := n) hn X g C b β k hr
  obtain ⟨d, hd, ed⟩ := hA
  have hL (a) : Integrable (L a) π := by
    obtain ⟨hi, _, _⟩ := reverse_integral_by_parts hn X g C b β k hr V a.1
      (planeGenerator a.2) (LocFreeMoment.spinGenerator_skew _ _) f
      (fun q => (U q V *ᵥ c) a)
      ⟨F, hF.of_le (by simp), fun _ => rfl⟩
      ⟨fun p => (K.extension (p, ambientConfig V) *ᵥ c) a,
        (K.mulVec_smooth a c).comp (contDiff_id.prodMk contDiff_const),
        fun q => K.mulVec_trace q V c a⟩ 1
    simpa only [L, one_mul, liftBasisDeriv] using hi
  have hM (a) : Integrable (M a) π ∧ (∫ q, L a q ∂π) = ∫ q, M a q ∂π := by
    obtain ⟨_, hi, he⟩ := reverse_integral_by_parts hn X g C b β k hr V a.1
      (planeGenerator a.2) (LocFreeMoment.spinGenerator_skew _ _) f
      (fun q => (U q V *ᵥ c) a)
      ⟨F, hF.of_le (by simp), fun _ => rfl⟩
      ⟨fun p => (K.extension (p, ambientConfig V) *ᵥ c) a,
        (K.mulVec_smooth a c).comp (contDiff_id.prodMk contDiff_const),
        fun q => K.mulVec_trace q V c a⟩ 1
    exact ⟨by simpa only [M, one_mul, liftBasisDeriv] using hi,
      by simpa only [L, M, one_mul, liftBasisDeriv] using he⟩
  have hR (a) : Integrable (R a) π := by
    have hc := (trace_continuous_right_deriv (hd.of_le (by simp)) ed a).comp
      (continuous_id.prodMk (continuous_const (y := V)))
    have h : Continuous (R a) :=
      continuous_const.mul (hc.neg.mul (hF.continuous.comp
        LocDerivative.ambientConfig_continuous))
    exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have eq (q : Config (X.Grp k) n) :
      testDeriv f q (U q V *ᵥ c) - X.liftError g b β k U c q V * f q =
        (∑ a, L a q) - (∑ a, M a q) + ∑ a, R a q := by
    unfold testDeriv TorusChain.liftError liftJointDiv liftDiv
    simp only [L, M, R, A, Finset.sum_mul, add_mul, neg_mul, mul_neg,
      Finset.sum_neg_distrib]
    simp only [sub_mul, Finset.sum_sub_distrib]
    have e₁ : (∑ a, (U q V *ᵥ c) a *
        liftBasisDeriv a (fun p => A p V) q * f q) =
        ∑ a, f q * ((U q V *ᵥ c) a * liftBasisDeriv a (fun p => A p V) q) :=
      Finset.sum_congr rfl fun _ _ => by ring
    change _ = _
    simp only [A] at e₁
    rw [e₁]
    ring_nf
  change (∫ q, testDeriv f q (U q V *ᵥ c) -
    X.liftError g b β k U c q V * f q ∂π) = _
  simp_rw [eq]
  have hiL := integrable_finsetSum Finset.univ (fun a _ => hL a)
  have hiM := integrable_finsetSum Finset.univ (fun a _ => (hM a).1)
  have hiR := integrable_finsetSum Finset.univ (fun a _ => hR a)
  rw [integral_add (f := fun q => (∑ a, L a q) - ∑ a, M a q)
    (g := fun q => ∑ a, R a q) (hiL.sub hiM) hiR,
    integral_sub (f := fun q => ∑ a, L a q) (g := fun q => ∑ a, M a q) hiL hiM,
    integral_finsetSum _ (fun a _ => hL a),
    integral_finsetSum _ (fun a _ => (hM a).1),
    integral_finsetSum _ (fun a _ => hR a)]
  simp only [fun a => (hM a).2, sub_self, zero_add, R, integral_const_mul, testDeriv]
  apply Finset.sum_congr rfl
  intro a _
  rw [hE a V]

end
end SigmaModel.PointTelescope
