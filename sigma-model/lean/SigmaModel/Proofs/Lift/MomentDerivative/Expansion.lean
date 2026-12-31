module

public import SigmaModel.Statements.Lift.Moments
public import SigmaModel.Proofs.Tools.History.SmoothKernel
public import SigmaModel.Proofs.Loc.ActionDerivative.Ambient
public import SigmaModel.Proofs.Obs.Law.BlockKernel

/-! Multilinear expansion of the differentiated defect, L4117. -/

public section

open scoped Matrix
namespace SigmaModel.LiftMomentDerivativeAux

open Bg Tools
open Classical
noncomputable section

variable {G H : Type} [Fintype G] [Fintype H] {n : ℕ}

/-- Smooth ambient traces on the pair of spin products. -/
def Smooth (F : Config G n → Config H n → ℝ) : Prop :=
  ∃ f : ((G → Amb n) × (H → Amb n)) → ℝ, ContDiff ℝ (⊤ : ENat) f ∧
    ∀ q V, f (ambientConfig q, ambientConfig V) = F q V

theorem Smooth.continuous {F : Config G n → Config H n → ℝ} (hF : Smooth F) :
    Continuous (Function.uncurry F) := by
  obtain ⟨f, hf, ef⟩ := hF
  have he : Function.uncurry F =
      fun z => f (ambientConfig z.1, ambientConfig z.2) := funext fun z => (ef _ _).symm
  rw [he]
  exact hf.continuous.comp ((LocDerivative.ambientConfig_continuous.comp continuous_fst).prodMk
    (LocDerivative.ambientConfig_continuous.comp continuous_snd))

theorem Smooth.weightedSum {ι : Type*} [Fintype ι] {F : ι → Config G n → Config H n → ℝ}
    (hf : ∀ j, Smooth (F j)) (c : ι → ℝ) :
    Smooth (fun q V => ∑ j, c j * F j q V) := by
  choose f hs he using hf
  exact ⟨fun z => ∑ j, c j * f j z, ContDiff.sum fun j _ =>
    contDiff_const.mul (show ContDiff ℝ (⊤ : ENat) (f j) from hs j),
    fun q V => by simp only [he]⟩

private theorem Smooth.add {F K : Config G n → Config H n → ℝ}
    (hF : Smooth F) (hK : Smooth K) : Smooth (fun q V => F q V + K q V) := by
  obtain ⟨f, hf, ef⟩ := hF
  obtain ⟨k, hk, ek⟩ := hK
  exact ⟨fun z => f z + k z, hf.add hk, fun q V => by simp only [ef, ek]⟩

private theorem Smooth.sub {F K : Config G n → Config H n → ℝ}
    (hF : Smooth F) (hK : Smooth K) : Smooth (fun q V => F q V - K q V) := by
  obtain ⟨f, hf, ef⟩ := hF
  obtain ⟨k, hk, ek⟩ := hK
  exact ⟨fun z => f z - k z, hf.sub hk, fun q V => by simp only [ef, ek]⟩

private theorem Smooth.mul {F K : Config G n → Config H n → ℝ}
    (hF : Smooth F) (hK : Smooth K) : Smooth (fun q V => F q V * K q V) := by
  obtain ⟨f, hf, ef⟩ := hF
  obtain ⟨k, hk, ek⟩ := hK
  exact ⟨fun z => f z * k z, hf.mul hk, fun q V => by simp only [ef, ek]⟩

theorem reverse_smooth (hn : 2 ≤ n) (X : TorusChain) (g : ℕ → StepGrid)
    (A : ℕ → ℝ) (b : ℕ → ℝ) (β : ℝ) (i : ℕ)
    (hr : ∀ k < i + 1, (g k).IsRegular A ∧ 0 < b k) :
    Smooth (X.liftReverseAction (n := n) g b β i) := by
  open LocDerivative in
  obtain ⟨hs, hp⟩ := ambientDensity_smooth_pos (n := n)
    X BlockKernel.proof hn g b β A i (fun k hk => hr k (by omega))
  open LocDerivative in
  obtain ⟨hs', hp'⟩ := ambientDensity_smooth_pos (n := n) X BlockKernel.proof hn g b β A
    (i + 1) hr
  let Z := periodPartition (X.per 0).proj n β
  have hZ : 0 < Z := LocDerivative.partition_pos X (by omega) β
  let f := LocDerivative.ambientDensity (n := n) X g b β i
  let f' := LocDerivative.ambientDensity (n := n) X g b β (i + 1)
  let t := LocDerivative.ambientTransition (n := n) X (g i) (b i) i
  have ht := LocDerivative.ambientTransition_smooth (n := n) X BlockKernel.proof hn
    (hr i (by omega)).1 (hr i (by omega)).2 i
  have htp (p : (X.Grp (i+1) → Amb n) × (X.Grp i → Amb n)) : 0 < t p := by
    unfold t LocDerivative.ambientTransition
    exact Finset.prod_pos fun _ _ => LocDerivative.blockKernel_pos (by omega)
      (hr i (by omega)).1 _ _ _
  have hd : ContDiff ℝ (⊤ : ENat) (fun p : (X.Grp i → Amb n) × (X.Grp (i+1) → Amb n) =>
      -Real.log (f p.1 / Z) - Real.log (t (p.2, p.1)) +
        Real.log (f' p.2 / Z)) :=
    ((((hs.comp contDiff_fst).div_const Z).log
        (fun p => (div_pos (hp p.1) hZ).ne')).neg.sub
      ((ht.comp (contDiff_snd.prodMk contDiff_fst)).log
        (fun p => (htp (p.2, p.1)).ne'))).add
      (((hs'.comp contDiff_snd).div_const Z).log
        (fun p => (div_pos (hp' p.2) hZ).ne'))
  refine ⟨_, hd, fun q V => ?_⟩
  unfold TorusChain.liftReverseAction TorusChain.locAction TorusChain.locDensity
  dsimp only
  rw [show f (ambientConfig q) = X.observed g b (X.gibbs β) i q from
      LocDerivative.ambientDensity_eq X g b β i q,
    show f' (ambientConfig V) = X.observed g b (X.gibbs β) (i+1) V from
      LocDerivative.ambientDensity_eq X g b β (i+1) V]
  rw [sub_neg_eq_add]
  rfl

private theorem basis_sum {ι : Type*} [Fintype ι] {F : ι → Config G n → ℝ}
    (hf : ∀ j, ∃ f : (G → Amb n) → ℝ, Differentiable ℝ f ∧
      ∀ q, f (ambientConfig q) = F j q)
    (c : ι → ℝ) (α : LiftLabel G n) (q : Config G n) :
    liftBasisDeriv α (fun q => ∑ j, c j * F j q) q =
      ∑ j, c j * liftBasisDeriv α (F j) q := by
  choose f hs he using hf
  have hsum : Differentiable ℝ (fun p => ∑ j, c j * f j p) :=
    Differentiable.fun_sum fun j _ => (hs j).const_mul _
  have e : (fun q => ∑ j, c j * F j q) =
      fun q => (fun p => ∑ j, c j * f j p) (ambientConfig q) := by
    funext q
    simp only [he]
  rw [e, liftBasisDeriv_eq_rotDeriv α hsum]
  have ef (j : ι) : F j = fun q => f j (ambientConfig q) := funext fun q => (he j q).symm
  simp_rw [ef, liftBasisDeriv_eq_rotDeriv α (hs _)]
  unfold rotDeriv
  rw [fderiv_fun_sum (fun j _ => (hs j _).const_mul _)]
  simp only [fderiv_const_mul (hs _ _), sum_apply, smul_apply, smul_eq_mul]

private theorem basis_sum_left {ι : Type*} [Fintype ι]
    {F : ι → Config G n → Config H n → ℝ} (hf : ∀ j, Smooth (F j))
    (c : ι → ℝ) (α : LiftLabel G n) (q : Config G n) (V : Config H n) :
    liftBasisDeriv α (fun q => ∑ j, c j * F j q V) q =
      ∑ j, c j * liftBasisDeriv α (fun q => F j q V) q := by
  apply basis_sum
  intro j
  obtain ⟨f, hs, he⟩ := hf j
  exact ⟨fun p => f (p, ambientConfig V),
    (hs.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp), fun q => he q V⟩

private theorem basis_sum_right {ι : Type*} [Fintype ι]
    {F : ι → Config G n → Config H n → ℝ} (hf : ∀ j, Smooth (F j))
    (c : ι → ℝ) (α : LiftLabel H n) (q : Config G n) (V : Config H n) :
    liftBasisDeriv α (fun V => ∑ j, c j * F j q V) V =
      ∑ j, c j * liftBasisDeriv α (F j q) V := by
  apply basis_sum
  intro j
  obtain ⟨f, hs, he⟩ := hf j
  exact ⟨fun p => f (ambientConfig q, p),
    (hs.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp), he q⟩

theorem along_weightedSum {ι : Type*} [Fintype ι] (U : LiftKernel G H n)
    (a : LiftLabel H n → ℝ) {F : ι → Config G n → Config H n → ℝ}
    (hf : ∀ j, Smooth (F j)) (c : ι → ℝ) (q : Config G n) (V : Config H n) :
    liftAlong U a (fun q V => ∑ j, c j * F j q V) q V =
      ∑ j, c j * liftAlong U a (F j) q V := by
  unfold liftAlong
  simp_rw [basis_sum_left hf c, basis_sum_right hf c]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun α j => a α *
    (c j * liftBasisDeriv α (F j q) V))]
  simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro j _ <;>
    apply Finset.sum_congr rfl <;> intro α _ <;> ring

/-- Matrix multiplication by a fixed array is a smooth two-level coefficient. -/
private theorem coeff_smooth {U : LiftKernel G H n} (hU : LiftSmoothKernel U)
    (a : LiftLabel H n → ℝ) (α : LiftLabel G n) :
    Smooth (fun q V => (U q V *ᵥ a) α) := by
  unfold Matrix.mulVec dotProduct
  simp_rw [mul_comm _ (a _)]
  exact Smooth.weightedSum (fun γ => smoothKernel_coeff_smooth hU α γ) a

theorem jointDiv_smooth {U : LiftKernel G H n} (hU : LiftSmoothKernel U)
    (a : LiftLabel H n → ℝ) {D : Config G n → Config H n → ℝ} (hD : Smooth D) :
    Smooth (liftJointDiv D U a) := by
  unfold liftJointDiv liftDiv
  apply Smooth.add
  · have hh (α : LiftLabel G n) := ((coeff_smooth hU a α).mul
      (basisDeriv_smooth_left α hD)).sub (basisDeriv_smooth_left α (coeff_smooth hU a α))
    simpa only [one_mul] using Smooth.weightedSum hh (fun _ => 1)
  · exact Smooth.weightedSum (fun α => basisDeriv_smooth_right α hD) a

private theorem along_array (U : LiftKernel G H n) (a : LiftLabel H n → ℝ)
    (F : Config G n → Config H n → ℝ) (q : Config G n) (V : Config H n) :
    liftAlong U a F q V = ∑ γ, a γ * liftAlong U (Pi.single γ 1) F q V := by
  have hsingle (γ : LiftLabel H n) :
      liftAlong U (Pi.single γ 1) F q V =
        (∑ α, U q V α γ * liftBasisDeriv α (fun p => F p V) q) +
          liftBasisDeriv γ (F q) V := by
    unfold liftAlong
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  simp_rw [hsingle]
  unfold liftAlong
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum, mul_add,
    Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro γ _
  apply Finset.sum_congr rfl
  intro α _
  ring

private theorem jointDiv_array {U : LiftKernel G H n} (hU : LiftSmoothKernel U)
    (D : Config G n → Config H n → ℝ) (a : LiftLabel H n → ℝ)
    (q : Config G n) (V : Config H n) :
    liftJointDiv D U a q V = ∑ γ, a γ * liftJointDiv D U (Pi.single γ 1) q V := by
  have hder (α : LiftLabel G n) :
      liftBasisDeriv α (fun p => (U p V *ᵥ a) α) q =
        ∑ γ, a γ * liftBasisDeriv α (fun p => U p V α γ) q := by
    have he : (fun p => (U p V *ᵥ a) α) =
        fun p => ∑ γ, a γ * U p V α γ := by
      funext p
      simp only [Matrix.mulVec, dotProduct, mul_comm]
    rw [he]
    exact basis_sum_left (fun γ => smoothKernel_coeff_smooth hU α γ) a α q V
  have hsingle (γ : LiftLabel H n) :
      liftJointDiv D U (Pi.single γ 1) q V =
        (∑ α, (U q V α γ * liftBasisDeriv α (fun p => D p V) q -
          liftBasisDeriv α (fun p => U p V α γ) q)) + liftBasisDeriv γ (D q) V := by
    unfold liftJointDiv liftDiv
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  simp_rw [hsingle]
  unfold liftJointDiv liftDiv
  dsimp only
  simp_rw [hder]
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum,
    Finset.sum_sub_distrib, mul_add, mul_sub, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm (f := fun α γ => U q V α γ * a γ *
    liftBasisDeriv α (fun p => D p V) q)]
  rw [Finset.sum_comm (f := fun α γ => a γ *
    liftBasisDeriv α (fun p => U p V α γ) q)]
  congr 1
  apply Finset.sum_congr rfl
  intro γ _
  apply Finset.sum_congr rfl
  intro α _
  ring

@[expose] def planeArray (τ : RotPlane n) (a : H → ℝ) : LiftLabel H n → ℝ :=
  fun γ => if γ.2 = τ then a γ.1 else 0

private theorem along_plane (U : LiftKernel G H n) (τ : RotPlane n) (a : H → ℝ)
    (F : Config G n → Config H n → ℝ) (q : Config G n) (V : Config H n) :
    liftAlong U (planeArray τ a) F q V =
      ∑ y, a y * liftAlong U (Pi.single (y, τ) 1) F q V := by
  rw [along_array, Fintype.sum_prod_type]
  simp [planeArray, ite_mul]

private theorem jointDiv_plane {U : LiftKernel G H n} (hU : LiftSmoothKernel U)
    (D : Config G n → Config H n → ℝ) (τ : RotPlane n) (a : H → ℝ)
    (q : Config G n) (V : Config H n) :
    liftJointDiv D U (planeArray τ a) q V =
      ∑ y, a y * liftJointDiv D U (Pi.single (y, τ) 1) q V := by
  rw [jointDiv_array hU, Fintype.sum_prod_type]
  simp [planeArray, ite_mul]

theorem word_smooth {U : LiftKernel G H n} (hU : LiftSmoothKernel U)
    (w : List (LiftLabel H n)) {F : Config G n → Config H n → ℝ} (hF : Smooth F) :
    Smooth (liftAlongWord U w F) := by
  induction w with
  | nil => exact hF
  | cons α w ih => exact liftAlong_smooth hU _ ih


/-- The score differentiated h times is a contraction of the ordered (h+1)-tensor. -/
theorem iterate_plane {U : LiftKernel G H n} (hU : LiftSmoothKernel U)
    {D : Config G n → Config H n → ℝ} (hD : Smooth D) (τ : RotPlane n) (a : H → ℝ)
    (h : ℕ) (q : Config G n) (V : Config H n) :
    ((liftAlong U (planeArray τ a))^[h] (liftJointDiv D U (planeArray τ a))) q V =
      ∑ y, ∑ z : Fin h → H, (a y * ∏ j, a (z j)) *
        liftAlongWord U (List.ofFn (fun j => (z j, τ))).reverse
          (liftJointDiv D U (Pi.single (y, τ) 1)) q V := by
  induction h generalizing q V with
  | zero =>
    simpa [liftAlongWord] using jointDiv_plane hU D τ a q V
  | succ h ih =>
    rw [Function.iterate_succ_apply']
    have he : (liftAlong U (planeArray τ a))^[h] (liftJointDiv D U (planeArray τ a)) =
        fun q V => ∑ y, ∑ z : Fin h → H, (a y * ∏ j, a (z j)) *
          liftAlongWord U (List.ofFn (fun j => (z j, τ))).reverse
            (liftJointDiv D U (Pi.single (y, τ) 1)) q V := by
      funext q V
      exact ih q V
    rw [he]
    have hs (y : H) (z : Fin h → H) : Smooth
        (liftAlongWord U (List.ofFn (fun j => (z j, τ))).reverse
          (liftJointDiv D U (Pi.single (y, τ) 1))) :=
      word_smooth hU _ (jointDiv_smooth hU _ hD)
    have hs' (y : H) : Smooth (fun q V => ∑ z : Fin h → H, (a y * ∏ j, a (z j)) *
        liftAlongWord U (List.ofFn (fun j => (z j, τ))).reverse
          (liftJointDiv D U (Pi.single (y, τ) 1)) q V) := Smooth.weightedSum (hs y) _
    -- Expand the two finite sums and append the outer derivative.
    rw [show (fun q V => ∑ y, ∑ z : Fin h → H, (a y * ∏ j, a (z j)) *
        liftAlongWord U (List.ofFn (fun j => (z j, τ))).reverse
          (liftJointDiv D U (Pi.single (y, τ) 1)) q V) =
        fun q V => ∑ y, (1 : ℝ) * ∑ z : Fin h → H, (a y * ∏ j, a (z j)) *
          liftAlongWord U (List.ofFn (fun j => (z j, τ))).reverse
            (liftJointDiv D U (Pi.single (y, τ) 1)) q V from by simp]
    rw [along_weightedSum U _ hs']
    simp only [one_mul]
    apply Finset.sum_congr rfl
    intro y _
    rw [along_weightedSum U _ (hs y)]
    simp_rw [along_plane U τ a]
    rw [show (∑ z : Fin h → H, (a y * ∏ j, a (z j)) *
        ∑ k, a k * liftAlong U (Pi.single (k, τ) 1)
          (liftAlongWord U (List.ofFn (fun j => (z j, τ))).reverse
            (liftJointDiv D U (Pi.single (y, τ) 1))) q V) =
        ∑ z : Fin h → H, ∑ k, (a y * ∏ j, a (z j)) *
          (a k * liftAlong U (Pi.single (k, τ) 1)
            (liftAlongWord U (List.ofFn (fun j => (z j, τ))).reverse
              (liftJointDiv D U (Pi.single (y, τ) 1))) q V) from by
      simp only [Finset.mul_sum]]
    rw [← (Fin.snocEquiv (fun _ : Fin (h + 1) => H)).sum_comp, Fintype.sum_prod_type,
      Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    apply Finset.sum_congr rfl
    intro k _
    change _ = (a y * ∏ j, a (Fin.snoc (α := fun _ : Fin (h+1) => H) k z j)) *
      liftAlongWord U
        (List.ofFn (fun j => (Fin.snoc (α := fun _ : Fin (h+1) => H) k z j, τ))).reverse
        (liftJointDiv D U (Pi.single (y, τ) 1)) q V
    simp only [Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      List.ofFn_succ', List.concat_eq_append, List.reverse_append, List.reverse_singleton,
      List.singleton_append, liftAlongWord]
    ring

end
end SigmaModel.LiftMomentDerivativeAux
