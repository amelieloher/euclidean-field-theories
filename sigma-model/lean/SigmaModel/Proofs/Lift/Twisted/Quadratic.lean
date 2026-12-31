module

public import SigmaModel.Proofs.Lift.Twisted.Linearity
public import SigmaModel.Proofs.Lift.Twisted.Normalization

/-! The second differentiated identity and its dependence on fixed arrays, L4117–L4129. -/

public section

open MeasureTheory
open scoped Matrix ENNReal
namespace SigmaModel.LiftTwisted

open Bg Tools
open Classical
noncomputable section

variable {G H : Type} [Fintype G] [Fintype H] {n : ℕ}

private theorem basis_sum {ι : Type*} [Fintype ι]
    (f : ι → Config G n → ℝ)
    (hf : ∀ j, ∃ F : (G → Amb n) → ℝ, Differentiable ℝ F ∧
      ∀ q, F (ambientConfig q) = f j q)
    (a : ι → ℝ) (α : LiftLabel G n) (q : Config G n) :
    liftBasisDeriv α (fun p => ∑ j, a j * f j p) q =
      ∑ j, a j * liftBasisDeriv α (f j) q := by
  choose F hF eF using hf
  have he (j) : f j = fun p => F j (ambientConfig p) := funext fun p => (eF j p).symm
  simp_rw [he]
  rw [show (fun p : Config G n => ∑ j, a j * F j (ambientConfig p)) =
    fun p => (fun u => ∑ j, a j * F j u) (ambientConfig p) from rfl,
    liftBasisDeriv_eq_rotDeriv α (Differentiable.fun_sum fun j _ => (hF j).const_mul _)]
  simp_rw [liftBasisDeriv_eq_rotDeriv α (hF _)]
  unfold rotDeriv
  rw [fderiv_fun_sum (fun j _ => (hF j _).const_mul _)]
  simp only [sum_apply, fderiv_const_mul (hF _ _), smul_apply, smul_eq_mul]

private theorem along_sum {ι : Type*} [Fintype ι] (U : LiftKernel G H n)
    (a : LiftLabel H n → ℝ) (F : ι → Config G n → Config H n → ℝ)
    (hF : ∀ j, Smooth (F j)) (c : ι → ℝ) (q : Config G n) (V : Config H n) :
    liftAlong U a (fun p v => ∑ j, c j * F j p v) q V =
      ∑ j, c j * liftAlong U a (F j) q V := by
  choose f hf ef using hF
  have hl (α : LiftLabel G n) := basis_sum (fun j p => F j p V)
    (fun j => ⟨fun p => f j (p, ambientConfig V),
      ((hf j).comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp),
      fun p => ef j p V⟩) c α q
  have hr (α : LiftLabel H n) := basis_sum (fun j v => F j q v)
    (fun j => ⟨fun v => f j (ambientConfig q, v),
      ((hf j).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp),
      fun v => ef j q v⟩) c α V
  unfold liftAlong
  simp only [hl, hr, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun α j => (U q V *ᵥ a) α *
    (c j * liftBasisDeriv α (fun p => F j p V) q))]
  rw [Finset.sum_comm (f := fun α j => a α * (c j * liftBasisDeriv α (F j q) V))]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro j _ <;>
    apply Finset.sum_congr rfl <;> intro α _ <;> ring

private theorem along_array_sum (U : LiftKernel G H n)
    (a : LiftLabel H n → ℝ) (F : Config G n → Config H n → ℝ)
    (q : Config G n) (V : Config H n) :
    liftAlong U a F q V = ∑ j, a j * liftAlong U (Pi.single j 1) F q V := by
  unfold liftAlong
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, ite_mul, zero_mul,
    one_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro α _
  ring

/-- The differentiated score has a quadratic expansion in the fixed array. -/
theorem along_jointDiv_eq_sum {U : LiftKernel G H n} (hU : LiftSmoothKernel U)
    (D : Config G n → Config H n → ℝ) (hD : Smooth D)
    (a : LiftLabel H n → ℝ) (q : Config G n) (V : Config H n) :
    liftAlong U a (liftJointDiv D U a) q V =
      ∑ j, ∑ k, a j * (a k * liftAlong U (Pi.single k 1)
        (liftJointDiv D U (Pi.single j 1)) q V) := by
  have he : liftJointDiv D U a =
      fun p v => ∑ j, a j * liftJointDiv D U (Pi.single j 1) p v := by
    funext p v
    exact jointDiv_eq_sum hU D a p v
  rw [he, along_sum U a _ (fun j => jointDiv_smooth hU (Pi.single j 1) hD)]
  simp only [along_array_sum U a, Finset.mul_sum]

private theorem basis_neg (α : LiftLabel G n) (F : Config G n → ℝ)
    (hF : ∃ f : (G → Amb n) → ℝ, Differentiable ℝ f ∧
      ∀ q, f (ambientConfig q) = F q) (q : Config G n) :
    liftBasisDeriv α (fun p => -F p) q = -liftBasisDeriv α F q := by
  obtain ⟨f, hf, ef⟩ := hF
  have he : F = fun p => f (ambientConfig p) := funext fun p => (ef p).symm
  rw [he]
  rw [show (fun p : Config G n => -f (ambientConfig p)) =
    fun p => (-f) (ambientConfig p) from rfl,
    liftBasisDeriv_eq_rotDeriv α hf.neg, liftBasisDeriv_eq_rotDeriv α hf]
  simp [rotDeriv, fderiv_neg]

private theorem along_neg {U : LiftKernel G H n}
    (a : LiftLabel H n → ℝ) (F : Config G n → Config H n → ℝ)
    (hF : Smooth F) (q : Config G n) (V : Config H n) :
    liftAlong U a (fun p v => -F p v) q V = -liftAlong U a F q V := by
  obtain ⟨f, hf, ef⟩ := hF
  unfold liftAlong
  simp only [basis_neg _ _ ⟨fun p => f (p, ambientConfig V),
    (hf.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp),
    fun p => ef p V⟩, basis_neg _ _ ⟨fun v => f (ambientConfig q, v),
    (hf.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp),
    fun v => ef q v⟩, mul_neg, Finset.sum_neg_distrib, neg_add]

private theorem along_one (U : LiftKernel G H n) (a : LiftLabel H n → ℝ)
    (q : Config G n) (V : Config H n) : liftAlong U a (fun _ _ => 1) q V = 0 := by
  have hc {K : Type} [Fintype K] (α : LiftLabel K n) (v : Config K n) :
      liftBasisDeriv α (fun _ => 1) v = 0 := by
    rw [show (fun _ : Config K n => (1 : ℝ)) =
      fun v => (fun _ : K → Amb n => (1 : ℝ)) (ambientConfig v) from rfl,
      liftBasisDeriv_eq_rotDeriv α (differentiable_const 1)]
    simp [rotDeriv]
  simp [liftAlong, hc]

theorem conditional_second (hn : 3 ≤ n) (X : TorusChain) (g : ℕ → StepGrid)
    (A : ℕ → ℝ) (b : ℕ → ℝ) (β : ℝ) (J : ℕ) (hc : X.IsCompatible g J)
    (hr : ∀ k < J, (g k).IsRegular A ∧ 0 < b k) (i : Fin J)
    (U : LiftKernel (X.Grp i) (X.Grp (i.val + 1)) n) (hU : LiftSmoothKernel U)
    (a : LiftLabel (X.Grp (i.val + 1)) n → ℝ)
    (V : Config (X.Grp (i.val + 1)) n) :
    let Z := X.liftError g b β i U a
    let π := X.locBelow g b β i V
    (∫ q, Z q V ^ 2 ∂π) = ∫ q, liftAlong U a Z q V ∂π := by
  intro Z π
  have hZ : Smooth Z := jointDiv_smooth hU a (reverse_smooth (by omega) X g A b β i
    (fun k hk => hr k (by have := i.isLt; omega)))
  let twist := fun F q v => liftAlong U a F q v - Z q v * F q v
  have h1 : twist (fun _ _ => 1) = fun q v => -Z q v := by
    funext q v
    simp [twist, along_one]
  have h2 : (twist^[2] (fun _ _ => 1)) =
      fun q v => Z q v ^ 2 - liftAlong U a Z q v := by
    rw [show (2 : ℕ) = 1 + 1 by decide, Function.iterate_succ_apply', Function.iterate_one, h1]
    funext q v
    simp only [twist, along_neg a Z hZ]
    ring
  have hz := (LiftTwistedNormalization.proof n hn g A b β J X hc hr i i.isLt U hU a V 1).2
  change (∫ q, (twist^[2] (fun _ _ => 1)) q V ∂π) = 0 at hz
  rw [h2] at hz
  let B := LocHistoryProof.bayesKernel (n := n) X g b β i
  let : ProbabilityTheory.IsMarkovKernel B :=
    LocHistoryProof.bayes_markov X g b β BlockKernel.proof A (by omega) hr i i.isLt
  let : IsProbabilityMeasure π := by
    change IsProbabilityMeasure (X.locBelow g b β i V)
    rw [← LocHistoryProof.bayes_eq_below X g b β BlockKernel.proof A (by omega) hr i i.isLt V]
    change IsProbabilityMeasure (B V)
    infer_instance
  have hi : Integrable (fun q => Z q V ^ 2) π := by
    simpa only [pow_two] using (hZ.mul hZ).integrable V π
  have hj := Smooth.integrable (liftAlong_smooth hU a hZ : Smooth _) V π
  change (∫ q, Z q V ^ 2 - liftAlong U a Z q V ∂π) = 0 at hz
  rw [integral_sub hi hj, sub_eq_zero] at hz
  exact hz

end
end SigmaModel.LiftTwisted

