module

public import SigmaModel.Statements.Drift.FormalJets
import SigmaModel.Proofs.Step.FormalContraction.RelativePoly
import SigmaModel.Proofs.Step.WindowRetained.PolynomialEval
import SigmaModel.Proofs.Step.LowExpansion.EvalAlgebra
import SigmaModel.Proofs.Drift.MapFolding.SchurFold
import SigmaModel.Proofs.Spin.Rough.Gram
import SigmaModel.Proofs.Drift.FiniteJoint.EnergyJets

/-!
# DriftFormalTorusMatch, L2238–L2243 and L2302

The leading quadratic term on a finite quotient. The row coefficient calculation
adapts SigmaModel/Proofs/Step/Exact/EnergySeries.lean in sigma-model.
-/

public section

namespace SigmaModel.DriftTorusMatch

open Classical FormalContraction LowExpansionAux

private theorem gramSum_finite {A X Y : Type} [Fintype A] (F : A → Gram X Y) :
    gramSum F = ∑ a, F a := by
  ext m
  simp [coeff_gramSum, tsum_fintype]

private theorem dual_zero {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    (I : FormalInput X Y) (r : RowOf Y)
    (hm : ∑' y, I.rows' r y = 0) (a : Leg X Y) :
    PowerSeries.coeff 0 (I.dual r a) = 0 := by
  have h (y : Y) (b : Leg X Y) :
      PowerSeries.coeff 0 (outSpin y b) = MvPowerSeries.C (if b = .pole then 1 else 0) := by
    rw [outSpin_zero]
    split_ifs <;> simp
  rw [FormalInput.dual, coeff_kerVec_const _ _ _ _ h]
  split_ifs <;> simp [hm]

private theorem dual_first {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    (I : FormalInput X Y) (r : RowOf Y) (a : Leg X Y) :
    PowerSeries.coeff 1 (I.dual r a) = MvPowerSeries.C (outerCoeff I.rows' r a) := by
  rw [FormalInput.dual, kerVec_outer _ kerOne _ _ outSpin_first, ObsFold.kerMul_one_right]

private theorem row_energy_two {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [Fintype Y] (I : FormalInput X Y) (r : RowOf Y)
    (hm : ∑' y, I.rows' r y = 0) :
    PowerSeries.coeff 2 (formalDot (I.dual r) (I.dual r)) =
      ∑ p : Y × Y, (I.rows' r p.1 * I.rows' r p.2) •
        letter (.out p.1) (.out p.2) := by
  rw [dot_coeff_two _ _ (dual_zero I r hm) (dual_zero I r hm)]
  simp only [dual_first]
  ext m
  let f (p : Leg X Y × Leg X Y) :=
    MvPowerSeries.coeff m (MvPowerSeries.C (outerCoeff I.rows' r p.1) *
      MvPowerSeries.C (outerCoeff I.rows' r p.2) * letter p.1 p.2)
  let e : Y × Y → Leg X Y × Leg X Y := fun p => (.out p.1,.out p.2)
  have hi : Function.Injective e := by
    rintro ⟨x,y⟩ ⟨z,w⟩ he
    simpa [e] using he
  have hf : Function.support f ⊆ Set.range e := by
    rintro ⟨a,b⟩ hp
    change f (a,b) ≠ 0 at hp
    cases a <;> cases b <;> first
      | exact ⟨(_, _), rfl⟩
      | exfalso; apply hp; simp [f, outerCoeff]
  rw [coeff_gramSum, map_sum]
  change (∑' p, f p) = _
  rw [← hi.tsum_eq hf, tsum_fintype]
  apply Finset.sum_congr rfl
  intro p _
  simp [e, f, outerCoeff, ← map_mul]

private theorem outer_letter_eval {X Y : Type} {d : ℕ} (v : Y → Amb d)
    (x y : Y) :
    driftEvalFormalOuter (letter (.out x : Leg X Y) (.out y)) v =
      inner ℝ (v x) (v y) := by
  unfold driftEvalFormalOuter letter
  rw [WindowRetained.eval_polynomial]
  simp [letterPoly, letterEval, legValue, PiLp.inner_apply, Fin.sum_univ_succ]

private theorem polynomial_hasEval {X Y : Type} {n : ℕ}
    (p : MvPolynomial (Sym2 (Leg X Y)) ℝ) (φ : Leg X Y → Amb n) :
    Gram.HasEval (p : Gram X Y) φ := by
  unfold Gram.HasEval
  apply summable_of_ne_finset_zero (s := p.support)
  intro m hm
  have hz := MvPolynomial.notMem_support_iff.mp hm
  simp [Gram.evalSummand, MvPolynomial.coeff_coe, hz]

private theorem row_eval_two {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Fintype Y]
    {d : ℕ} (I : FormalInput X Y) (r : RowOf Y) (hm : ∑' y, I.rows' r y = 0)
    (v : Y → Amb d) :
    let F := PowerSeries.coeff 2 (formalDot (I.dual r) (I.dual r))
    let φ := legValue (EuclideanSpace.single 0 1 : Amb (d + 1))
      (fun y => WithLp.toLp 2 (Fin.cons 0 (fun i => v y i))) 0
    F.HasEval φ ∧ driftEvalFormalOuter F v =
      ∑ p : Y × Y, (I.rows' r p.1 * I.rows' r p.2) * inner ℝ (v p.1) (v p.2) := by
  dsimp only
  rw [row_energy_two I r hm]
  let φ := legValue (EuclideanSpace.single 0 1 : Amb (d + 1))
    (fun y => WithLp.toLp 2 (Fin.cons 0 (fun i => v y i))) (0 : X → Amb (d + 1))
  let F (p : Y × Y) : Gram X Y :=
    (I.rows' r p.1 * I.rows' r p.2) • letter (.out p.1) (.out p.2)
  have h (p : Y × Y) : (F p).HasEval φ ∧ (F p).eval φ =
      (I.rows' r p.1 * I.rows' r p.2) * inner ℝ (v p.1) (v p.2) := by
    have h := hasEval_smul (I.rows' r p.1 * I.rows' r p.2)
      (polynomial_hasEval (letterPoly (.out p.1 : Leg X Y) (.out p.2)) φ)
    exact ⟨h.1, h.2.trans (congrArg (_ * ·) (outer_letter_eval v p.1 p.2))⟩
  have hs := hasEval_sum Finset.univ F (fun p _ => (h p).1)
  exact ⟨hs.1, hs.2.trans (Finset.sum_congr rfl fun p _ => (h p).2)⟩

private theorem energy_eval_two {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Fintype Y]
    {d : ℕ} (I : FormalInput X Y) (hm : ∀ r, ∑' y, I.rows' r y = 0)
    (v : Y → Amb d) (y : Y) :
    driftEvalFormalOuter (PowerSeries.coeff 2 (I.energyAt y)) v =
      (1 / 2 : ℝ) * ∑ r : RowOf Y, I.bondWeight y r *
        ∑ p : Y × Y, (I.rows' r p.1 * I.rows' r p.2) * inner ℝ (v p.1) (v p.2) := by
  unfold FormalInput.energyAt
  rw [PowerSeries.coeff_smul, coeff_formalSum]
  simp only [PowerSeries.coeff_smul, gramSum_finite]
  let φ := legValue (EuclideanSpace.single 0 1 : Amb (d + 1))
    (fun y => WithLp.toLp 2 (Fin.cons 0 (fun i => v y i))) (0 : X → Amb (d + 1))
  let F (r : RowOf Y) :=
    I.bondWeight y r • PowerSeries.coeff 2 (formalDot (I.dual r) (I.dual r))
  have h (r : RowOf Y) : (F r).HasEval φ ∧ (F r).eval φ = I.bondWeight y r *
      ∑ p : Y × Y, (I.rows' r p.1 * I.rows' r p.2) * inner ℝ (v p.1) (v p.2) := by
    have ht := row_eval_two I r (hm r) v
    have hs := hasEval_smul (I.bondWeight y r) ht.1
    exact ⟨hs.1, hs.2.trans (congrArg (_ * ·) ht.2)⟩
  have hs := hasEval_sum Finset.univ F (fun r _ => (h r).1)
  have he := (hasEval_smul (1/2) hs.1).2
  change ((1/2 : ℝ) • ∑ r, F r).eval φ = _
  rw [he, hs.2]
  congr 1
  exact Finset.sum_congr rfl fun r _ => (h r).2

private theorem row_mass {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Fintype Y]
    (I : FormalInput X Y) (r : RowOf Y) : ∑' y, I.rows' r y = 0 := by
  have hg (e : EdgeOf Y) : ∑ y, gradKer I.coarse.step e y = 0 := by
    classical
    unfold gradKer
    rw [Finset.sum_sub_distrib]
    simp
  rw [tsum_fintype]
  unfold FormalInput.rows' rowKer
  by_cases hr : r.1 = 0
  · simp [hr, ← Finset.mul_sum, hg]
  · simp only [hr, ite_false, kerMul, tsum_fintype]
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, hg]

/-- The leading formal energy on a finite coarse lattice is its row Gram form.
This identity retains every site label, including repeated projected arguments. -/
theorem energy_eval_quadratic {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Fintype Y]
    {d : ℕ} (I : FormalInput X Y) (v : Y → Amb d) :
    (∑ y, driftEvalFormalOuter (PowerSeries.coeff 2 (I.energyAt y)) v) =
      (∑ x, ∑ y, kerMul (kerT I.rows') I.rows' x y * inner ℝ (v x) (v y)) / 2 := by
  simp_rw [energy_eval_two I (row_mass I)]
  rw [← Finset.mul_sum]
  rw [Finset.sum_comm]
  have he (a : ℝ) : a / 2 = (1 / 2 : ℝ) * a := by ring
  rw [he (∑ x, ∑ y, kerMul (kerT I.rows') I.rows' x y * inner ℝ (v x) (v y))]
  congr 1
  calc
    (∑ r : RowOf Y, ∑ y : Y, I.bondWeight y r *
        ∑ p : Y × Y, (I.rows' r p.1 * I.rows' r p.2) * inner ℝ (v p.1) (v p.2)) =
        ∑ r : RowOf Y, ∑ p : Y × Y,
          (I.rows' r p.1 * I.rows' r p.2) * inner ℝ (v p.1) (v p.2) := by
      apply Finset.sum_congr rfl
      intro r _
      rw [← Finset.sum_mul]
      have h : ∑ y, I.bondWeight y r = 1 := by
        unfold FormalInput.bondWeight coarseEndWeight
        rw [← Finset.sum_div, Finset.sum_add_distrib]
        norm_num
      rw [h, one_mul]
    _ = _ := by
      rw [Finset.sum_comm, Fintype.sum_prod_type]
      simp only [kerMul, kerT, tsum_fintype, Finset.sum_mul]

/-- At order zero the second derivative of the formal step only reads
the coarse row Gram matrix. -/
theorem leading_entry {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Fintype Y]
    [DecidableEq Y] {d : ℕ} (I : FormalInput X Y)
    (S : Matrix Y Y ℝ) (hS : ∀ x y, S x y = S y x)
    (hGram : kerMul (kerT I.rows') I.rows' = S)
    (J : Fin 2 → Y) (w : Fin 2 → Amb d) :
    driftFoldedFormalJets I 0 2 J w = S (J 0) (J 1) * inner ℝ (w 0) (w 1) := by
  unfold driftFoldedFormalJets
  norm_num
  simp_rw [energy_eval_quadratic I, hGram]
  exact DriftMapFold.quadratic_entry S hS J w

end SigmaModel.DriftTorusMatch
