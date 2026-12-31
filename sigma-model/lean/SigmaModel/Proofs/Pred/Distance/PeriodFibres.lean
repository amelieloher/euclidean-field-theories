module

public import SigmaModel.Statements.Pred.MatrixFacts
public import SigmaModel.Proofs.Drift.HighPrediction.Geometry
public import SigmaModel.Proofs.Drift.MapFolding.Winding
public import SigmaModel.Proofs.Tools.Kernels.Folding

/-! Period fibres and exponential sums, for P2:L2891 and P2:L3276–3281. -/

public section

namespace SigmaModel.Pred.Distance

open ObsLoads

theorem exp_steps_summable {a : ℝ} (ha : 0 < a) :
    Summable (fun z : Lattice => Real.exp (-a * stepNorm z)) := by
  apply (DriftHighPrediction.lattice_exp_summable ha).of_nonneg_of_le
    (fun _ => Real.exp_nonneg _)
  intro z
  exact Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (euclNorm_le_stepNorm z) (by linarith))

theorem exp_steps_translate {a : ℝ} (ha : 0 < a) (x : Lattice) :
    Summable (fun z => Real.exp (-a * stepNorm (x - z))) ∧
      (∑' z, Real.exp (-a * stepNorm (x-z))) =
        ∑' z : Lattice, Real.exp (-a * stepNorm z) := by
  let e : Lattice ≃ Lattice := (Equiv.subRight x).trans (Equiv.neg Lattice)
  have he (z : Lattice) : e z = x - z := by simp [e, neg_sub]
  constructor
  · simpa only [Function.comp_def, he] using
      e.summable_iff.mpr (exp_steps_summable ha)
  · simpa only [he] using e.tsum_eq (fun z => Real.exp (-a * stepNorm z))

theorem square_proj_eq_iff {R : ℕ} [NeZero R] (x y : Lattice) :
    (Periods.square R R).proj y = (Periods.square R R).proj x ↔
      ∃ z : Lattice, y = x + R • z := by
  constructor
  · intro h
    have h' := (Periods.square R R).proj.map_sub y x
    rw [h, sub_self] at h'
    have h0 : ((((y - x) 0 : ℤ) : ZMod R), (((y - x) 1 : ℤ) : ZMod R)) =
        (0, 0) := h'
    obtain ⟨a, ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (congrArg Prod.fst h0)
    obtain ⟨b, hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (congrArg Prod.snd h0)
    refine ⟨![a, b], funext fun j => ?_⟩
    simp only [Pi.sub_apply] at ha hb
    fin_cases j <;> simp <;> linarith
  · rintro ⟨z, rfl⟩
    rw [map_add]
    have : (Periods.square R R).proj (R • z) = 0 := by
      rw [map_nsmul]; ext <;> simp [Prod.smul_def]
    rw [this, add_zero]

/-- The first argument of the folded kernel may be any representative. -/
theorem planeFold_at {R : ℕ} [NeZero R] (K : Lattice → Lattice → ℝ)
    (hp : ∀ x y z, K (x + R • z) (y + R • z) = K x y)
    (x : Lattice) (y : Site R R) :
    planeFold R K ((Periods.square R R).proj x) y =
      ∑' v : {v : Lattice // (Periods.square R R).proj v = y}, K x v.val := by
  let T := Periods.square R R
  obtain ⟨w, hw⟩ := (square_proj_eq_iff x (T.lift (T.proj x))).mp (T.proj_lift _)
  have hz : T.proj (R • w) = 0 := by
    rw [map_nsmul]; ext <;> simp [Prod.smul_def]
  let e : {v : Lattice // T.proj v = y} ≃ {v : Lattice // T.proj v = y} :=
    { toFun := fun v => ⟨v.val + R • w, by rw [map_add, v.property, hz, add_zero]⟩
      invFun := fun v => ⟨v.val - R • w, by rw [map_sub, v.property, hz, sub_zero]⟩
      left_inv := fun v => Subtype.ext (add_sub_cancel_right _ _)
      right_inv := fun v => Subtype.ext (sub_add_cancel _ _) }
  change (∑' v : {v : Lattice // T.proj v = y}, K (T.lift (T.proj x)) v.val) = _
  rw [← e.tsum_eq]
  refine tsum_congr fun v => ?_
  change K (T.lift (T.proj x)) (v.val + R • w) = K x v.val
  rw [hw, hp]

/-- A square period fibre is parametrized bijectively by all integer translates. -/
noncomputable def squareFibre {R : ℕ} [NeZero R] (y : Lattice) :
    Lattice ≃ {v : Lattice // (Periods.square R R).proj v =
      (Periods.square R R).proj y} :=
  Equiv.ofBijective (fun m => ⟨y + R • m, (square_proj_eq_iff y _).2 ⟨m, rfl⟩⟩) (by
    constructor
    · intro a b h
      have hab := congrArg Subtype.val h
      have hR : (R : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne R
      funext j
      have hj := congrFun hab j
      change y j + (R : ℤ) * a j = y j + (R : ℤ) * b j at hj
      exact mul_left_cancel₀ hR (add_left_cancel hj)
    · intro v
      obtain ⟨m, hm⟩ := (square_proj_eq_iff y v.val).1 v.property
      exact ⟨m, Subtype.ext hm.symm⟩)

theorem planeFold_images {R : ℕ} [NeZero R] (K : Lattice → Lattice → ℝ)
    (hp : ∀ x y z, K (x + R • z) (y + R • z) = K x y) (x y : Lattice) :
    planeFold R K ((Periods.square R R).proj x) ((Periods.square R R).proj y) =
      ∑' m : Lattice, K x (y + R • m) := by
  rw [planeFold_at K hp]
  exact ((squareFibre y).tsum_eq (fun v => K x v.val)).symm

end SigmaModel.Pred.Distance
