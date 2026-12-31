module

public import SigmaModel.Statements.Drift.MapRegularity
import SigmaModel.Proofs.Obs.EdgeLift.Forms

/-! Entry bounds and the loss of rate for the scalar limit in `DriftPlaneMap` (L2343–2347). -/

public section

open scoped ENNReal

namespace SigmaModel.DriftPlaneMap

open ObsEdgeLift

theorem weighted_entry_le {d m : ℕ} {X : Type} {dist : X → X → ℝ} {c B : ℝ}
    {T : DriftTensor d X m} (hB : 0 ≤ B)
    (hT : driftTensorNorm dist c T ≤ ENNReal.ofReal B)
    (I : Fin m → X) (w : Fin m → Amb d) (hw : ∀ a, ‖w a‖ ≤ 1) :
    Real.exp (c * ⨆ (a : Fin m) (b : Fin m), dist (I a) (I b)) * |T I w| ≤ B := by
  apply (ENNReal.ofReal_le_ofReal_iff hB).mp
  refine le_trans ?_ hT
  exact le_iSup_of_le I <| le_iSup_of_le w <| le_iSup_of_le hw le_rfl

theorem summable_lattice_decay (t : ℝ) (ht : 0 < t) :
    Summable fun x : Lattice => Real.exp (-t * euclNorm x) := by
  let f (n : ℤ) := Real.exp (-(t / 2) * |(n : ℝ)|)
  have hgeo : Summable (fun n : ℕ => Real.exp (-(t / 2)) ^ n) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
  have hf : Summable f := by
    apply summable_int_iff_summable_nat_and_neg.mpr
    constructor <;> simpa [f, ← Real.exp_nat_mul, mul_comm (-(t / 2))] using hgeo
  have hp := hf.mul_of_nonneg hf (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
  have he := ((finTwoArrowEquiv ℤ).summable_iff
    (f := fun p : ℤ × ℤ => f p.1 * f p.2)).mpr hp
  have hs : Summable fun x : Lattice => Real.exp (-(t / 2) * latticeSize x) := by
    simpa [Function.comp_def, f, finTwoArrowEquiv, latticeSize, Fin.sum_univ_two,
      mul_add, Real.exp_add] using he
  refine hs.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) fun x => Real.exp_le_exp.mpr ?_
  nlinarith [mul_le_mul_of_nonneg_left (size_le_two_euclNorm x) ht.le]

theorem summable_fin_weight_product {X : Type*} (m : ℕ)
    {f : X → ℝ} (hf : Summable f) (h₀ : ∀ x, 0 ≤ f x) :
    Summable (fun x : Fin m → X => ∏ a, f (x a)) := by
  classical
  induction m with
  | zero => exact Summable.of_finite
  | succ m ih =>
    have ht := hf.mul_of_nonneg ih h₀
      (fun x : Fin m → X => Finset.prod_nonneg fun i _ => h₀ (x i))
    apply ((Fin.consEquiv (fun _ : Fin (m + 1) => X)).summable_iff).mp
    simpa only [Function.comp_def, Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero,
      Fin.cons_succ] using ht

private theorem multilinear_opNorm_le {d m : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin m => Amb d) ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hA : ∀ w, (∀ i, ‖w i‖ ≤ 1) → |A w| ≤ B) : ‖A‖ ≤ B := by
  apply ContinuousMultilinearMap.opNorm_le_bound hB
  intro w
  by_cases hz : ∃ i, w i = 0
  · obtain ⟨i, hi⟩ := hz
    rw [A.map_coord_zero i hi, norm_zero]
    positivity
  · push Not at hz
    let u (i : Fin m) := ‖w i‖⁻¹ • w i
    have hu (i : Fin m) : ‖u i‖ = 1 := by
      dsimp only [u]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hz i))]
    have hw : (fun i => ‖w i‖ • u i) = w := by
      funext i
      dsimp only [u]
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hz i)), one_smul]
    calc
      ‖A w‖ = (∏ i, ‖w i‖) * |A u| := by
        have he := A.map_smul_univ (fun i => ‖w i‖) u
        rw [hw] at he
        rw [he, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg]
        exact Finset.prod_nonneg fun i _ => norm_nonneg _
      _ ≤ B * ∏ i, ‖w i‖ := by
        rw [mul_comm B]
        exact mul_le_mul_of_nonneg_left (hA u fun i => (hu i).le)
          (Finset.prod_nonneg fun i _ => norm_nonneg _)

theorem fold_tensor_multilinear {d m : ℕ} {X : Type} [AddCommGroup X] (P : Periods X)
    {h : ℝ} (hh : 0 < h) {T : DriftTensor d Lattice (m + 1)} (hT : IsDriftTensor h T)
    (I : Fin (m + 1) → X) :
    ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin (m + 1) => Amb d) ℝ,
      ∀ w, driftFoldTensor P T I w = A w := by
  classical
  let D (J : Fin (m + 1) → Lattice) :=
    ⨆ (a : Fin (m + 1)) (b : Fin (m + 1)), euclNorm (J b - J a)
  let B := (driftTensorNorm (fun x y => euclNorm (y - x)) h T).toReal
  have hB : 0 ≤ B := ENNReal.toReal_nonneg
  have hb : driftTensorNorm (fun x y => euclNorm (y - x)) h T ≤ ENNReal.ofReal B :=
    (ENNReal.ofReal_toReal hT.1.ne).ge
  choose A hA using hT.2.1
  have hbound (J : Fin (m + 1) → Lattice) : ‖A J‖ ≤ B * Real.exp (-h * D J) := by
    apply multilinear_opNorm_le (A J) (by positivity)
    intro w hw
    have he := weighted_entry_le hB hb J w hw
    rw [hA J] at he
    have he' := (le_div_iff₀ (Real.exp_pos (h * D J))).mpr
      (by simpa only [mul_comm] using he : |A J w| * Real.exp (h * D J) ≤ B)
    rw [div_eq_mul_inv, ← Real.exp_neg, ← neg_mul] at he'
    exact he'
  let Z := ∀ i : Fin m, {z : Lattice // P.proj z = I i.succ}
  let J (z : Z) : Fin (m + 1) → Lattice := Fin.cons (P.lift (I 0)) fun i => (z i).val
  let q := h / ((m : ℝ) + 1)
  have hq : 0 < q := div_pos hh (by positivity)
  let f (x : Lattice) := Real.exp (-q * euclNorm x)
  let embedding (z : Z) (i : Fin m) := (z i).val - P.lift (I 0)
  have hinj : Function.Injective embedding := by
    intro z z' he
    funext i
    exact Subtype.ext (sub_left_inj.mp (congrFun he i))
  have hsum : Summable (fun z : Z => B * ∏ i, f (embedding z i)) :=
    ((summable_fin_weight_product m (summable_lattice_decay q hq)
      (fun _ => (Real.exp_pos _).le)).comp_injective hinj).mul_left B
  have hdom (z : Z) : ‖A (J z)‖ ≤ B * ∏ i, f (embedding z i) := by
    have hD (i j : Fin (m + 1)) : euclNorm (J z j - J z i) ≤ D (J z) :=
      Finite.le_ciSup_of_le (f := fun i => ⨆ j, euclNorm (J z j - J z i)) i
        (Finite.le_ciSup (fun j => euclNorm (J z j - J z i)) j)
    have hn : 0 ≤ D (J z) := (Real.sqrt_nonneg _).trans (hD 0 0)
    have hs : (∑ i, euclNorm (embedding z i)) ≤ ((m : ℝ) + 1) * D (J z) := calc
      _ ≤ ∑ _ : Fin m, D (J z) := Finset.sum_le_sum fun i _ => hD 0 i.succ
      _ = (m : ℝ) * D (J z) := by simp
      _ ≤ _ := by nlinarith
    have hqs : q * ∑ i, euclNorm (embedding z i) ≤ h * D (J z) := calc
      _ ≤ q * (((m : ℝ) + 1) * D (J z)) := mul_le_mul_of_nonneg_left hs hq.le
      _ = _ := by dsimp only [q]; field_simp
    refine (hbound (J z)).trans (mul_le_mul_of_nonneg_left ?_ hB)
    simp only [f, ← Real.exp_sum, ← Finset.mul_sum]
    exact Real.exp_le_exp.mpr (by linarith)
  have hsA : Summable (fun z : Z => A (J z)) :=
    (hsum.of_nonneg_of_le (fun z => norm_nonneg (A (J z))) hdom).of_norm
  refine ⟨∑' z : Z, A (J z), fun w => ?_⟩
  change (∑' z : Z, T (J z) w) = _
  simp_rw [hA]
  exact (hsA.hasSum.map (ContinuousMultilinearMap.applyAddHom w)
    (continuous_eval_const w)).tsum_eq

theorem tensor_combination_bound {d m : ℕ} [NeZero m]
    {c c' B : ℝ} (hc : c ≤ c') (hB : 0 ≤ B)
    (A H : DriftTensor d Lattice m)
    (hA : driftTensorNorm (fun x y => euclNorm (y - x)) c' A ≤ ENNReal.ofReal B)
    (hH : driftTensorNorm (fun x y => euclNorm (y - x)) c' H ≤ ENNReal.ofReal B)
    (r s : ℝ) :
    driftTensorNorm (fun x y => euclNorm (y - x)) c (fun I w => r * A I w + s * H I w) ≤
      ENNReal.ofReal (|r| * B + |s| * B) := by
  refine iSup_le fun I => iSup_le fun w => iSup_le fun hw => ENNReal.ofReal_le_ofReal ?_
  let D := ⨆ (a : Fin m) (b : Fin m), euclNorm (I b - I a)
  change Real.exp (c * D) * |r * A I w + s * H I w| ≤ _
  have hD : 0 ≤ D :=
    Finite.le_ciSup_of_le (f := fun a => ⨆ b : Fin m, euclNorm (I b - I a)) 0
      (Finite.le_ciSup_of_le 0 (Real.sqrt_nonneg _))
  have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc hD)
  calc
    _ ≤ Real.exp (c * D) * (|r| * |A I w| + |s| * |H I w|) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      simpa only [abs_mul] using abs_add_le (r * A I w) (s * H I w)
    _ ≤ Real.exp (c' * D) * (|r| * |A I w| + |s| * |H I w|) :=
      mul_le_mul_of_nonneg_right he (by positivity)
    _ = |r| * (Real.exp (c' * D) * |A I w|) + |s| * (Real.exp (c' * D) * |H I w|) := by ring
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_left (weighted_entry_le hB hA I w hw) (abs_nonneg r))
      (mul_le_mul_of_nonneg_left (weighted_entry_le hB hH I w hw) (abs_nonneg s))

theorem scalar_slice_summable {d : ℕ} (i : Fin d) {c B : ℝ} (hc : 0 < c)
    (hB : 0 ≤ B) (T : DriftTensor d Lattice 2)
    (hT : driftTensorNorm (fun x y => euclNorm (y - x)) c T ≤ ENNReal.ofReal B) :
    Summable (fun x => |T ![0, x] (fun _ => EuclideanSpace.single i 1)| *
      Real.exp ((c / 2) * euclNorm x)) := by
  let e : Fin 2 → Amb d := fun _ => EuclideanSpace.single i 1
  have he (j : Fin 2) : ‖e j‖ ≤ 1 := by simp [e]
  refine ((summable_lattice_decay (c / 2) (by positivity)).mul_left B).of_nonneg_of_le
    (fun _ => by positivity) fun x => ?_
  let I : Fin 2 → Lattice := ![0, x]
  let D := ⨆ (a : Fin 2) (b : Fin 2), euclNorm (I b - I a)
  have hD : euclNorm x ≤ D := by
    apply Finite.le_ciSup_of_le (f := fun a => ⨆ b : Fin 2, euclNorm (I b - I a)) 0
    exact Finite.le_ciSup_of_le 1 (by simp [I])
  have hw := weighted_entry_le hB hT I e he
  have hb : Real.exp (c * euclNorm x) * |T I e| ≤ B :=
    (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hD hc.le)) (abs_nonneg _)).trans hw
  have hh := mul_le_mul_of_nonneg_right hb (Real.exp_pos (-(c / 2) * euclNorm x)).le
  calc
    _ = (Real.exp (c * euclNorm x) * |T I e|) * Real.exp (-(c / 2) * euclNorm x) := by
      rw [mul_comm (Real.exp (c * euclNorm x)), mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ ≤ _ := hh

end SigmaModel.DriftPlaneMap

