module

public import SigmaModel.Statements.Drift.Map
public import SigmaModel.Proofs.Obs.TorusStep.Distance
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# Weighted folds used in `DriftMapFolding` and `DriftMapPeriod`

L2343–L2346 and L2430–L2438. Summation over lifts uses part of the
entry decay, uniformly in the quotient.
-/

public section

open scoped ENNReal

namespace SigmaModel.DriftMapFold

theorem summable_lattice_exp {r : ℝ} (hr : 0 < r) :
    Summable (fun x : Lattice => Real.exp (-r * euclNorm x)) := by
  let f (n : ℤ) := Real.exp (-(r / 2) * |(n : ℝ)|)
  have hn : Summable (fun n : ℕ => Real.exp (-(r / 2)) ^ n) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
  have hf : Summable f := by
    apply summable_int_iff_summable_nat_and_neg.mpr
    constructor <;> simpa [f, ← Real.exp_nat_mul, mul_comm (-(r / 2))] using hn
  have hp := hf.mul_of_nonneg hf (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
  have he := ((finTwoArrowEquiv ℤ).summable_iff
    (f := fun p : ℤ × ℤ => f p.1 * f p.2)).mpr hp
  apply he.of_nonneg_of_le (fun _ => (Real.exp_pos _).le)
  intro x
  change Real.exp (-r * euclNorm x) ≤ f (x 0) * f (x 1)
  dsimp only [f]
  rw [← Real.exp_add, Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_left (ObsTorus.coord_abs_le x 0) hr.le,
    mul_le_mul_of_nonneg_left (ObsTorus.coord_abs_le x 1) hr.le]

private theorem summable_prod_fin {X : Type} {f : X → ℝ}
    (hf : Summable f) (hf₀ : ∀ x, 0 ≤ f x) (m : ℕ) :
    Summable (fun z : Fin m → X => ∏ a, f (z a)) := by
  induction m with
  | zero =>
    classical
    exact (hasSum_fintype _).summable
  | succ m hm =>
    have hp := hf.mul_of_nonneg hm hf₀ (fun z => Finset.prod_nonneg fun a _ => hf₀ (z a))
    let e := Fin.consEquiv (fun _ : Fin (m + 1) => X)
    apply e.summable_iff.mp
    refine hp.congr fun z => ?_
    simp only [Function.comp_apply, e, Fin.consEquiv_apply, Fin.prod_univ_succ,
      Fin.cons_zero, Fin.cons_succ]

private noncomputable def diameter {X : Type} {m : ℕ} (dist : X → X → ℝ)
    (I : Fin (m + 1) → X) : ℝ :=
  ⨆ a, ⨆ b, dist (I a) (I b)

private theorem le_diameter {X : Type} {m : ℕ} (dist : X → X → ℝ)
    (I : Fin (m + 1) → X) (a b : Fin (m + 1)) :
    dist (I a) (I b) ≤ diameter dist I := by
  unfold diameter
  calc
    dist (I a) (I b) ≤ ⨆ j, dist (I a) (I j) :=
      le_ciSup (Finite.bddAbove_range (fun j => dist (I a) (I j))) b
    _ ≤ ⨆ i, ⨆ j, dist (I i) (I j) :=
      le_ciSup (Finite.bddAbove_range (fun i => ⨆ j, dist (I i) (I j))) a

private theorem diameter_project_le {X : Type} [AddCommGroup X] (P : Periods X)
    {m : ℕ} (I : Fin (m + 1) → Lattice) :
    diameter P.dist (fun a => P.proj (I a)) ≤ diameter (fun x y => euclNorm (x - y)) I := by
  refine ciSup_le fun a => ciSup_le fun b => ?_
  exact (ObsTorus.dist_sub_le P (I a) (I b)).trans
    (le_diameter (fun x y => euclNorm (x - y)) I a b)

private theorem sum_le_of_injective {α β : Type} (f : β → ℝ) (hf : Summable f)
    (hf₀ : ∀ x, 0 ≤ f x) (u : α → β) (hu : Function.Injective u) :
    Summable (f ∘ u) ∧ (∑' a, f (u a)) ≤ ∑' b, f b := by
  let e := Equiv.ofInjective u hu
  have hs : Summable (f ∘ u) := e.summable_iff.mpr (hf.subtype (· ∈ Set.range u))
  refine ⟨hs, ?_⟩
  calc
    (∑' a, f (u a)) = ∑' b : Set.range u, f b := e.tsum_eq (f ∘ Subtype.val)
    _ ≤ ∑' b, f b := hf.tsum_subtype_le f (Set.range u) hf₀

private theorem tuple_lift_majorant {X : Type} [AddCommGroup X] (P : Periods X)
    {m : ℕ} (I : Fin (m + 1) → X) {r : ℝ} (hr : 0 < r) :
    let f (u : Fin m → Lattice) := ∏ a, Real.exp (-r * euclNorm (u a))
    let g (z : (a : Fin m) → {z : Lattice // P.proj z = I a.succ}) :=
      ∏ a, Real.exp (-r * euclNorm ((z a : Lattice) - P.lift (I 0)))
    Summable g ∧ (∑' z, g z) ≤ ∑' u, f u := by
  dsimp only
  let e (z : (a : Fin m) → {z : Lattice // P.proj z = I a.succ}) (a : Fin m) :=
    (z a : Lattice) - P.lift (I 0)
  have he : Function.Injective e := by
    intro x y h
    funext a
    apply Subtype.ext
    have ha : (x a : Lattice) - P.lift (I 0) = (y a : Lattice) - P.lift (I 0) :=
      congrFun h a
    exact sub_left_inj.mp ha
  let f (u : Fin m → Lattice) := ∏ a, Real.exp (-r * euclNorm (u a))
  have hf : Summable f :=
    summable_prod_fin (summable_lattice_exp hr) (fun _ => (Real.exp_pos _).le) m
  have hf₀ (u : Fin m → Lattice) : 0 ≤ f u := Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le
  exact sum_le_of_injective f hf hf₀ e he

private theorem weighted_entry_bound {d m : ℕ} {h B : ℝ}
    {T : DriftTensor d Lattice (m + 1)} (hB : 0 ≤ B)
    (hT : driftTensorNorm (fun x y => euclNorm (x - y)) h T ≤ ENNReal.ofReal B)
    (I : Fin (m + 1) → Lattice) (w : Fin (m + 1) → Amb d) (hw : ∀ a, ‖w a‖ ≤ 1) :
    Real.exp (h * diameter (fun x y => euclNorm (x - y)) I) * |T I w| ≤ B := by
  apply (ENNReal.ofReal_le_ofReal_iff hB).mp
  refine le_trans ?_ hT
  unfold driftTensorNorm diameter
  apply le_iSup_of_le I
  apply le_iSup_of_le w
  exact le_iSup_of_le hw le_rfl

private theorem weighted_lift_bound {d m : ℕ} {X : Type} [AddCommGroup X] (P : Periods X)
    {h c r B : ℝ} {T : DriftTensor d Lattice (m + 1)} (hB : 0 ≤ B)
    (hT : driftTensorNorm (fun x y => euclNorm (x - y)) h T ≤ ENNReal.ofReal B)
    (hc : 0 ≤ c) (hr : 0 ≤ r) (hrh : r * (m : ℝ) + c ≤ h)
    (I : Fin (m + 1) → X) (w : Fin (m + 1) → Amb d) (hw : ∀ a, ‖w a‖ ≤ 1)
    (z : (a : Fin m) → {z : Lattice // P.proj z = I a.succ}) :
    Real.exp (c * diameter P.dist I) *
        |T (Fin.cons (P.lift (I 0)) fun a => (z a : Lattice)) w| ≤
      B * ∏ a, Real.exp (-r * euclNorm ((z a : Lattice) - P.lift (I 0))) := by
  let J : Fin (m + 1) → Lattice := Fin.cons (P.lift (I 0)) fun a => (z a : Lattice)
  let D := diameter (fun x y => euclNorm (x - y)) J
  let ℓ (a : Fin m) := euclNorm ((z a : Lattice) - P.lift (I 0))
  have hproj : (fun a => P.proj (J a)) = I := by
    funext a
    refine Fin.cases ?_ (fun b => ?_) a
    · exact P.proj_lift (I 0)
    · exact (z b).property
  have hdiam := diameter_project_le P J
  rw [hproj] at hdiam
  have hD : 0 ≤ D :=
    (ObsTorus.euclNorm_nonneg _).trans (le_diameter (fun x y => euclNorm (x - y)) J 0 0)
  have hsum : ∑ a, ℓ a ≤ (m : ℝ) * D := calc
    (∑ a, ℓ a) ≤ ∑ _ : Fin m, D := by
      apply Finset.sum_le_sum
      intro a _
      exact le_diameter (fun x y => euclNorm (x - y)) J a.succ 0
    _ = _ := by simp
  have hsplit : c * diameter P.dist I - h * D ≤ ∑ a, -r * ℓ a := by
    rw [← Finset.mul_sum]
    nlinarith [mul_le_mul_of_nonneg_left hdiam hc, mul_le_mul_of_nonneg_left hsum hr,
      mul_le_mul_of_nonneg_right hrh hD]
  calc
    Real.exp (c * diameter P.dist I) * |T J w|
        = Real.exp (c * diameter P.dist I - h * D) * (Real.exp (h * D) * |T J w|) := by
      rw [← mul_assoc, ← Real.exp_add, sub_add_cancel]
    _ ≤ Real.exp (c * diameter P.dist I - h * D) * B :=
      mul_le_mul_of_nonneg_left (weighted_entry_bound hB hT J w hw) (Real.exp_pos _).le
    _ ≤ Real.exp (∑ a, -r * ℓ a) * B :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hsplit) hB
    _ = _ := by rw [Real.exp_sum, mul_comm]

/-- The fold at a smaller rate is bounded uniformly over all period groups. -/
theorem tensor_fold_bound (m : ℕ) {h c : ℝ} (hc : 0 ≤ c) (hh : c < h) :
    ∃ A : ℝ, 0 < A ∧
      ∀ {X : Type} [AddCommGroup X] (P : Periods X) {d : ℕ}
        {T : DriftTensor d Lattice (m + 1)} {B : ℝ}, 0 ≤ B →
        driftTensorNorm (fun x y => euclNorm (x - y)) h T ≤ ENNReal.ofReal B →
        driftTensorNorm P.dist c (driftFoldTensor P T) ≤ ENNReal.ofReal (A * B) := by
  let r := (h - c) / ((m : ℝ) + 1)
  have hr : 0 < r := by
    exact div_pos (sub_pos.mpr hh) (by positivity)
  have hrh : r * (m : ℝ) + c ≤ h := by
    have h : r * ((m : ℝ) + 1) = h - c := div_mul_cancel₀ _ (by positivity)
    linarith only [h, hr]
  let f (u : Fin m → Lattice) := ∏ a, Real.exp (-r * euclNorm (u a))
  have hf₀ (u : Fin m → Lattice) : 0 < f u := Finset.prod_pos (fun _ _ => Real.exp_pos _)
  have hf : Summable f :=
    summable_prod_fin (summable_lattice_exp hr) (fun _ => (Real.exp_pos _).le) m
  refine ⟨∑' u, f u, hf.tsum_pos (fun u => (hf₀ u).le) 0 (hf₀ 0), ?_⟩
  intro X _ P d T B hB hT
  unfold driftTensorNorm
  refine iSup_le fun I => iSup_le fun w => iSup_le fun hw => ENNReal.ofReal_le_ofReal ?_
  let J (z : (a : Fin m) → {z : Lattice // P.proj z = I a.succ}) : Fin (m + 1) → Lattice :=
    Fin.cons (P.lift (I 0)) fun a => (z a : Lattice)
  let g (z : (a : Fin m) → {z : Lattice // P.proj z = I a.succ}) :=
    ∏ a, Real.exp (-r * euclNorm ((z a : Lattice) - P.lift (I 0)))
  let W := Real.exp (c * diameter P.dist I)
  change W * |∑' z, T (J z) w| ≤ (∑' u, f u) * B
  obtain ⟨hg, hgB⟩ := tuple_lift_majorant P I hr
  change Summable g at hg
  change (∑' z, g z) ≤ ∑' u, f u at hgB
  have hbound (z : (a : Fin m) → {z : Lattice // P.proj z = I a.succ}) :
      W * |T (J z) w| ≤ B * g z := weighted_lift_bound P hB hT hc hr.le hrh I w hw z
  have hs := (hg.mul_left B).of_nonneg_of_le
    (fun z => mul_nonneg (Real.exp_pos _).le (abs_nonneg (T (J z) w))) hbound
  change Summable (fun z => W * |T (J z) w|) at hs
  have hW : W ≠ 0 := Real.exp_ne_zero _
  have hsum : Summable (fun z => |T (J z) w|) := by
    simpa only [← mul_assoc, inv_mul_cancel₀ hW, one_mul] using hs.mul_left W⁻¹
  have htri : |∑' z, T (J z) w| ≤ ∑' z, |T (J z) w| := by
    simpa only [Real.norm_eq_abs] using
      norm_tsum_le_tsum_norm (f := fun z => T (J z) w) (by simpa only [Real.norm_eq_abs] using hsum)
  calc
    W * |∑' z, T (J z) w| ≤ W * ∑' z, |T (J z) w| :=
      mul_le_mul_of_nonneg_left htri (Real.exp_pos _).le
    _ ≤ B * ∑' z, g z := by
      simpa only [tsum_mul_left] using hs.tsum_le_tsum hbound (hg.mul_left B)
    _ ≤ B * ∑' u, f u := mul_le_mul_of_nonneg_left hgB hB
    _ = _ := mul_comm _ _

/-- Absolute convergence for unit outer directions from the entry norm. -/
theorem weighted_fold_summable {d m : ℕ} {X : Type} [AddCommGroup X]
    (P : Periods X) {h B : ℝ} (hh : 0 < h) (hB : 0 ≤ B)
    {T : DriftTensor d Lattice (m + 1)}
    (hT : driftTensorNorm (fun x y => euclNorm (x - y)) h T ≤ ENNReal.ofReal B)
    (I : Fin (m+1) → X) (w : Fin (m+1) → Amb d) (hw : ∀ i, ‖w i‖ ≤ 1) :
    Summable (fun z : (a : Fin m) → {z : Lattice // P.proj z = I a.succ} =>
      |T (Fin.cons (P.lift (I 0)) fun a => (z a).val) w|) := by
  let r := h / ((m : ℝ) + 1)
  have hr : 0 < r := by positivity
  have hrh : r * (m : ℝ) + 0 ≤ h := by
    have he : r * ((m : ℝ) + 1) = h := div_mul_cancel₀ _ (by positivity)
    linarith
  have hs := (tuple_lift_majorant P I hr).1
  apply (hs.mul_left B).of_nonneg_of_le (fun _ => abs_nonneg _)
  intro z
  simpa only [zero_mul, Real.exp_zero, one_mul] using
    weighted_lift_bound P hB hT (c := 0) le_rfl hr.le hrh I w hw z

/-- Anchored action coefficients are absolutely summable with an exponential
weight on the lengths of all relative fine displacements. -/
theorem anchored_tensor_weighted_sum {d m : ℕ} {h r B : ℝ}
    (T : DriftTensor d Lattice (m + 1)) (hB : 0 ≤ B) (hr : 0 ≤ r)
    (hh : r * (m : ℝ) < h)
    (hT : driftTensorNorm (fun x y => euclNorm (x - y)) h T ≤ ENNReal.ofReal B)
    (w : Fin (m + 1) → Amb d) (hw : ∀ a, ‖w a‖ ≤ 1) :
    let q := (h - r * (m : ℝ)) / ((m : ℝ) + 1)
    let g (z : Fin m → Lattice) := ∏ a, Real.exp (-q * euclNorm (z a))
    let f (z : Fin m → Lattice) :=
      |T (Fin.cons 0 z) w| * Real.exp (r * ∑ a, euclNorm (z a))
    Summable f ∧ (∑' z, f z) ≤ B * ∑' z, g z := by
  intro q g f
  have hq : 0 < q := div_pos (sub_pos.mpr hh) (by positivity)
  have hg : Summable g :=
    summable_prod_fin (summable_lattice_exp hq) (fun _ => (Real.exp_pos _).le) _
  have hbound (z : Fin m → Lattice) : f z ≤ B * g z := by
    let I := Fin.cons (α := fun _ : Fin (m + 1) => Lattice) 0 z
    let D := diameter (fun x y => euclNorm (x - y)) I
    have hn (a : Fin m) : euclNorm (z a) ≤ D := by
      simpa only [I, Fin.cons_succ, Fin.cons_zero, sub_zero] using
        le_diameter (fun x y => euclNorm (x - y)) I a.succ 0
    have hD : 0 ≤ D :=
      (ObsTorus.euclNorm_nonneg _).trans (le_diameter (fun x y => euclNorm (x - y)) I 0 0)
    have hsum : ∑ a, euclNorm (z a) ≤ (m : ℝ) * D := calc
      _ ≤ ∑ _ : Fin m, D := Finset.sum_le_sum fun a _ => hn a
      _ = _ := by simp
    have hq' : q * ((m : ℝ) + 1) = h - r * (m : ℝ) := div_mul_cancel₀ _ (by positivity)
    have hcoef : (r + q) * (m : ℝ) ≤ h := by linarith
    have he : r * (∑ a, euclNorm (z a)) - h * D ≤ -q * ∑ a, euclNorm (z a) := by
      linarith only [mul_le_mul_of_nonneg_left hsum (add_nonneg hr hq.le),
        mul_le_mul_of_nonneg_right hcoef hD]
    dsimp only [f, g]
    rw [← Real.exp_sum, ← Finset.mul_sum]
    calc
      _ = (Real.exp (h * D) * |T I w|) *
          Real.exp (r * ∑ a, euclNorm (z a) - h * D) := by
        have hexp : Real.exp (h * D) * Real.exp (r * ∑ a, euclNorm (z a) - h * D) =
            Real.exp (r * ∑ a, euclNorm (z a)) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [mul_right_comm, hexp, mul_comm]
      _ ≤ B * Real.exp (r * ∑ a, euclNorm (z a) - h * D) :=
        mul_le_mul_of_nonneg_right (weighted_entry_bound hB hT I w hw) (Real.exp_pos _).le
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) hB
  have hf := (hg.mul_left B).of_nonneg_of_le
    (fun z => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) hbound
  refine ⟨hf, ?_⟩
  rw [← tsum_mul_left]
  exact hf.tsum_le_tsum hbound (hg.mul_left B)

private theorem unit_ball_opNorm_bound {d n : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin n => Amb d) ℝ) {B : ℝ}
    (hB : 0 ≤ B) (hA : ∀ w, (∀ i, ‖w i‖ ≤ 1) → |A w| ≤ B) : ‖A‖ ≤ B := by
  apply A.opNorm_le_bound hB
  intro w
  by_cases h : ∀ i, w i ≠ 0
  · let u (i : Fin n) := ‖w i‖⁻¹ • w i
    have hu (i : Fin n) : ‖u i‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (h i))]
    have hu' : (fun i => ‖w i‖ • u i) = w := by
      funext i
      simp only [u, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (h i)), one_smul]
    have he := A.map_smul_univ (fun i => ‖w i‖) u
    rw [hu'] at he
    rw [he, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Finset.prod_nonneg fun _ _ => norm_nonneg _), mul_comm B]
    exact mul_le_mul_of_nonneg_left (hA u fun i => (hu i).le)
      (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  · obtain ⟨i, hi⟩ := not_forall.mp h
    rw [A.map_coord_zero i (not_not.mp hi), norm_zero]
    positivity

theorem periodized_tensor_multilinear {d n : ℕ} {X : Type} [AddCommGroup X] (P : Periods X)
    {h : ℝ} (hh : 0 < h) (T : DriftTensor d Lattice (n + 1)) (hT : IsDriftTensor h T)
    (I : Fin (n + 1) → X) :
    ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin (n + 1) => Amb d) ℝ,
      ∀ w, driftFoldTensor P T I w = A w := by
  classical
  let B := (driftTensorNorm (fun x y => euclNorm (x - y)) h T).toReal
  have hB : 0 ≤ B := ENNReal.toReal_nonneg
  have hb : driftTensorNorm (fun x y => euclNorm (x - y)) h T ≤ ENNReal.ofReal B := by
    have hs : (fun x y : Lattice => euclNorm (x - y)) = (fun x y => euclNorm (y - x)) := by
      funext x y
      rw [← neg_sub, ObsTorus.euclNorm_neg]
    rw [← ENNReal.ofReal_toReal (show driftTensorNorm _ h T ≠ ∞ from hs.symm ▸ hT.1.ne)]
  choose A hA using hT.2.1
  let r := h / ((n : ℝ) + 1)
  have hr : 0 < r := div_pos hh (by positivity)
  have hrh : r * (n : ℝ) + 0 ≤ h := by
    have he : r * ((n : ℝ) + 1) = h := div_mul_cancel₀ _ (by positivity)
    linarith only [he, hr]
  let Z := (i : Fin n) → {z : Lattice // P.proj z = I i.succ}
  let J (z : Z) : Fin (n + 1) → Lattice := Fin.cons (P.lift (I 0)) (fun i => (z i).val)
  let g (z : Z) := ∏ a, Real.exp (-r * euclNorm ((z a).val - P.lift (I 0)))
  have hg : Summable g := (tuple_lift_majorant P I hr).1
  have hn (z : Z) : ‖A (J z)‖ ≤ B * g z := by
    apply unit_ball_opNorm_bound _
      (mul_nonneg hB (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le))
    intro w hw
    have he := weighted_lift_bound P hB hb (c := 0) le_rfl hr.le hrh I w hw z
    simpa only [zero_mul, Real.exp_zero, one_mul, hA, J, g] using he
  have hs : Summable (fun z : Z => A (J z)) :=
    ((hg.mul_left B).of_nonneg_of_le (fun z => norm_nonneg (A (J z))) hn).of_norm
  refine ⟨∑' z : Z, A (J z), fun w => ?_⟩
  change (∑' z : Z, T (J z) w) = _
  simp_rw [hA]
  exact (hs.hasSum.map (ContinuousMultilinearMap.applyAddHom w) (continuous_eval_const w)).tsum_eq

end SigmaModel.DriftMapFold

