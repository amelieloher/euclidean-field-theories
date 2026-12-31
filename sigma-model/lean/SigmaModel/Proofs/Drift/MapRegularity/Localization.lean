module

public import SigmaModel.Defs.Drift.Tensors
public import SigmaModel.Proofs.Obs.TorusStep.Distance
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Localized entries for `DriftMapRegularity`

A tensor can be bounded by a star based at its first site, as at L2343–2347.
The star pays for the summation over lifts and retains a diameter weight.
-/

public section

open scoped ENNReal

namespace SigmaModel.DriftMapRegularity

open ObsTorus

noncomputable section

theorem entry_abs_le {d m : ℕ} {X : Type} {dist : X → X → ℝ} {h B : ℝ}
    (hB : 0 ≤ B) {T : DriftTensor d X m} (hT : driftTensorNorm dist h T ≤ ENNReal.ofReal B)
    (I : Fin m → X) (w : Fin m → Amb d) (hw : ∀ i, ‖w i‖ ≤ 1) :
    |T I w| ≤ B * Real.exp (-h * ⨆ (a : Fin m) (b : Fin m), dist (I a) (I b)) := by
  let D := ⨆ (a : Fin m) (b : Fin m), dist (I a) (I b)
  have hEntry : ENNReal.ofReal (Real.exp (h * D) * |T I w|) ≤ driftTensorNorm dist h T := by
    unfold driftTensorNorm
    exact le_iSup_of_le I (le_iSup_of_le w (le_iSup_of_le hw le_rfl))
  have h' : Real.exp (h * D) * |T I w| ≤ B :=
    (ENNReal.ofReal_le_ofReal_iff hB).mp (hEntry.trans hT)
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  exact (mul_comm _ _).trans_le h'

private theorem summable_exp_int {a : ℝ} (ha : 0 < a) :
    Summable (fun z : ℤ => Real.exp (-a * |(z : ℝ)|)) := by
  have h := Real.summable_exp_nat_mul_iff.mpr (neg_neg_of_pos ha)
  apply summable_int_iff_summable_nat_and_neg.mpr
  constructor <;> simpa [mul_comm a] using h

theorem summable_exp_lattice {a : ℝ} (ha : 0 < a) :
    Summable (fun z : Lattice => Real.exp (-a * euclNorm z)) := by
  let e : ℤ × ℤ ≃ Lattice :=
    (Equiv.prodCongr (Equiv.refl ℤ) (Equiv.funUnique (Fin 1) ℤ).symm).trans
      (Fin.consEquiv (fun _ => ℤ))
  have h := (summable_exp_int (half_pos ha)).mul_of_nonneg (summable_exp_int (half_pos ha))
    (fun _ => Real.exp_nonneg _) (fun _ => Real.exp_nonneg _)
  apply e.summable_iff.mp
  refine h.of_nonneg_of_le (fun _ => Real.exp_nonneg _) fun z => ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h0 := coord_abs_le (e z) 0
  have h1 := coord_abs_le (e z) 1
  change |(z.1 : ℝ)| ≤ _ at h0
  change |(z.2 : ℝ)| ≤ _ at h1
  linarith [mul_le_mul_of_nonneg_left h0 ha.le, mul_le_mul_of_nonneg_left h1 ha.le]

theorem summable_slots {X : Type*} {f : X → ℝ} (hf : Summable f)
    (h0 : ∀ x, 0 ≤ f x) (n : ℕ) :
    Summable (fun x : Fin n → X => ∏ i, f (x i)) ∧
      (∑' x : Fin n → X, ∏ i, f (x i)) = (∑' x, f x) ^ n := by
  induction n with
  | zero =>
    constructor
    · exact (hasSum_fintype _).summable
    · simp [tsum_fintype]
  | succ n ih =>
    let e := Fin.consEquiv fun _ : Fin (n + 1) => X
    have h := hf.mul_of_nonneg ih.1 h0 (fun x => Finset.prod_nonneg fun i _ => h0 (x i))
    have he (z : X × (Fin n → X)) : (∏ i, f (e z i)) = f z.1 * ∏ i, f (z.2 i) := by
      simp [e, Fin.consEquiv, Fin.prod_univ_succ]
    refine ⟨e.summable_iff.mp (h.congr fun z => (he z).symm), ?_⟩
    rw [← e.tsum_eq]
    simp_rw [he]
    rw [← hf.tsum_mul_tsum ih.1 h, ih.2, pow_succ']

private theorem le_diameter {X : Type} (dist : X → X → ℝ) {m : ℕ} (I : Fin m → X)
    (i j : Fin m) :
    dist (I i) (I j) ≤ ⨆ (a : Fin m) (b : Fin m), dist (I a) (I b) :=
  (le_ciSup (Set.finite_range (fun b : Fin m => dist (I i) (I b))).bddAbove j).trans
    (le_ciSup (Set.finite_range (fun a : Fin m => ⨆ b : Fin m, dist (I a) (I b))).bddAbove i)

private theorem finite_exp_bound {X : Type} [AddCommGroup X] [Fintype X] (P : Periods X)
    {a : ℝ} (ha : 0 < a) (x : X) :
    ∑ y, Real.exp (-a * P.dist x y) ≤ ∑' z : Lattice, Real.exp (-a * euclNorm z) := by
  choose z hz hnorm using exists_shortest P x
  have hinj : Function.Injective z := by
    intro y y' h
    simpa only [hz, sub_left_inj] using congrArg P.proj h
  have hs := summable_exp_lattice ha
  calc
    _ = ∑ y : X, Real.exp (-a * euclNorm (z y)) := Finset.sum_congr rfl fun y _ => by rw [hnorm]
    _ = ∑' y : X, Real.exp (-a * euclNorm (z y)) := (tsum_fintype _).symm
    _ ≤ _ := (hs.comp_injective hinj).tsum_le_tsum_of_inj z hinj
      (fun _ _ => Real.exp_nonneg _) (fun _ => le_rfl) hs

theorem folded_tensor_bound {d n : ℕ} {X : Type} [AddCommGroup X] (P : Periods X)
    {h B : ℝ} (hh : 0 < h) (hB : 0 ≤ B) {T : DriftTensor d Lattice (n + 1)}
    (hT : driftTensorNorm (fun x y => euclNorm (y - x)) h T ≤ ENNReal.ofReal B)
    (I : Fin (n + 1) → X) (w : Fin (n + 1) → Amb d) (hw : ∀ i, ‖w i‖ ≤ 1) :
    let a := h / (2 * (n + 1))
    let S := ∑' z : Lattice, Real.exp (-a * euclNorm z)
    let D := ⨆ (i : Fin (n + 1)) (j : Fin (n + 1)), P.dist (I i) (I j)
    Summable (fun z : (i : Fin n) → {z : Lattice // P.proj z = I i.succ} =>
      |T (Fin.cons (P.lift (I 0)) fun i => (z i : Lattice)) w|) ∧
    |driftFoldTensor P T I w| ≤ B * S ^ n * Real.exp (-(h / 2) * D) := by
  dsimp only
  let a : ℝ := h / (2 * (n + 1))
  let S := ∑' z : Lattice, Real.exp (-a * euclNorm z)
  let D := ⨆ (i : Fin (n + 1)) (j : Fin (n + 1)), P.dist (I i) (I j)
  let Z := (i : Fin n) → {z : Lattice // P.proj z = I i.succ}
  let J (z : Z) : Fin (n + 1) → Lattice := Fin.cons (P.lift (I 0)) fun i => (z i : Lattice)
  let f (z : Fin n → Lattice) := ∏ i, Real.exp (-a * euclNorm (z i))
  let e (z : Z) : Fin n → Lattice := fun i => (z i : Lattice) - P.lift (I 0)
  have he : Function.Injective e := by
    intro z z' h
    funext i
    exact Subtype.ext (sub_left_inj.mp (congrFun h i))
  have ha : 0 < a := by dsimp [a]; positivity
  have hf := summable_slots (summable_exp_lattice ha) (fun _ => Real.exp_nonneg _) n
  have hpoint (z : Z) : |T (J z) w| ≤ (B * Real.exp (-(h / 2) * D)) * f (e z) := by
    let R := ⨆ (i : Fin (n + 1)) (j : Fin (n + 1)), euclNorm (J z j - J z i)
    have hJ (i : Fin (n + 1)) : P.proj (J z i) = I i := by
      refine Fin.cases ?_ (fun j => ?_) i
      · exact P.proj_lift _
      · exact (z j).property
    have hDR : D ≤ R := by
      refine ciSup_le fun i => ciSup_le fun j => ?_
      exact (ObsTorus.dist_le P (by rw [map_sub, hJ, hJ])).trans
        (le_diameter (fun x y => euclNorm (y - x)) (J z) i j)
    have hR : 0 ≤ R :=
      (euclNorm_nonneg _).trans (le_diameter (fun x y => euclNorm (y - x)) (J z) 0 0)
    have hfR : ∑ i, euclNorm (e z i) ≤ (n : ℝ) * R := by
      calc
        _ ≤ ∑ _ : Fin n, R := Finset.sum_le_sum fun i _ =>
          le_diameter (fun x y => euclNorm (y - x)) (J z) 0 i.succ
        _ = _ := by simp
    have hRate : a * (n : ℝ) ≤ h / 2 := by
      dsimp only [a]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    calc
      _ ≤ B * Real.exp (-h * R) := entry_abs_le hB hT (J z) w hw
      _ ≤ (B * Real.exp (-(h / 2) * D)) * f (e z) := by
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ hB
        simp only [f, ← Real.exp_sum, ← Real.exp_add, ← Finset.mul_sum]
        apply Real.exp_le_exp.mpr
        have h1 := mul_le_mul_of_nonneg_left hfR ha.le
        have h2 := mul_le_mul_of_nonneg_right hRate hR
        have h3 := mul_le_mul_of_nonneg_left hDR (half_pos hh).le
        linarith
  have hfz := hf.1.comp_injective he
  have hs := (hfz.mul_left (B * Real.exp (-(h / 2) * D))).of_nonneg_of_le
    (fun z => abs_nonneg (T (J z) w)) hpoint
  refine ⟨hs, ?_⟩
  change |∑' z : Z, T (J z) w| ≤ _
  have hnorm : Summable (fun z : Z => ‖T (J z) w‖) := by simpa [Real.norm_eq_abs] using hs
  have hsum := norm_tsum_le_tsum_norm hnorm
  simp only [Real.norm_eq_abs] at hsum
  refine hsum.trans ((hs.tsum_le_tsum hpoint (hfz.mul_left _)).trans ?_)
  rw [tsum_mul_left]
  have heS : ∑' z : Z, f (e z) ≤ S ^ n := by
    rw [← hf.2]
    exact hfz.tsum_le_tsum_of_inj e he
      (fun _ _ => Finset.prod_nonneg fun _ _ => Real.exp_nonneg _) (fun _ => le_rfl) hf.1
  calc
    _ ≤ (B * Real.exp (-(h / 2) * D)) * S ^ n :=
      mul_le_mul_of_nonneg_left heS (mul_nonneg hB (Real.exp_nonneg _))
    _ = _ := by ring

/-- A common length controlling the outer diameter and each distance to the fixed
root gives a summable majorant, uniformly on compatible quotients. -/
theorem sum_exp_length {X : Type} [AddCommGroup X] [Fintype X] (P : Periods X)
    {n : ℕ} {a B D : ℝ} (ha : 0 < a) (hB : 0 ≤ B) (root : X)
    (len term : (Fin n → X) → ℝ)
    (hlen : ∀ x, 0 ≤ len x)
    (hroot : ∀ x i, P.dist root (x i) ≤ len x) (hD : ∀ x, D ≤ len x)
    (hterm : ∀ x, |term x| ≤ B * Real.exp (-a * len x)) :
    let b := a / (2 * (n + 1))
    Real.exp ((a / 2) * D) * |∑ x, term x| ≤
      B * (∑' z : Lattice, Real.exp (-b * euclNorm z)) ^ n := by
  classical
  dsimp only
  let b : ℝ := a / (2 * (n + 1))
  let W (x : X) := Real.exp (-b * P.dist root x)
  let S := ∑' z : Lattice, Real.exp (-b * euclNorm z)
  have hb : 0 < b := by dsimp [b]; positivity
  have hbn : b * (n : ℝ) ≤ a / 2 := by
    dsimp only [b]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have hpoint (x : Fin n → X) :
      Real.exp ((a / 2) * D) * |term x| ≤ B * ∏ i, W (x i) := by
    refine (mul_le_mul_of_nonneg_left (hterm x) (Real.exp_pos _).le).trans ?_
    rw [mul_left_comm, ← Real.exp_add, show (∏ i, W (x i)) =
      Real.exp (-b * ∑ i, P.dist root (x i)) by
        simp only [W, ← Real.exp_sum, ← Finset.mul_sum]]
    apply mul_le_mul_of_nonneg_left _ hB
    apply Real.exp_le_exp.mpr
    have hsum : ∑ i, P.dist root (x i) ≤ (n : ℝ) * len x := by
      exact (Finset.sum_le_sum (fun i _ => hroot x i)).trans_eq (by simp)
    have h1 := mul_le_mul_of_nonneg_left hsum hb.le
    have h2 := mul_le_mul_of_nonneg_right hbn (hlen x)
    have h3 := mul_le_mul_of_nonneg_left (hD x) (half_pos ha).le
    rw [← mul_assoc] at h1
    linarith
  calc
    _ ≤ ∑ x, Real.exp ((a / 2) * D) * |term x| := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (Real.exp_pos _).le
    _ ≤ ∑ x : Fin n → X, B * ∏ i, W (x i) := Finset.sum_le_sum fun x _ => hpoint x
    _ = B * (∑ y, W y) ^ n := by rw [← Finset.mul_sum, ← Fintype.prod_sum]; simp
    _ ≤ B * S ^ n :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => Real.exp_nonneg _)
          (finite_exp_bound P hb root) n) hB

end

end SigmaModel.DriftMapRegularity

