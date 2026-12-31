module

public import SigmaModel.Proofs.Drift.HighPrediction.TensorNorm
public import SigmaModel.Proofs.Drift.HighPrediction.Geometry

/-!
# Anchored sums for `DriftHighPrediction`

L2369–L2372. Fine relative displacements are summed at the input rate.
One anchor block supplies the area factor while the coarse triangle
inequality retains exponential decay at the output.
-/

public section

namespace SigmaModel.DriftHighPrediction

theorem prod_mass {X : Type} {f : X → ℝ} (hf : Summable f) (h₀ : ∀ x, 0 ≤ f x) (k : ℕ) :
    Summable (fun z : Fin k → X => ∏ a, f (z a)) ∧
      (∑' z : Fin k → X, ∏ a, f (z a)) = (∑' x, f x) ^ k := by
  induction k with
  | zero =>
    exact ⟨(hasSum_fintype _).summable, by simp [tsum_fintype]⟩
  | succ k ih =>
    let e := Fin.consEquiv (fun _ : Fin (k + 1) => X)
    have hs := hf.mul_of_nonneg ih.1 h₀ (fun z => Finset.prod_nonneg fun a _ => h₀ (z a))
    have he : ((fun z : Fin (k + 1) → X => ∏ a, f (z a)) ∘ e) =
        fun p : X × (Fin k → X) => f p.1 * ∏ a, f (p.2 a) := by
      funext p
      simp only [e, Function.comp_apply, Fin.consEquiv_apply, Fin.prod_univ_succ,
        Fin.cons_zero, Fin.cons_succ]
    refine ⟨e.summable_iff.mp (he.symm ▸ hs), ?_⟩
    rw [← e.tsum_eq]
    change (∑' z, ((fun q : Fin (k + 1) → X => ∏ a, f (q a)) ∘ e) z) = _
    rw [he, hs.tsum_prod]
    simp only [tsum_mul_left, ih.2, tsum_mul_right, pow_succ']

theorem majorant_sum {X : Type} {k : ℕ} {u : X → ℝ} {v : X → X → ℝ} {B : ℝ}
    (hu : Summable u) (hu₀ : ∀ x, 0 ≤ u x) (_hB : 0 ≤ B)
    (hv : ∀ x, Summable (v x) ∧ (∑' y, v x y) ≤ B) (hv₀ : ∀ x y, 0 ≤ v x y) :
    Summable (fun J : X × (Fin k → X) => u J.1 * ∏ i, v J.1 (J.2 i)) ∧
      (∑' J : X × (Fin k → X), u J.1 * ∏ i, v J.1 (J.2 i)) ≤ (∑' x, u x) * B ^ k := by
  let f (J : X × (Fin k → X)) := u J.1 * ∏ i, v J.1 (J.2 i)
  have hf₀ : ∀ J, 0 ≤ f J := fun J =>
    mul_nonneg (hu₀ J.1) (Finset.prod_nonneg fun i _ => hv₀ _ _)
  have hs (x : X) := prod_mass (hv x).1 (hv₀ x) k
  have hrow (x : X) : (∑' z, f (x, z)) = u x * (∑' y, v x y) ^ k := by
    simp only [f, tsum_mul_left, (hs x).2]
  have hle (x : X) : (∑' z, f (x, z)) ≤ u x * B ^ k := by
    rw [hrow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (tsum_nonneg (hv₀ x)) (hv x).2 k) (hu₀ x)
  have hts := (hu.mul_right (B ^ k)).of_nonneg_of_le
    (fun x => tsum_nonneg (fun z => hf₀ (x, z))) hle
  have hsum : Summable f := (summable_prod_of_nonneg hf₀).2
    ⟨fun x => (hs x).1.mul_left (u x), hts⟩
  exact ⟨hsum, by
    rw [hsum.tsum_prod, ← tsum_mul_right]
    exact hts.tsum_le_tsum hle (hu.mul_right _)⟩

private theorem anchored_decay {X : Type} [AddCommGroup X] (P : Periods X) {k : ℕ}
    (x : X) (J : Fin k → X) {h : ℝ} (hh : 0 ≤ h) (hk : k ≤ 6) :
    Real.exp (-(h / 2) * tupleDiameter P.dist (Fin.cons x J)) ≤
      ∏ a, Real.exp (-(h / 12) * P.dist x (J a)) := by
  let D := tupleDiameter P.dist (Fin.cons x J)
  have hD : 0 ≤ D := (dist_nonneg P x x).trans (dist_le_tupleDiameter (Fin.cons x J) 0 0)
  have hsum : (∑ a, P.dist x (J a)) ≤ (k : ℝ) * D := by
    calc
      _ ≤ ∑ _ : Fin k, D := Finset.sum_le_sum fun a _ =>
        dist_le_tupleDiameter (Fin.cons x J) 0 a.succ
      _ = _ := by simp
  rw [← Real.exp_sum, ← Finset.mul_sum, Real.exp_le_exp]
  have h₁ := mul_le_mul_of_nonneg_left hsum (show 0 ≤ h / 12 by positivity)
  have h₂ := mul_le_mul_of_nonneg_right (show (k : ℝ) ≤ 6 by exact_mod_cast hk) hD
  have h₃ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ h / 12 by positivity)
  change -(h / 2) * D ≤ -(h / 12) * ∑ a, P.dist x (J a)
  linarith only [h₁, h₃]

private theorem coarse_decay {Y : Type} [AddCommGroup Y] (Q : Periods Y) {m : ℕ}
    [Nonempty (Fin m)] (I : Fin m → Y) (b : Y) (i₀ : Fin m) {a : ℝ} (ha : 0 ≤ a) :
    (∏ i, Real.exp (-a * Q.dist b (I i))) ≤
      Real.exp (-(a / 4) * tupleDiameter Q.dist I) * Real.exp (-(a / 2) * Q.dist b (I i₀)) := by
  have hf (i : Fin m) : Q.dist b (I i) ≤ ∑ j, Q.dist b (I j) :=
    Finset.single_le_sum (fun j _ => dist_nonneg Q b (I j)) (Finset.mem_univ i)
  have hD : tupleDiameter Q.dist I ≤ 2 * ∑ i, Q.dist b (I i) := by
    apply tupleDiameter_le
    intro i j
    have ht := dist_triangle Q (I i) b (I j)
    rw [dist_symm Q (I i) b] at ht
    exact ht.trans ((add_le_add (hf i) (hf j)).trans_eq (two_mul _).symm)
  rw [← Real.exp_sum, ← Real.exp_add, ← Finset.mul_sum, Real.exp_le_exp]
  have hD' := mul_le_mul_of_nonneg_left hD (show 0 ≤ a / 4 by positivity)
  have hf' := mul_le_mul_of_nonneg_left (hf i₀) (show 0 ≤ a / 2 by positivity)
  linarith only [hD', hf']

theorem anchored_bound {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    {φ : ℝ → ℝ} {L : ℕ} (hL : 0 < L) (P : Periods X) (Q : Periods Y)
    (hp : P.IsCoarse (ordinaryGrid φ L) Q) {m k : ℕ} [Nonempty (Fin m)]
    (hk : k ≤ 6) (I : Fin m → Y) (i₀ : Fin m) {a h K : ℝ}
    (ha : 0 < a) (hh : 0 < h) (hK : 0 ≤ K) (f : X × (Fin k → X) → ℝ)
    (hf : ∀ J, |f J| ≤
      K * Real.exp (-(h / 2) * tupleDiameter P.dist (Fin.cons J.1 J.2)) *
        ∏ i, Real.exp (-a * Q.dist (P.blockOf (ordinaryGrid φ L) Q J.1) (I i))) :
    Summable (fun J => |f J|) ∧
      |∑' J, f J| ≤
        K * ((L : ℝ) ^ 2 * latticeExpSum (a / 2)) * (latticeExpSum (h / 12)) ^ k *
          Real.exp (-(a / 4) * tupleDiameter Q.dist I) := by
  let b := P.blockOf (ordinaryGrid φ L) Q
  let u x := Real.exp (-(a / 2) * Q.dist (b x) (I i₀))
  let v x y := Real.exp (-(h / 12) * P.dist x y)
  let D := Real.exp (-(a / 4) * tupleDiameter Q.dist I)
  let M (J : X × (Fin k → X)) := u J.1 * ∏ i, v J.1 (J.2 i)
  have hu := block_exp_mass hL hp (half_pos ha) (I i₀)
  have hB : 0 < h / 12 := by positivity
  have hv x := dist_exp_mass P hB x
  have hm := majorant_sum (k := k) hu.1 (fun _ => Real.exp_nonneg _)
    (latticeExpSum_pos hB).le hv (fun _ _ => Real.exp_nonneg _)
  have hle (J : X × (Fin k → X)) : |f J| ≤ (K * D) * M J := by
    calc
      _ ≤ _ := hf J
      _ ≤ K * (∏ i, v J.1 (J.2 i)) * (D * u J.1) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (anchored_decay P J.1 J.2 hh.le hk) hK)
          (coarse_decay Q I (b J.1) i₀ ha.le) (Finset.prod_nonneg fun _ _ => Real.exp_nonneg _)
          (mul_nonneg hK (Finset.prod_nonneg fun _ _ => Real.exp_nonneg _))
      _ = _ := by dsimp only [M]; ring
  have hs := (hm.1.mul_left (K * D)).of_nonneg_of_le (fun _ => abs_nonneg _) hle
  refine ⟨hs, ?_⟩
  have hf₀ : Summable (fun J => ‖f J‖) := by simpa only [Real.norm_eq_abs] using hs
  have hn : |∑' J, f J| ≤ ∑' J, |f J| := by
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hf₀
  refine hn.trans ?_
  refine (hs.tsum_le_tsum hle (hm.1.mul_left (K * D))).trans ?_
  change (∑' J, (K * D) * M J) ≤ _
  rw [tsum_mul_left]
  have hM := hm.2.trans (mul_le_mul_of_nonneg_right hu.2 (pow_nonneg (latticeExpSum_pos hB).le _))
  exact (mul_le_mul_of_nonneg_left hM (mul_nonneg hK (Real.exp_nonneg _))).trans_eq (by ring)

end SigmaModel.DriftHighPrediction
