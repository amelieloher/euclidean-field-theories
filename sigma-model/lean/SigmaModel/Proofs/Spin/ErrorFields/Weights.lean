module

public import SigmaModel.Proofs.Spin.Grouped.Weights
public import SigmaModel.Proofs.Spin.Linear.Row

/-!
# Spatial profiles for the local error fields (L3570, L3586–L3589).
-/

public section

namespace SigmaModel.SpinErrorFieldsBounds

theorem decay_nonneg {d : ℝ} (hd : 0 ≤ d) : 0 ≤ spinDecay d := by
  unfold spinDecay
  positivity

theorem decay_le_one {d : ℝ} (hd : 0 ≤ d) : spinDecay d ≤ 1 := by
  unfold spinDecay
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))

theorem decay_anti {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    spinDecay b ≤ spinDecay a := by
  unfold spinDecay
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) _)

theorem decay_triangle_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : c ≤ a + b) : spinDecay b ≤ (1 + a)^10 * spinDecay c := by
  unfold spinDecay
  rw [← div_eq_mul_inv, ← one_div]
  apply (div_le_div_iff₀ (by positivity : 0 < (1 + b)^10)
    (by positivity : 0 < (1 + c)^10)).mpr
  rw [one_mul, ← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  nlinarith

theorem decay_conv : ∃ C : ℝ, 0 < C ∧
    ∀ {G : Type} [AddCommGroup G] [Fintype G] (T : Periods G) (x o : G),
    ∑ y, spinDecay (T.dist x y) * spinDecay (T.dist y o) ≤ C * spinDecay (T.dist x o) := by
  obtain ⟨C,hC,hs⟩ := SpinGrouped.weight_sum
  refine ⟨2^10*(2*C), by positivity, ?_⟩
  intro G _ _ T x o
  have hmass (a : G) : ∑ y, spinDecay (T.dist a y) ≤ C := by
    refine (Finset.sum_le_sum fun y _ => SpinGrouped.decay_le_weight
      (Tools.dist_nonneg T a y)).trans ?_
    simpa only [tsum_fintype] using (hs T a).2
  have hhalf {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (h : c ≤ 2*a) :
      spinDecay a ≤ 2^10 * spinDecay c := by
    unfold spinDecay
    rw [← div_eq_mul_inv, ← one_div]
    apply (div_le_div_iff₀ (by positivity : 0 < (1+a)^10)
      (by positivity : 0 < (1+c)^10)).mpr
    rw [one_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  calc
    _ ≤ ∑ y, (2^10 * spinDecay (T.dist x o)) *
        (spinDecay (T.dist x y) + spinDecay (T.dist y o)) := by
      apply Finset.sum_le_sum
      intro y _
      have h₁ := Tools.dist_nonneg T x y
      have h₂ := Tools.dist_nonneg T y o
      have h₃ := Tools.dist_nonneg T x o
      have h := Tools.dist_triangle T x y o
      by_cases hy : T.dist x y ≤ T.dist y o
      · have hb := hhalf h₂ h₃ (by linarith)
        calc
          _ ≤ spinDecay (T.dist x y) * (2^10 * spinDecay (T.dist x o)) :=
            mul_le_mul_of_nonneg_left hb (decay_nonneg h₁)
          _ ≤ _ := by
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (decay_nonneg h₂))
              (mul_nonneg (by norm_num) (decay_nonneg h₃))
      · have hb := hhalf h₁ h₃ (by linarith)
        calc
          _ ≤ (2^10 * spinDecay (T.dist x o)) * spinDecay (T.dist y o) :=
            mul_le_mul_of_nonneg_right hb (decay_nonneg h₂)
          _ ≤ _ := by
            exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (decay_nonneg h₁))
              (mul_nonneg (by norm_num) (decay_nonneg h₃))
    _ = (2^10 * spinDecay (T.dist x o)) *
        (∑ y, spinDecay (T.dist x y) + ∑ y, spinDecay (T.dist y o)) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := by
      have hm : ∑ y, spinDecay (T.dist y o) ≤ C := by
        simpa only [Tools.dist_symm T _ o] using hmass o
      calc
        _ ≤ (2^10 * spinDecay (T.dist x o)) * (C+C) :=
          mul_le_mul_of_nonneg_left (add_le_add (hmass x) hm)
            (mul_nonneg (by norm_num) (decay_nonneg (Tools.dist_nonneg T x o)))
        _ = _ := by ring

/-- Any fixed polynomial weight is dominated by a positive exponential weight. -/
theorem polynomial_le_exp (a : ℝ) (ha : 0 < a) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ d ≥ 0, (1+d)^k ≤ C * Real.exp (a*d) := by
  let C := (k.factorial : ℝ) / a^k * Real.exp a
  refine ⟨C, by dsimp [C]; positivity, fun d hd => ?_⟩
  have h := Real.pow_div_factorial_le_exp (a*(1+d)) (by positivity) k
  rw [mul_pow] at h
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have ha' : 0 < a^k := by positivity
  apply (le_of_mul_le_mul_left _ ha')
  calc
    _ = a^k * (1+d)^k := rfl
    _ ≤ (k.factorial : ℝ) * Real.exp (a*(1+d)) := by
      linarith only [(div_le_iff₀ hf).mp h]
    _ = a^k * (C * Real.exp (a*d)) := by
      dsimp [C]
      rw [mul_add, mul_one, Real.exp_add]
      field_simp

theorem sharp_decay {a B : ℝ} (ha : 0 < a) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {S : Finset Lattice} (o : S) (r : ℝ)
      (p : Lattice → ℝ), StarLe a o.1 p B → HasSum p 1 →
      ∀ y : S, |spinSharp o r p y| ≤ C * spinDecay (euclNorm (y.1-o.1)) := by
  obtain ⟨C,hC,hpoly⟩ := polynomial_le_exp a ha 10
  refine ⟨1+2*B+B*C, by positivity, ?_⟩
  intro S o r p hp hm y
  by_cases hy : y = o
  · subst y
    have h := SpinLinearBounds.sharp_abs (r := r) o ha hp hm
    have h' := (Finset.single_le_sum (f := fun y : S => |spinSharp o r p y|)
      (fun y _ => abs_nonneg _) (Finset.mem_univ o)).trans h
    simpa [spinDecay, euclNorm] using h'.trans (by linarith [mul_nonneg hB.le hC.le] :
      1+2*B ≤ 1+2*B+B*C)
  · have h := SpinLinearBounds.sharp_pointwise (r := r) o hp hB y hy
    let d := euclNorm (y.1-o.1)
    have hd : 0 ≤ d := Real.sqrt_nonneg _
    have h' : Real.exp (-a*d) ≤ C * spinDecay d := by
      rw [spinDecay, neg_mul, Real.exp_neg, ← div_eq_mul_inv, ← one_div]
      apply (div_le_div_iff₀ (Real.exp_pos _) (by positivity : 0 < (1+d)^10)).mpr
      simpa only [one_mul] using hpoly d hd
    calc
      _ ≤ B * (C * spinDecay d) := h.trans (mul_le_mul_of_nonneg_left h' hB.le)
      _ ≤ _ := by rw [← mul_assoc]; exact
        mul_le_mul_of_nonneg_right (by linarith) (decay_nonneg hd)

/-- An exponential row budget controls the convolution against a polynomial profile. -/
theorem weighted_row_decay {X : Type} [AddCommGroup X] [Fintype X] {n : ℕ}
    (T : Periods X) (o : X) (P : Matrix (X × Fin n) (X × Fin n) ℝ)
    (a B C : ℝ) (hC : 0 ≤ C)
    (hpoly : ∀ d ≥ 0, (1+d)^10 ≤ C * Real.exp (a*d))
    (hrow : ∀ i, ∑ j, Real.exp (a * T.dist i.1 j.1) * |P i j| ≤ B)
    (i : X × Fin n) :
    ∑ j, |P i j| * spinDecay (T.dist j.1 o) ≤ C*B * spinDecay (T.dist i.1 o) := by
  calc
    _ ≤ ∑ j, (C * (Real.exp (a * T.dist i.1 j.1) * |P i j|)) *
        spinDecay (T.dist i.1 o) := by
      apply Finset.sum_le_sum
      intro j _
      have h := decay_triangle_le (Tools.dist_nonneg T i.1 j.1)
        (Tools.dist_nonneg T j.1 o) (Tools.dist_nonneg T i.1 o)
        (Tools.dist_triangle T i.1 j.1 o)
      calc
        _ ≤ |P i j| * ((1+T.dist i.1 j.1)^10 * spinDecay (T.dist i.1 o)) :=
          mul_le_mul_of_nonneg_left h (abs_nonneg _)
        _ ≤ |P i j| * ((C * Real.exp (a*T.dist i.1 j.1)) * spinDecay (T.dist i.1 o)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (hpoly _ (Tools.dist_nonneg T i.1 j.1))
            (decay_nonneg (Tools.dist_nonneg T i.1 o))) (abs_nonneg _)
        _ = _ := by ring
    _ = (C * ∑ j, Real.exp (a * T.dist i.1 j.1) * |P i j|) *
        spinDecay (T.dist i.1 o) := by rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hrow i) hC)
      (decay_nonneg (Tools.dist_nonneg T i.1 o))

/-- A site injection carries a weighted row to its image with the same pointwise budget. -/
theorem fibre_bound {S X : Type} [Fintype S] [DecidableEq X] (ι : S → X)
    (hinj : Function.Injective ι) (a : S → ℝ) (b : X → ℝ)
    (hb : ∀ x, 0 ≤ b x) (ha : ∀ y, a y ≤ b (ι y)) (x : X) :
    ∑ y ∈ Finset.univ.filter (fun y => ι y = x), a y ≤ b x := by
  classical
  by_cases h : ∃ y, ι y = x
  · obtain ⟨y,hy⟩ := h
    have he : Finset.univ.filter (fun y => ι y = x) = {y} := by
      ext y'
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
      exact ⟨fun h => hinj (h.trans hy.symm), fun h => h ▸ hy⟩
    rw [he, Finset.sum_singleton, ← hy]
    exact ha y
  · have he : Finset.univ.filter (fun y => ι y = x) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun y _ he => h ⟨y,he⟩
    simpa [he] using hb x

/-- The convolution bound restricts to a lifted window whose projection is injective. -/
theorem decay_window_sum {G : Type} [AddCommGroup G] [Fintype G] {C : ℝ} (T : Periods G)
    (hconv : ∀ x o : G, ∑ y, spinDecay (T.dist x y) * spinDecay (T.dist y o) ≤
      C*spinDecay (T.dist x o))
    (S : Finset Lattice) (o : Lattice) (hinj : Set.InjOn T.proj S) (x : G) :
    ∑ y : S, spinDecay (T.dist x (T.proj y.1)) * spinDecay (euclNorm (y.1-o)) ≤
      C*spinDecay (T.dist x (T.proj o)) := by
  classical
  let ι : S → G := fun y => T.proj y.1
  have hi : Function.Injective ι := fun y z h => Subtype.ext (hinj y.2 z.2 h)
  calc
    _ ≤ ∑ y : S, spinDecay (T.dist x (ι y)) * spinDecay (T.dist (ι y) (T.proj o)) := by
      apply Finset.sum_le_sum
      intro y _
      exact mul_le_mul_of_nonneg_left (decay_anti (Tools.dist_nonneg T _ _)
        (ObsTorus.dist_sub_le T y.1 o)) (decay_nonneg (Tools.dist_nonneg T _ _))
    _ ≤ ∑ y : G, spinDecay (T.dist x y) * spinDecay (T.dist y (T.proj o)) := by
      calc
        _ = ∑ y ∈ Finset.univ.image ι, spinDecay (T.dist x y) * spinDecay (T.dist y (T.proj o)) :=
          (Finset.sum_image hi.injOn).symm
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun y _ _ =>
        mul_nonneg (decay_nonneg (Tools.dist_nonneg T _ _)) (decay_nonneg (Tools.dist_nonneg T _ _))
    _ ≤ _ := hconv _ _

/-- The restored row retains a uniform quadratic absolute moment. -/
theorem sharp_quadratic_mass {S : Finset Lattice} (o : S) (r a B : ℝ)
    (ha : 0 ≤ a) (hB : 0 ≤ B) (p : Lattice → ℝ) (hp : StarLe a o.1 p B) (hm : HasSum p 1) :
    ∑ y : S, |spinSharp o r p y| * (1+euclNorm (y.1-o.1))^2 ≤ 1+3*B := by
  classical
  let t := fun y : S => if euclNorm (y.1-o.1) ≤ r/10 then p y.1 else 0
  let w := fun y : S => (1+euclNorm (y.1-o.1))^2
  have ht : ∑ y, |t y| * w y ≤ B := by
    calc
      _ ≤ ∑ y : S, (1+euclNorm (y.1-o.1))^3 *
          Real.exp (a*euclNorm (y.1-o.1)) * |p y.1| := by
        apply Finset.sum_le_sum
        intro y _
        have hd := ObsTorus.euclNorm_nonneg (y.1-o.1)
        have hw : 0 ≤ w y := by dsimp [w]; positivity
        have he := Real.one_le_exp (mul_nonneg ha hd)
        calc
          _ ≤ |p y.1| * w y := mul_le_mul_of_nonneg_right
            (by dsimp [t]; split <;> simp) hw
          _ ≤ _ := by
            rw [mul_comm |p y.1|]
            apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
            exact (pow_le_pow_right₀ (show 1 ≤ 1+euclNorm (y.1-o.1) by linarith) (by decide)).trans
              (le_mul_of_one_le_right (by positivity) he)
      _ ≤ B := by
        let f (y : Lattice) := (1+euclNorm (y-o.1))^3 * Real.exp (a*euclNorm (y-o.1)) * |p y|
        change (∑ y : S, f y.1) ≤ B
        rw [← Finset.sum_subtype S (fun _ => Iff.rfl) f]
        exact hp S
  have habs : |∑ y, t y| ≤ B := (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun y _ => le_mul_of_one_le_right (abs_nonneg _) (by
      dsimp [w]; exact one_le_pow₀ (by linarith [ObsTorus.euclNorm_nonneg (y.1-o.1)]))).trans ht)
  have he (y : S) : spinSharp o r p y = t y + if y=o then 1-∑ x, t x else 0 := by
    simp [spinSharp, t, hm.tsum_eq]
  calc
    _ ≤ ∑ y : S, (|t y| + |if y=o then 1-∑ x, t x else 0|) * w y := by
      apply Finset.sum_le_sum
      intro y _
      rw [he]
      exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity)
    _ = (∑ y, |t y| * w y) + |1-∑ x, t x| := by
      simp only [add_mul,Finset.sum_add_distrib,apply_ite abs,abs_zero,ite_mul,zero_mul]
      rw [Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ o)]
      simp [w,euclNorm]
    _ ≤ _ := by
      have hh := abs_sub_le (1 : ℝ) 0 (∑ y, t y)
      rw [sub_zero, zero_sub, abs_one, abs_neg] at hh
      linarith

end SigmaModel.SpinErrorFieldsBounds

