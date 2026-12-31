module

public import SigmaModel.Proofs.Bg.Lattice.GreenBounds.FourierSeries
public import SigmaModel.Proofs.Bg.Lattice.GreenBounds.SampledSeries

/-!
# Green difference bounds

`GreenDifferenceBounds.Stmt` is the plane decay and finite-volume
comparison from L2578–L2584.
-/

public section

open MeasureTheory
open scoped BigOperators

namespace SigmaModel.Bg.GreenBounds

private theorem annular_coefficients (us : List (Fin 2 × Bool)) (N : ℕ) (hN : 4 ≤ N) :
    ∃ B : ℝ, 0 < B ∧ ∀ j : ℕ,
      (∀ z, ‖planeCoeff (greenAnnulus us (greenScale j)) z‖ ≤
        B * greenScale j ^ us.length / (1 + greenScale j * latticeRadius z) ^ N) ∧
      Summable (fun z => ‖planeCoeff (greenAnnulus us (greenScale j)) z‖) := by
  obtain ⟨B, hB, hb⟩ := greenAnnulus_derivative_bounds us N
  refine ⟨4 ^ N * B, by positivity, fun j => ?_⟩
  let a := greenScale j
  have ha : 0 < a := greenScale_pos j
  have ha₁ : a ≤ 1 := greenScale_le_one j
  have hc := contDiff_greenAnnulus N us ha
  have hsupp := greenAnnulus_support us ha
  have hp := greenAnnulus_periodic us a
  exact ⟨annulus_coeff_bound N us.length a B ha ha₁ hB.le _ hc hp hsupp (hb a ha ha₁),
    annulus_coeff_summable N us.length hN a B ha ha₁ hB.le _ hc hp hsupp (hb a ha ha₁)⟩

private theorem norm_annular_tsum_le (us : List (Fin 2 × Bool)) (hk : 1 ≤ us.length)
    (N : ℕ) (hkN : us.length < N) (B : ℝ) (hB : 0 < B)
    (hb : ∀ j z, ‖planeCoeff (greenAnnulus us (greenScale j)) z‖ ≤
        B * greenScale j ^ us.length / (1 + greenScale j * latticeRadius z) ^ N)
    (z : Lattice) :
    ‖∑' j, planeCoeff (greenAnnulus us (greenScale j)) z‖ ≤
      B * ((2 : ℝ) ^ (N - us.length) + 2) / (1 + latticeRadius z) ^ us.length := by
  let R := latticeRadius z
  let g (j : ℕ) := greenScale j ^ us.length / (1 + greenScale j * R) ^ N
  have hR : 0 ≤ R := latticeRadius_nonneg z
  have hle (j : ℕ) : g j ≤ greenScale j ^ us.length :=
    have hp := greenScale_pos j
    have ht := mul_nonneg hp.le hR
    div_le_self (pow_nonneg hp.le _) (one_le_pow₀ (by linarith only [ht]))
  have hg : Summable g := (summable_dyadic_pow _ hk).of_nonneg_of_le
    (fun j => by
      have hp := greenScale_pos j
      dsimp [g]
      positivity) hle
  have h (j : ℕ) : ‖planeCoeff (greenAnnulus us (greenScale j)) z‖ ≤ B * g j := by
    change _ ≤ B * (greenScale j ^ us.length / (1 + greenScale j * R) ^ N)
    rw [← mul_div_assoc]
    exact hb j z
  have hs : Summable (fun j => ‖planeCoeff (greenAnnulus us (greenScale j)) z‖) :=
    (hg.mul_left B).of_nonneg_of_le (fun _ => norm_nonneg _) h
  refine (norm_tsum_le_tsum_norm hs).trans
    ((Summable.tsum_le_tsum h hs (hg.mul_left B)).trans ?_)
  rw [tsum_mul_left, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (dyadic_decay_sum _ N hk hkN R hR) hB.le

private theorem planeCoeff_difference_bound (us : List (Fin 2 × Bool)) (hk : 1 ≤ us.length)
    (N : ℕ) (hkN : us.length < N) (B C : ℝ) (hB : 0 < B) (hC : 0 < C)
    (hb : ∀ j z, ‖planeCoeff (greenAnnulus us (greenScale j)) z‖ ≤
        B * greenScale j ^ us.length / (1 + greenScale j * latticeRadius z) ^ N)
    (hc : ∀ z, ‖planeCoeff (greenExterior us) z‖ ≤ C / (1 + latticeRadius z) ^ N)
    (z : Lattice) :
    ‖planeCoeff (differenceMultiplier us) z‖ ≤
      (C + B * ((2 : ℝ) ^ (N - us.length) + 2)) / (1 + latticeRadius z) ^ us.length := by
  have hR := latticeRadius_nonneg z
  have h := (planeCoeff_green_decomposition us hk z).2.tsum_eq
  have he : planeCoeff (differenceMultiplier us) z =
      planeCoeff (greenExterior us) z + ∑' j, planeCoeff (greenAnnulus us (greenScale j)) z := by
    rw [h]
    ring
  rw [he, add_div]
  apply (norm_add_le _ _).trans
  exact add_le_add ((hc z).trans (div_le_div_of_nonneg_left hC.le (by positivity)
    (pow_le_pow_right₀ (by linarith) hkN.le)))
    (norm_annular_tsum_le us hk N hkN B hB hb z)

private theorem norm_annular_error_le (k N : ℕ) (hk : 1 ≤ k) (hkN : k < N)
    (s A B : ℝ) (hs : 1 ≤ s) (hA : 0 ≤ A) (hB : 0 ≤ B) (e : ℕ → ℂ)
    (hlarge : ∀ j, ‖e j‖ ≤ A * greenScale j ^ k / (greenScale j * s) ^ N)
    (hsmall : ∀ j, greenScale j ≤ 1 / s → ‖e j‖ ≤ B * greenScale j ^ k) :
    ‖∑' j, e j‖ ≤ (A * (2 : ℝ) ^ (N - k) + 2 * B) / s ^ k := by
  obtain ⟨n, hn, hn₂, _⟩ := exists_dyadic_upper s hs
  have hs₀ : 0 < s := by linarith
  have ha (j : ℕ) : greenScale (j + n) ≤ 1 / s := by
    rw [greenScale, one_div, inv_pow, ← one_div]
    apply one_div_le_one_div_of_le hs₀
    exact hn.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have htail (j : ℕ) : ‖e (j + n)‖ ≤ B * greenScale (j + n) ^ k := hsmall _ (ha j)
  have hBt : Summable (fun j => B * greenScale (j + n) ^ k) :=
    ((summable_nat_add_iff n).mpr (summable_dyadic_pow k hk)).mul_left B
  have hEt : Summable (fun j => ‖e (j + n)‖) :=
    hBt.of_nonneg_of_le (fun _ => norm_nonneg _) htail
  have hE : Summable (fun j => ‖e j‖) := (summable_nat_add_iff n).mp hEt
  apply (norm_tsum_le_tsum_norm hE).trans
  rw [← hE.sum_add_tsum_nat_add n, add_div]
  apply add_le_add
  · calc
      _ ≤ ∑ j ∈ Finset.range n, A * (greenScale j ^ k / (greenScale j * s) ^ N) :=
        Finset.sum_le_sum (fun j _ => by rw [← mul_div_assoc]; exact hlarge j)
      _ = _ := rfl
      _ ≤ _ := by
        rw [← Finset.mul_sum, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (dyadic_scaled_head k N hkN s hs₀ n hn₂) hA
  · refine (Summable.tsum_le_tsum htail hEt hBt).trans ?_
    rw [tsum_mul_left, mul_comm 2 B, mul_div_assoc]
    simp_rw [Nat.add_comm _ n, greenScale]
    exact mul_le_mul_of_nonneg_left (dyadic_scaled_tail k hk s hs₀ n hn) hB

private theorem coefficient_comparison (us : List (Fin 2 × Bool)) (hk : 1 ≤ us.length)
    (N : ℕ) (hN : 4 ≤ N) (hkN : us.length < N) (B C : ℝ) (hB : 0 < B) (hC : 0 < C)
    (hb : ∀ j,
      (∀ z, ‖planeCoeff (greenAnnulus us (greenScale j)) z‖ ≤
        B * greenScale j ^ us.length / (1 + greenScale j * latticeRadius z) ^ N) ∧
      Summable (fun z => ‖planeCoeff (greenAnnulus us (greenScale j)) z‖))
    (hc : (∀ z, ‖planeCoeff (greenExterior us) z‖ ≤ C / (1 + latticeRadius z) ^ N) ∧
      Summable (fun z => ‖planeCoeff (greenExterior us) z‖)) :
    ∃ D : ℝ, 0 < D ∧ ∀ (s : ℕ) [NeZero s], ∀ x : Site s s,
      ‖sampleGreen s (differenceMultiplier us) (centeredSite x) -
        planeCoeff (differenceMultiplier us) (-centeredSite x)‖ ≤ D / (s : ℝ) ^ us.length := by
  obtain ⟨K, hK, hAlias⟩ := sample_alias_bound N hN
  let D := K * C + (K * B) * (2 : ℝ) ^ (N - us.length) + 2 * B
  refine ⟨D, by dsimp [D]; positivity, ?_⟩
  intro s _ x
  have hs : 1 ≤ (s : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne s)
  let z := centeredSite x
  let e (j : ℕ) := sampleGreen s (greenAnnulus us (greenScale j)) z -
    planeCoeff (greenAnnulus us (greenScale j)) (-z)
  have hE := (sampleGreen_decomposition us s z).sub (planeCoeff_green_decomposition us hk (-z)).2
  have he : sampleGreen s (differenceMultiplier us) z - planeCoeff (differenceMultiplier us) (-z) =
      (sampleGreen s (greenExterior us) z - planeCoeff (greenExterior us) (-z)) + (∑' j, e j) := by
    rw [hE.tsum_eq]
    ring
  change ‖sampleGreen s (differenceMultiplier us) z - planeCoeff (differenceMultiplier us) (-z)‖ ≤ _
  rw [he]
  have hAnn : ‖∑' j, e j‖ ≤ (K * B * (2 : ℝ) ^ (N - us.length) + 2 * B) / (s : ℝ) ^ us.length := by
    apply norm_annular_error_le _ N hk hkN _ _ _ hs (by positivity) hB.le
    · intro j
      have h := hAlias s x (greenScale j) (B * greenScale j ^ us.length)
        (greenScale_pos j) (mul_nonneg hB.le (pow_nonneg (greenScale_pos j).le _))
        (greenAnnulus us (greenScale j))
        (contDiff_greenAnnulus N us (greenScale_pos j)).continuous
        (greenAnnulus_periodic us (greenScale j)) (hb j).2 (hb j).1
      simpa only [e, z, mul_assoc] using h
    · intro j hj
      dsimp only [e]
      rw [sampleGreen_annulus_zero us s (greenScale_pos j) hj, zero_sub, norm_neg]
      refine ((hb j).1 (-z)).trans (div_le_self (by
        exact mul_nonneg hB.le (pow_nonneg (greenScale_pos j).le _)) ?_)
      have ht := mul_nonneg (greenScale_pos j).le (latticeRadius_nonneg (-z))
      exact one_le_pow₀ (by linarith only [ht])
  have hExt := hAlias s x 1 C zero_lt_one hC.le (greenExterior us)
    (contDiff_greenExterior N us).continuous (greenExterior_periodic us) hc.2
    (fun w => by simpa only [one_mul] using hc.1 w)
  have hExt' : ‖sampleGreen s (greenExterior us) z - planeCoeff (greenExterior us) (-z)‖ ≤
      K * C / (s : ℝ) ^ us.length := by
    simp only [one_mul] at hExt
    exact hExt.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ hs hkN.le))
  refine (norm_add_le _ _).trans ((add_le_add hExt' hAnn).trans_eq ?_)
  unfold D
  ring

private theorem radius_neg (z : Lattice) : latticeRadius (-z) = latticeRadius z := by
  have h : latticeRadius (-z) ^ 2 = latticeRadius z ^ 2 := by
    simp only [latticeRadius_sq, Pi.neg_apply, Int.cast_neg, neg_sq]
  nlinarith only [h, latticeRadius_nonneg (-z), latticeRadius_nonneg z]

private theorem green_difference_for_list (us : List (Fin 2 × Bool)) (hk : 1 ≤ us.length) :
    ∃ C : ℝ, 0 < C ∧
      (∀ x, |greenDiff us planeGreen x| ≤ C / (1 + latticeRadius x) ^ us.length) ∧
      ∀ (s : ℕ) [NeZero s], 3 ≤ s → ∀ x : Site s s,
        let z := centeredSite x
        let gs := fun y => torusGreen (reduceSite s s y)
        |greenDiff us gs z| ≤ C / (1 + latticeRadius z) ^ us.length ∧
        |greenDiff us (fun y => gs y - planeGreen y) z| ≤ C / (s : ℝ) ^ us.length := by
  let N := us.length + 4
  have hN : 4 ≤ N := by dsimp [N]; omega
  have hkN : us.length < N := by dsimp [N]; omega
  obtain ⟨B, hB, hb⟩ := annular_coefficients us N hN
  obtain ⟨C, hC, hc⟩ := smooth_periodic_coeff_bound N hN (greenExterior us)
    (contDiff_greenExterior N us) (greenExterior_periodic us)
  obtain ⟨D, hD, hd⟩ := coefficient_comparison us hk N hN hkN B C hB hC hb hc
  let A := C + B * ((2 : ℝ) ^ (N - us.length) + 2)
  have hA : 0 < A := by dsimp [A]; positivity
  let K := A + (2 : ℝ) ^ us.length * D
  have hK : 0 < K := by dsimp [K]; positivity
  have hAK : A ≤ K := le_add_of_nonneg_right (by positivity)
  have hDK : D ≤ K := by
    have hpow : (1 : ℝ) ≤ 2 ^ us.length := one_le_pow₀ (by norm_num)
    have h := mul_le_mul_of_nonneg_right hpow hD.le
    dsimp [K]
    linarith only [hA, h]
  have he (x : Lattice) :
      greenDiff us planeGreen x = (planeCoeff (differenceMultiplier us) (-x)).re := by
    cases us with
    | nil => simp at hk
    | cons u us =>
      have hi := (planeCoeff_green_decomposition (u :: us) hk (-x)).1
      refine planeGreen_diff_fourier u us x ?_
      simpa only [latticeWave, Pi.neg_apply, Int.cast_neg, neg_mul_neg] using hi
  have hPlane (x : Lattice) :
      |greenDiff us planeGreen x| ≤ A / (1 + latticeRadius x) ^ us.length := by
    rw [he]
    refine (Complex.abs_re_le_norm _).trans ?_
    have hh := planeCoeff_difference_bound us hk N hkN B C hB hC (fun j => (hb j).1) hc.1 (-x)
    rwa [radius_neg] at hh
  refine ⟨K, hK, fun x => (hPlane x).trans
    (div_le_div_of_nonneg_right hAK (by positivity [latticeRadius_nonneg x])), ?_⟩
  intro s _ hs x z gs
  have hR := latticeRadius_nonneg z
  have hs₀ : 0 < (s : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne s))
  have hs₁ : 1 ≤ (s : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne s)
  have hDiff : |greenDiff us (fun y => gs y - planeGreen y) z| ≤ D / (s : ℝ) ^ us.length := by
    rw [greenDiff_sub, he]
    change |greenDiff us (fun y => torusGreen (reduceSite s s y)) z -
      (planeCoeff (differenceMultiplier us) (-z)).re| ≤ _
    rw [torusGreen_diff_fourier, ← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (hd s x)
  refine ⟨?_, hDiff.trans (div_le_div_of_nonneg_right hDK (by positivity))⟩
  have hcomp : (1 + latticeRadius z) ≤ 2 * (s : ℝ) := by
    linarith only [hs₁, latticeRadius_centeredSite_le s x]
  calc
    _ ≤ |greenDiff us planeGreen z| + |greenDiff us (fun y => gs y - planeGreen y) z| := by
      rw [greenDiff_sub]
      simpa only [add_sub_cancel] using
        abs_add_le (greenDiff us planeGreen z) (greenDiff us gs z - greenDiff us planeGreen z)
    _ ≤ A / (1 + latticeRadius z) ^ us.length + D / (s : ℝ) ^ us.length :=
      add_le_add (hPlane z) hDiff
    _ ≤ K / (1 + latticeRadius z) ^ us.length := by
      change _ ≤ (A + 2 ^ us.length * D) / (1 + latticeRadius z) ^ us.length
      rw [add_div A]
      apply add_le_add (le_refl _)
      rw [mul_comm (2 ^ us.length) D, ← div_div_eq_mul_div, ← div_pow]
      exact div_le_div_of_nonneg_left hD.le (by positivity)
        (pow_le_pow_left₀ (by positivity) (by linarith only [hcomp]) _)

end SigmaModel.Bg.GreenBounds

namespace SigmaModel.Bg

theorem GreenDifferenceBounds.proof : GreenDifferenceBounds.Stmt := by
  classical
  refine ⟨GreenBounds.planeGreenIntegrand_integrable, ?_⟩
  intro k hk
  let T := Fin k → (Fin 2 × Bool)
  have hall (v : T) := GreenBounds.green_difference_for_list (List.ofFn v)
    (by simpa only [List.length_ofFn] using hk)
  choose C hC using hall
  let K := 1 + ∑ v : T, C v
  have hCp (v : T) : 0 < C v := (hC v).1
  have hK : 0 < K := by
    dsimp [K]
    exact add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun v _ => (hCp v).le)
  refine ⟨K, hK, fun us hu => ?_⟩
  let v : T := fun i => us.get (Fin.cast hu.symm i)
  have huv : List.ofFn v = us := by
    subst k
    exact List.ofFn_get us
  have hh : C v ≤ K :=
    (Finset.single_le_sum (fun w _ => (hCp w).le) (Finset.mem_univ v)).trans
      (by dsimp [K]; linarith)
  have h := (hC v).2
  rw [huv, hu] at h
  refine ⟨fun x => (h.1 x).trans ?_, fun s _ hs x => ?_⟩
  · have hx := GreenBounds.latticeRadius_nonneg x
    exact div_le_div_of_nonneg_right hh (by positivity)
  · have q := h.2 s hs x
    have hz := GreenBounds.latticeRadius_nonneg (centeredSite x)
    have hs' : 0 < (s : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne s))
    exact ⟨q.1.trans (div_le_div_of_nonneg_right hh (by positivity)),
      q.2.trans (div_le_div_of_nonneg_right hh (by positivity))⟩

end SigmaModel.Bg
