module

public import SigmaModel.Proofs.Obs.FreeStep.Taylor
public import SigmaModel.Proofs.Bg.Lattice.Green.Diagonal
import SigmaModel.Proofs.Lift.Chart.Fourier

/-! The centred Green matrix of an arbitrary form on a square torus (L919-L924).
The eigenvector argument uses the sigma-model proof in
`SigmaModel/Proofs/Drift/TorusIntegrals/Kinetic.lean`. -/

public section

open scoped Matrix
open Finset

namespace SigmaModel.ObsTrace
open Bg Bg.TorusGreenLemmas FreeStep

noncomputable section

/-- Projection onto constant vectors. -/
@[expose] def meanMatrix (X : Type) [Fintype X] : Matrix X X ℝ :=
  Matrix.of fun _ _ => (Fintype.card X : ℝ)⁻¹

@[expose] def greenMatrix (s : ℕ) [NeZero s] (κ : Lattice → ℝ) : Matrix (Site s s) (Site s s) ℝ :=
  fun x y => ((s : ℝ) * s)⁻¹ *
    ∑ k ∈ univ.erase (0 : Site s s),
      (formSymbol κ (torusMomentum k))⁻¹ * (rectWave k (x - y)).re

@[expose] def kineticMatrix (s : ℕ) (κ : Lattice → ℝ) : Matrix (Site s s) (Site s s) ℝ :=
  foldKernel (Periods.square s s).lift (Periods.square s s).proj (convKer κ)

private theorem symbol_eq_omega (p : Fin 2 → ℝ) : latticeSymbol p = latticeOmega p := by
  unfold latticeSymbol latticeOmega
  apply sum_congr rfl
  intro i _
  rw [show p i = 2 * (p i / 2) by ring, Real.cos_two_mul_eq_one_sub]
  ring_nf

private theorem symbol_pos {s : ℕ} [NeZero s] {F : FormClass} {κ : Lattice → ℝ}
    (hκ : IsForm F κ) (k : Site s s) (hk : k ≠ 0) : 0 < formSymbol κ (torusMomentum k) := by
  exact (mul_pos F.lower_pos (by rw [symbol_eq_omega]; exact omega_pos k hk)).trans_le
    (hκ.elliptic _ (momentum_bound k)).1

private theorem kinetic_eigen {s : ℕ} [NeZero s] {F : FormClass} {κ : Lattice → ℝ}
    (hκ : IsForm F κ) (k x : Site s s) :
    ∑ y, (kineticMatrix s κ x y : ℂ) * rectWave k y =
      (formSymbol κ (torusMomentum k) : ℂ) * rectWave k x := by
  let T := Periods.square s s
  let χ : AddChar (Site s s) ℂ :=
    { toFun := rectWave k, map_zero_eq_one' := wave_zero k, map_add_eq_mul' := wave_add k }
  have ha := summable_abs_of_decay F.rate_pos.le hκ.decay
  have hc : Summable (fun z => ‖(κ z : ℂ)‖) := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using ha
  have hm := (QuotientFourierMultiplier.proof Lattice (Site s s) T.proj
    (fun z => (κ z : ℂ)) χ hc).2.2 x
  have hz (z : Lattice) : χ (T.proj z) =
      latticeWave (FreeStep.realMomentum (torusMomentum k)) z :=
    (TorusFourier.proof s s).1 k z
  have hcast (y : Site s s) : (kineticMatrix s κ x y : ℂ) =
      ∑' z : {z // T.proj z = y - x}, (κ z : ℂ) := by
    have hsum := (ha.of_abs).subtype (fun z => T.proj z = y - x)
    rw [kineticMatrix, LiftChartBounds.fold_conv_displacement]
    exact Complex.ofRealCLM.map_tsum hsum
  simp only [hz] at hm
  change (∑ y, (∑' z : {z // T.proj z = y - x}, (κ z : ℂ)) * rectWave k y) =
    FreeStep.waveSymbol κ (FreeStep.realMomentum (torusMomentum k)) * rectWave k x at hm
  rw [FreeStep.waveSymbol_real (FreeStep.even_of_turn hκ.turn) ha] at hm
  simpa only [hcast] using hm

private theorem kinetic_eigen_re {s : ℕ} [NeZero s] {F : FormClass} {κ : Lattice → ℝ}
    (hκ : IsForm F κ) (k x y : Site s s) :
    ∑ z, kineticMatrix s κ x z * (rectWave k (z - y)).re =
      formSymbol κ (torusMomentum k) * (rectWave k (x - y)).re := by
  have h := congrArg (fun v : ℂ => (v * star (rectWave k y)).re) (kinetic_eigen hκ k x)
  simp only [wave_sub, Finset.sum_mul, mul_assoc, Complex.re_sum, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h ⊢
  exact h

private theorem wave_sum_erase {s : ℕ} [NeZero s] (x y : Site s s) :
    ∑ k ∈ univ.erase (0 : Site s s), (rectWave k (x - y)).re =
      (if x = y then (s : ℝ) * s else 0) - 1 := by
  classical
  have h := congrArg Complex.re (wave_sum (x - y))
  simp_rw [wave_symm (x - y)] at h
  rw [Complex.re_sum, ← Finset.sum_erase_add _ _ (mem_univ (0 : Site s s)), zero_wave,
    Complex.one_re] at h
  simp only [sub_eq_zero] at h
  by_cases he : x = y <;> simp [he] at h ⊢ <;> linarith

theorem green_left {s : ℕ} [NeZero s] {F : FormClass} {κ : Lattice → ℝ}
    (hκ : IsForm F κ) :
    kineticMatrix s κ * greenMatrix s κ = 1 - meanMatrix (Site s s) := by
  classical
  ext x y
  let N : ℝ := (s : ℝ) * s
  have hs : (0 : ℝ) < s := by exact_mod_cast NeZero.pos s
  have hN : N ≠ 0 := (mul_pos hs hs).ne'
  change (∑ z, kineticMatrix s κ x z * (N⁻¹ *
      ∑ k ∈ univ.erase (0 : Site s s),
        (formSymbol κ (torusMomentum k))⁻¹ * (rectWave k (z - y)).re)) =
      (1 : Matrix (Site s s) (Site s s) ℝ) x y - (Fintype.card (Site s s) : ℝ)⁻¹
  have hc : (Fintype.card (Site s s) : ℝ) = N := site_card
  rw [hc, Matrix.one_apply]
  calc
    _ = N⁻¹ * ∑ k ∈ univ.erase (0 : Site s s), (formSymbol κ (torusMomentum k))⁻¹ *
        ∑ z, kineticMatrix s κ x z * (rectWave k (z - y)).re := by
      calc
        _ = ∑ z, ∑ k ∈ univ.erase (0 : Site s s), N⁻¹ *
            ((formSymbol κ (torusMomentum k))⁻¹ *
              (kineticMatrix s κ x z * (rectWave k (z - y)).re)) := by
          apply Finset.sum_congr rfl
          intro z _
          rw [Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          ring
        _ = ∑ k ∈ univ.erase (0 : Site s s), ∑ z, N⁻¹ *
            ((formSymbol κ (torusMomentum k))⁻¹ *
              (kineticMatrix s κ x z * (rectWave k (z - y)).re)) := Finset.sum_comm
        _ = _ := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          rw [Finset.mul_sum, Finset.mul_sum]
    _ = N⁻¹ * ∑ k ∈ univ.erase (0 : Site s s), (rectWave k (x - y)).re := by
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      rw [kinetic_eigen_re hκ, ← mul_assoc,
        inv_mul_cancel₀ (symbol_pos hκ k (Finset.mem_erase.mp hk).1).ne', one_mul]
    _ = _ := by
      rw [wave_sum_erase]
      by_cases he : x = y
      · rw [ite_eq_left he, ite_eq_left he]
        change N⁻¹ * (N - 1) = 1 - N⁻¹
        rw [mul_sub, inv_mul_cancel₀ hN, mul_one]
      · simp [he]

theorem green_symmetric {s : ℕ} [NeZero s] (κ : Lattice → ℝ) :
    (greenMatrix s κ)ᵀ = greenMatrix s κ := by
  ext x y
  simp only [Matrix.transpose_apply, greenMatrix]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [← neg_sub, wave_neg]
  rfl

theorem green_right {s : ℕ} [NeZero s] {F : FormClass} {κ : Lattice → ℝ}
    (hκ : IsForm F κ) :
    greenMatrix s κ * kineticMatrix s κ = 1 - meanMatrix (Site s s) := by
  have h := congrArg Matrix.transpose (green_left (s := s) hκ)
  have hK : (kineticMatrix s κ)ᵀ = kineticMatrix s κ := by
    ext x y
    exact LiftChartBounds.fold_conv_symmetric (Periods.square s s) (even_of_turn hκ.turn) y x
  simpa only [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one,
    green_symmetric, hK, show (meanMatrix (Site s s))ᵀ = meanMatrix (Site s s) from rfl] using h

theorem green_row_zero {s : ℕ} [NeZero s] (κ : Lattice → ℝ) (x : Site s s) :
    ∑ y, greenMatrix s κ x y = 0 := by
  classical
  let N : ℝ := (s : ℝ) * s
  have hz (k : Site s s) (hk : k ≠ 0) : ∑ y : Site s s, (rectWave k (x - y)).re = 0 := by
    let e := (Equiv.neg (Site s s)).trans (Equiv.addLeft x)
    have he (y : Site s s) : e y = x - y := by simp [e, sub_eq_add_neg]
    have h := congrArg Complex.re (wave_sum k)
    simp only [hk, ite_false, Complex.zero_re, Complex.re_sum] at h
    simpa only [he] using (e.sum_comp (fun y => (rectWave k y).re)).trans h
  change ∑ y, N⁻¹ * (∑ k ∈ univ.erase (0 : Site s s),
    (formSymbol κ (torusMomentum k))⁻¹ * (rectWave k (x - y)).re) = 0
  rw [← Finset.mul_sum, Finset.sum_comm]
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro k hk
  rw [← Finset.mul_sum, hz k (Finset.mem_erase.mp hk).1, mul_zero]

theorem green_project {s : ℕ} [NeZero s] (κ : Lattice → ℝ) :
    greenMatrix s κ * (1 - meanMatrix (Site s s)) = greenMatrix s κ := by
  have hz : greenMatrix s κ * meanMatrix (Site s s) = 0 := by
    ext x y
    simp only [Matrix.mul_apply, meanMatrix, Matrix.of_apply, Matrix.zero_apply,
      ← Finset.sum_mul, green_row_zero κ x, zero_mul]
  rw [Matrix.mul_sub, Matrix.mul_one, hz, sub_zero]

theorem green_side_one (κ : Lattice → ℝ) : greenMatrix 1 κ = 0 := by
  classical
  ext x y
  have h : (univ.erase (0 : Site 1 1)) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro k hk
    exact (Finset.mem_erase.mp hk).1 (Subsingleton.elim _ _)
  simp only [greenMatrix, h, Finset.sum_empty, mul_zero, Matrix.zero_apply]

private theorem inverse_error {s : ℕ} [NeZero s] {F : FormClass} {κ : Lattice → ℝ}
    (hκ : IsForm F κ) (k : Site s s) (hk : k ≠ 0) :
    |(formSymbol κ (torusMomentum k))⁻¹ - (latticeOmega (torusMomentum k))⁻¹| ≤
      max F.upper 0 / (F.lower * (4 / Real.pi ^ 2) ^ 2) := by
  let p := torusMomentum k
  let r := ∑ i, p i ^ 2
  let d := 4 / Real.pi ^ 2
  let a := formSymbol κ p
  let b := latticeOmega p
  obtain ⟨i, hi⟩ := momentum_ne_zero k hk
  have hr : 0 < r := sum_pos' (fun _ _ => sq_nonneg _) ⟨i, mem_univ _, sq_pos_of_ne_zero hi⟩
  have hd : 0 < d := by dsimp [d]; positivity
  have ha : 0 < a := symbol_pos hκ k hk
  have hb : 0 < b := omega_pos k hk
  have hdb : d * r ≤ b := omega_lower k
  have hF := F.lower_pos
  have hba : F.lower * b ≤ a := by
    change F.lower * latticeOmega p ≤ a
    rw [← symbol_eq_omega]
    exact (hκ.elliptic _ (momentum_bound k)).1
  have he : |b - a| ≤ max F.upper 0 * r ^ 2 := by
    change |latticeOmega p - a| ≤ _
    rw [abs_sub_comm, ← symbol_eq_omega]
    exact (hκ.expand _ (momentum_bound k)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  have hmul : F.lower * d ^ 2 * r ^ 2 ≤ a * b := by
    calc
      _ = (F.lower * (d * r)) * (d * r) := by ring
      _ ≤ (F.lower * b) * b := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right hba hb.le
  change |a⁻¹ - b⁻¹| ≤ max F.upper 0 / (F.lower * d ^ 2)
  rw [show a⁻¹ - b⁻¹ = (b - a) / (a * b) by field_simp, abs_div,
    abs_of_pos (mul_pos ha hb)]
  calc
    _ ≤ max F.upper 0 * r ^ 2 / (F.lower * d ^ 2 * r ^ 2) :=
      div_le_div₀ (le_trans (abs_nonneg _) he) he (by positivity) hmul
    _ = _ := by field_simp

theorem green_diagonal_bound (F : FormClass) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (s : ℕ) [NeZero s], 3 ≤ s →
      ∀ κ : Lattice → ℝ, IsForm F κ → ∀ x : Site s s,
        |greenMatrix s κ x x - Real.log s / (2 * Real.pi)| ≤ B := by
  obtain ⟨B,hB,hdiag,_⟩ := TorusGreenDiagonal.proof
  let D := max F.upper 0 / (F.lower * (4 / Real.pi ^ 2) ^ 2)
  have hF := F.lower_pos
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨D + B, by positivity, ?_⟩
  intro s inst hs κ hκ x
  let N : ℝ := (s : ℝ) * s
  have hN : 0 < N := by
    have hs' : (0 : ℝ) < s := by exact_mod_cast NeZero.pos s
    exact mul_pos hs' hs'
  have hdiff : |greenMatrix s κ x x - torusGreen (0 : Site s s)| ≤ D := by
    simp only [greenMatrix, sub_self, wave_zero, Complex.one_re, mul_one, torusGreen,
      one_div, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul]
    change |N⁻¹| * |(∑ k ∈ univ.erase (0 : Site s s),
      ((formSymbol κ (torusMomentum k))⁻¹ - (latticeOmega (torusMomentum k))⁻¹))| ≤ D
    rw [abs_of_pos (inv_pos.mpr hN)]
    calc
      _ ≤ N⁻¹ * ∑ k ∈ univ.erase (0 : Site s s), D := by
        gcongr
        exact (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun k hk => inverse_error hκ k (Finset.mem_erase.mp hk).1)
      _ ≤ N⁻¹ * (Fintype.card (Site s s) : ℝ) * D := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
        gcongr
        exact_mod_cast Finset.card_le_univ _
      _ = _ := by rw [site_card]; change N⁻¹ * N * D = D; rw [inv_mul_cancel₀ hN.ne', one_mul]
  calc
    _ ≤ |greenMatrix s κ x x - torusGreen (0 : Site s s)| +
        |torusGreen (0 : Site s s) - Real.log s / (2 * Real.pi)| := abs_sub_le _ _ _
    _ ≤ _ := add_le_add hdiff (hdiag s hs).1

end

end SigmaModel.ObsTrace
