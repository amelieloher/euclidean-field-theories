module

public import SigmaModel.Proofs.Bg.Lattice.Poisson.Poisson
public import SigmaModel.Proofs.Bg.Lattice.Poisson.LatticeSummability

/-!
# Rectangular aliases of an order-two symbol

The final summation estimate in `PoissonOrderTwo.Stmt` comes from L3136.
-/

public section

namespace SigmaModel.Bg.PoissonBounds

private def periodGrid (t w : ℕ) (z : Lattice) : Lattice :=
  ![(t : ℤ) * z 0, (w : ℤ) * z 1]

private theorem reduce_periodGrid (t w : ℕ) (z : Lattice) :
    reduceSite t w (periodGrid t w z) = 0 := by
  change (((periodGrid t w z 0 : ℤ) : ZMod t),
    ((periodGrid t w z 1 : ℤ) : ZMod w)) = (0, 0)
  simp [periodGrid]

private noncomputable def periodGridEquiv (t w : ℕ) [NeZero t] [NeZero w] :
    Lattice ≃ {z : Lattice // reduceSite t w z = 0} := by
  refine Equiv.ofBijective (fun z => ⟨periodGrid t w z, reduce_periodGrid t w z⟩) ⟨?_, ?_⟩
  · intro z y h
    have he := congrArg Subtype.val h
    have ht : (t : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne t
    have hw : (w : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne w
    have h₀ := mul_left_cancel₀ ht (congrFun he (0 : Fin 2))
    have h₁ := mul_left_cancel₀ hw (congrFun he (1 : Fin 2))
    funext i
    fin_cases i
    · exact h₀
    · exact h₁
  · rintro ⟨z, hz⟩
    have h₀ : (z 0 : ZMod t) = 0 := congrArg Prod.fst hz
    have h₁ : (z 1 : ZMod w) = 0 := congrArg Prod.snd hz
    obtain ⟨u, hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h₀
    obtain ⟨v, hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h₁
    refine ⟨![u, v], Subtype.ext ?_⟩
    funext i
    fin_cases i
    · exact hu.symm
    · exact hv.symm

private theorem periodGrid_radius {r : ℝ} (hr : 0 < r) {t w : ℕ}
    (h : r * (w : ℝ) ≤ t) (z : Lattice) :
    (min r 1 / 2) * (w : ℝ) * ‖z‖ ≤ latticeRadius (periodGrid t w z) := by
  let m := min r 1 * (w : ℝ)
  have hm₀ : 0 ≤ m := by positivity
  have hmt : m ≤ t :=
    (mul_le_mul_of_nonneg_right (min_le_left ..) (Nat.cast_nonneg w)).trans h
  have hmw : m ≤ w := by
    simpa using mul_le_mul_of_nonneg_right (min_le_right r 1) (Nat.cast_nonneg w)
  obtain ⟨i, hi⟩ := exists_large_coordinate z
  have hh : m * |(z i : ℝ)| ≤ latticeRadius (periodGrid t w z) := by
    refine le_trans ?_ (abs_coordinate_le_radius (periodGrid t w z) i)
    fin_cases i
    · change m * |(z 0 : ℝ)| ≤ |(((t : ℤ) * z 0 : ℤ) : ℝ)|
      rw [Int.cast_mul, Int.cast_natCast, abs_mul,
        abs_of_nonneg (show 0 ≤ (t : ℝ) from Nat.cast_nonneg t)]
      exact mul_le_mul_of_nonneg_right hmt (abs_nonneg _)
    · change m * |(z 1 : ℝ)| ≤ |(((w : ℤ) * z 1 : ℤ) : ℝ)|
      rw [Int.cast_mul, Int.cast_natCast, abs_mul,
        abs_of_nonneg (show 0 ≤ (w : ℝ) from Nat.cast_nonneg w)]
      exact mul_le_mul_of_nonneg_right hmw (abs_nonneg _)
  have hle := mul_le_mul_of_nonneg_left ((norm_le_radius z).trans hi) hm₀
  change m * ‖z‖ ≤ m * (2 * |(z i : ℝ)|) at hle
  calc
    _ = (m * ‖z‖) / 2 := by dsimp only [m]; ring
    _ ≤ m * |(z i : ℝ)| := by linarith only [hle]
    _ ≤ _ := hh

theorem alias_error_bound {r : ℝ} (hr : 0 < r) {D : ℝ} (hD : 0 ≤ D)
    {f : (Fin 2 → ℝ) → ℂ} (hf : Continuous f)
    (hp : ∀ i p, f (Function.update p i (p i + 2 * Real.pi)) = f p)
    (hb : ∀ z, ‖planeCoeff f z‖ ≤ D / (1 + latticeRadius z) ^ 4)
    (hs : Summable (fun z => ‖planeCoeff f z‖))
    (t w : ℕ) [NeZero t] [NeZero w] (htw : r * (w : ℝ) ≤ t) :
    ‖((t : ℂ) * (w : ℂ))⁻¹ * (∑ k : Site t w, f (torusMomentum k)) - planeCoeff f 0‖ ≤
      (D * ((min r 1 / 2) ^ 4)⁻¹ * (∑' z : Lattice, (‖z‖ ^ 4)⁻¹)) / (w : ℝ) ^ 4 := by
  classical
  let d : ℝ := min r 1 / 2
  let W : ℝ := w
  let K : ℝ := D * (d ^ 4)⁻¹ / W ^ 4
  have hd : 0 < d := by dsimp only [d]; positivity
  have hW : 0 < W := by dsimp only [W]; exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne w)
  have hK : 0 ≤ K := by positivity
  let A (z : Lattice) := planeCoeff f (periodGrid t w z)
  have hA : Summable (fun z => ‖A z‖) :=
    (periodGridEquiv t w).summable_iff.mpr (hs.subtype _)
  have hg₀ : periodGrid t w 0 = 0 := by
    funext i
    fin_cases i <;> simp [periodGrid]
  have hA₀ : A 0 = planeCoeff f 0 := congrArg (planeCoeff f) hg₀
  have hfold := (Poisson.proof f hf hp hs t w (0 : Site t w)).2
  have he (k : Site t w) : rectWave k 0 = 1 := by simp [rectWave]
  simp only [he, star_one, mul_one] at hfold
  rw [hfold, ← (periodGridEquiv t w).tsum_eq (fun z => planeCoeff f z.1)]
  change ‖(∑' z, A z) - planeCoeff f 0‖ ≤ _
  rw [hA.of_norm.tsum_eq_add_tsum_ite 0, hA₀, add_sub_cancel_left]
  have hcomp (z : Lattice) : ‖if z = 0 then 0 else A z‖ ≤ K * (‖z‖ ^ 4)⁻¹ := by
    by_cases hz : z = 0
    · simp [hz]
    · simp only [ite_eq_right hz]
      have hpos : 0 < (d * W * ‖z‖) ^ 4 := by positivity [norm_pos_iff.mpr hz]
      have hle : (d * W * ‖z‖) ^ 4 ≤ (1 + latticeRadius (periodGrid t w z)) ^ 4 := by
        apply pow_le_pow_left₀ (by positivity)
        have h := periodGrid_radius hr htw z
        change d * W * ‖z‖ ≤ _ at h
        linarith
      calc
        ‖A z‖ ≤ D / (1 + latticeRadius (periodGrid t w z)) ^ 4 := hb _
        _ ≤ D / (d * W * ‖z‖) ^ 4 := div_le_div_of_nonneg_left hD hpos hle
        _ = _ := by simp [K, div_eq_mul_inv, mul_pow, mul_left_comm, mul_assoc, mul_comm]
  have hsum := (summable_inverse_norm_pow 4 (by decide)).mul_left K
  calc
    _ ≤ ∑' z, ‖if z = 0 then 0 else A z‖ := norm_tsum_le_tsum_norm
      (hsum.of_nonneg_of_le (fun _ => norm_nonneg _) hcomp)
    _ ≤ ∑' z : Lattice, K * (‖z‖ ^ 4)⁻¹ :=
      Summable.tsum_le_tsum hcomp (hsum.of_nonneg_of_le (fun _ => norm_nonneg _) hcomp) hsum
    _ = _ := by rw [tsum_mul_left]; dsimp only [K, d, W]; ring

end SigmaModel.Bg.PoissonBounds
