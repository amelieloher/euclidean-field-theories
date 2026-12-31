module

public import SigmaModel.Proofs.Mass.TestScore.Geometry
public import SigmaModel.Proofs.Mass.TestScore.Ball

/-! Summation of the logarithmic ramp against label energies, L6313–L6317. -/

public section

open MeasureTheory
namespace SigmaModel.MassTestScore

open ScreenPairScore

/-- The logarithm of the ratio of scales controls k, including its first legal value. -/
theorem log_scale_lower {L k ell : ℕ} (hL : 2 ≤ L) (he : 1 ≤ ell)
    (hk : 64 ≤ L^k) :
    (k : ℝ) * Real.log L / 2 ≤ Real.log ((L^k*ell : ℕ) / (8*(ell : ℝ))) := by
  have hL' : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  have he' : (0 : ℝ) < ell := by exact_mod_cast he
  have hlog := Real.log_le_log (by norm_num : 0 < (64 : ℝ))
    (show (64 : ℝ) ≤ (L : ℝ)^k by exact_mod_cast hk)
  rw [show (64 : ℝ) = 8^2 by norm_num, Real.log_pow, Real.log_pow] at hlog
  rw [show ((L^k*ell : ℕ) : ℝ) / (8*(ell : ℝ)) = (L : ℝ)^k/8 by
    push_cast; field_simp]
  rw [Real.log_div (by positivity) (by norm_num), Real.log_pow]
  norm_num at hlog
  linarith

private theorem shell_exists {L k ell d : ℕ} (hL : 2 ≤ L) (he : 1 ≤ ell)
    (hd : ell ≤ d) (hM : d ≤ L^k*ell) :
    ∃ i ≤ k, L^i*ell ≤ d ∧ d < L^(i+1)*ell := by
  let i := Nat.log L (d/ell)
  have hq := Nat.div_pos hd he
  have hle : d/ell ≤ L^k := by
    have h := Nat.div_le_div_right (c := ell) hM
    simpa [Nat.mul_div_cancel _ he] using h
  have hi : i ≤ k := (Nat.log_mono_right hle).trans_eq (Nat.log_pow (by omega) k)
  exact ⟨i, hi, (Nat.le_div_iff_mul_le he).mp (Nat.pow_log_le_self L hq.ne'),
    (Nat.div_lt_iff_lt_mul he).mp (Nat.lt_pow_succ_log_self (by omega) _)⟩

/-- Annuli with integer scale ratio L. The bound uses clipped balls, so no
divisibility of the torus period by the scale is needed. -/
theorem profile_energy_sum {R L k ell : ℕ} [NeZero R] (hL : 2 ≤ L)
    (he : 1 ≤ ell) (hk : 64 ≤ L^k) (hR : 4*(L^k*ell+2) ≤ R)
    (o : Site R R) (e : massRotationBox o ell (L^k*ell) → ℝ) (he₀ : ∀ x, 0 ≤ e x) :
    let M := L^k*ell
    let X := massRotationBox o ell M
    let f := massRotationProfile o ell M
    let D := Real.log ((M : ℝ)/(8*ell))
    ∑ x : X, e x * dirichletSite X f x ≤
      ∑ i ∈ Finset.range (k+1), (4 * (4 / ((L^i*ell : ℕ)*D))^2) *
        ∑ x : X, if x.val ∈ screenBall X o (L^(i+1)*ell : ℕ) then e x else 0 := by
  classical
  intro M X f D
  have hM : 64*ell ≤ M := Nat.mul_le_mul_right ell hk
  have he' : (1 : ℝ) ≤ ell := by exact_mod_cast he
  have hM' : (64 : ℝ)*ell ≤ M := by exact_mod_cast hM
  have hD : 0 < D := Real.log_pos ((lt_div_iff₀ (by positivity)).2 (by linarith))
  let c (i : ℕ) := 4 * (4 / ((L^i*ell : ℕ)*D))^2
  have hc (i : ℕ) : 0 ≤ c i := by positivity
  have hp (x : X) : e x * dirichletSite X f x ≤
      ∑ i ∈ Finset.range (k+1),
        c i * (if x.val ∈ screenBall X o (L^(i+1)*ell : ℕ) then e x else 0) := by
    by_cases hx : siteMaxDist o x.val < ell
    · rw [dirichletSite_zero X f x (fun y hy => inner_const he hM hR o x y hx hy),
        mul_zero]
      exact Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (by split <;> simp [he₀])
    obtain ⟨i, hi, hlow, hhigh⟩ := shell_exists hL he (le_of_not_gt hx)
      (box_dist he hM x.property)
    have hpos : 0 < L^i*ell := Nat.mul_pos (Nat.pow_pos (by omega)) he
    have hiM : L^i*ell ≤ M := Nat.mul_le_mul_right ell (Nat.pow_le_pow_right (by omega) hi)
    have hinc := dirichletSite_bound X f x (4/((L^i*ell : ℕ)*D)) (by positivity)
      fun y hy => by
        rw [abs_sub_comm]
        exact edge_increment he hM hR o x y x.property hy (by exact_mod_cast hpos)
          (by exact_mod_cast hiM) (by exact_mod_cast hlow)
    have hball : x.val ∈ screenBall X o (L^(i+1)*ell : ℕ) :=
      Finset.mem_filter.mpr ⟨x.property, by exact_mod_cast hhigh.le⟩
    calc
      _ ≤ e x * c i := mul_le_mul_of_nonneg_left hinc (he₀ x)
      _ = c i * (if x.val ∈ screenBall X o (L^(i+1)*ell : ℕ) then e x else 0) := by
        rw [ite_eq_left hball, mul_comm]
      _ ≤ _ := Finset.single_le_sum (s := Finset.range (k+1))
        (f := fun i => c i * (if x.val ∈ screenBall X o (L^(i+1)*ell : ℕ)
          then e x else 0))
        (fun i _ => mul_nonneg (hc i) (by split <;> simp [he₀]))
        (Finset.mem_range.mpr (by omega))
  calc
    _ ≤ ∑ x : X, ∑ i ∈ Finset.range (k+1),
        c i * (if x.val ∈ screenBall X o (L^(i+1)*ell : ℕ) then e x else 0) :=
      Finset.sum_le_sum fun x _ => hp x
    _ = _ := by rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]; rfl

end SigmaModel.MassTestScore
