module

public import Phi44.Statements.S8a.StepKernels
public import Phi44.Statements.S7.ReferenceZ4
public import Phi44.Statements.Foundations.S7.ReferenceChainZ4
import Phi44.Proofs.S8b.Coef.LatticeReverse
import Phi44.Proofs.S7.RefZ4Limit.Geometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The covariance decrease on the infinite lattice (paper lines 1667 and 1801–1805) -/

namespace Phi44.Proofs

/-- An entrywise power difference keeps the decay of the first power. -/
public theorem kernels_power_le {a d K L E s : ℝ} (hs : 0 < s) (hK : 0 < K) (hL : 0 < L)
    (hE : 0 ≤ E) (ha : |a| ≤ K * (s ^ 2)⁻¹) (hd : |d| ≤ K * (s ^ 2)⁻¹)
    (hab : |a - d| ≤ L * (s ^ 2)⁻¹ * E)
    {k : ℕ} (hk : k ∈ ({1, 2, 3} : Finset ℕ)) :
    |a ^ k - d ^ k| ≤ (L * (1 + 2 * K + 3 * K ^ 2)) * (s ^ (2 * k))⁻¹ * E := by
  have hh : 0 ≤ K * (s ^ 2)⁻¹ := by positivity
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · simp only [pow_one, Nat.reduceMul]
    exact hab.trans (by gcongr; nlinarith)
  · have hsum : |a + d| ≤ 2 * (K * (s ^ 2)⁻¹) := by
      calc
        _ ≤ |a| + |d| := abs_add_le _ _
        _ ≤ _ := by linarith
    calc
      _ = |a - d| * |a + d| := by rw [← abs_mul]; congr 1; ring
      _ ≤ (L * (s ^ 2)⁻¹ * E) * (2 * (K * (s ^ 2)⁻¹)) :=
        mul_le_mul hab hsum (abs_nonneg _) (by positivity)
      _ = (L * (2 * K)) * (s ^ (2 * 2))⁻¹ * E := by field_simp; ring
      _ ≤ _ := by gcongr; nlinarith
  · have hsum : |a ^ 2 + a * d + d ^ 2| ≤ 3 * (K * (s ^ 2)⁻¹) ^ 2 := by
      have hm : |a * d| ≤ (K * (s ^ 2)⁻¹) ^ 2 := by
        rw [abs_mul, pow_two]
        exact mul_le_mul ha hd (abs_nonneg _) hh
      have ha' := pow_le_pow_left₀ (abs_nonneg a) ha 2
      have hd' := pow_le_pow_left₀ (abs_nonneg d) hd 2
      rw [sq_abs] at ha' hd'
      calc
        _ ≤ |a ^ 2 + a * d| + |d ^ 2| := abs_add_le _ _
        _ ≤ (|a ^ 2| + |a * d|) + |d ^ 2| := add_le_add_left (abs_add_le _ _) _
        _ ≤ _ := by rw [abs_of_nonneg (sq_nonneg a), abs_of_nonneg (sq_nonneg d)]; linarith
    calc
      _ = |a - d| * |a ^ 2 + a * d + d ^ 2| := by rw [← abs_mul]; congr 1; ring
      _ ≤ (L * (s ^ 2)⁻¹ * E) * (3 * (K * (s ^ 2)⁻¹) ^ 2) :=
        mul_le_mul hab hsum (abs_nonneg _) (by positivity)
      _ = (L * (3 * K ^ 2)) * (s ^ (2 * 3))⁻¹ * E := by field_simp; ring
      _ ≤ _ := by gcongr; linarith

private theorem lattice_row {r : ℝ} (hr : 0 < r) :
    ∃ B > (0 : ℝ), ∀ (s : ℕ) [NeZero s] (x : Site),
      Summable (fun u : Site => Real.exp (-r * siteNorm (x - (s : ℤ) • u) / (s : ℝ))) ∧
      ∑' u : Site, Real.exp (-r * siteNorm (x - (s : ℤ) • u) / (s : ℝ)) ≤ B := by
  let B := Real.exp (2 * r) * ∑' z : Site, Real.exp (-r * siteNorm z)
  have hbase : Summable (fun z : Site => Real.exp (-r * siteNorm z)) := by
    simpa only [sub_zero] using refZ4_exp_summable hr 0
  refine ⟨B, mul_pos (Real.exp_pos _) (hbase.tsum_pos (fun _ => Real.exp_nonneg _) 0
    (Real.exp_pos _)), ?_⟩
  intro s _ x
  have hs : (0 : ℝ) < s := Nat.cast_pos.mpr (NeZero.pos s)
  have hsZ : (0 : ℤ) < s := by exact_mod_cast NeZero.pos s
  let v : Site := fun k => x k / (s : ℤ)
  have hrem : siteNorm (x - (s : ℤ) • v) ≤ 2 * s := by
    unfold siteNorm
    refine (Real.sqrt_le_iff).mpr ⟨by positivity, ?_⟩
    calc
      _ ≤ ∑ _ : Fin 4, (s : ℝ) ^ 2 := by
        apply Finset.sum_le_sum
        intro k _
        have he : (x - (s : ℤ) • v) k = x k % (s : ℤ) := by
          change x k - (s : ℤ) * (x k / (s : ℤ)) = _
          have := Int.emod_add_mul_ediv (x k) (s : ℤ)
          omega
        rw [he]
        have h0 : (0 : ℝ) ≤ ((x k % (s : ℤ) : ℤ) : ℝ) := by
          exact_mod_cast Int.emod_nonneg (x k) hsZ.ne'
        have h1 : ((x k % (s : ℤ) : ℤ) : ℝ) ≤ (s : ℝ) := by
          exact_mod_cast (Int.emod_lt_of_pos (x k) hsZ).le
        exact pow_le_pow_left₀ h0 h1 2
      _ = _ := by simp; ring
  have hbase' : Summable (fun u : Site => Real.exp (2 * r) * Real.exp (-r * siteNorm (u - v))) :=
    (refZ4_exp_summable hr v).mul_left _
  have hle (u : Site) : Real.exp (-r * siteNorm (x - (s : ℤ) • u) / (s : ℝ)) ≤
      Real.exp (2 * r) * Real.exp (-r * siteNorm (u - v)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have H := refZ4_siteNorm_sub_le ((s : ℤ) • u) x ((s : ℤ) • v)
    rw [← smul_sub, refZ4_siteNorm_smul, refZ4_siteNorm_sub_comm ((s : ℤ) • u) x] at H
    apply (div_le_iff₀ hs).mpr
    nlinarith only [mul_le_mul_of_nonneg_left H hr.le, mul_le_mul_of_nonneg_left hrem hr.le]
  have hsum := hbase'.of_nonneg_of_le (fun _ => Real.exp_nonneg _) hle
  refine ⟨hsum, (hsum.tsum_le_tsum hle hbase').trans_eq ?_⟩
  rw [tsum_mul_left]
  congr 1
  exact (Equiv.subRight v).tsum_eq (fun z : Site => Real.exp (-r * siteNorm z))


/-- For a short line with three legs, reserve half of the decay on the outer legs. -/
public theorem kernels_split_exp {c b X Y Z T : ℝ} (hc : 0 ≤ c) (hb : 1 ≤ b)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hZ : 0 ≤ Z) (hT : T ≤ X + b * Z + Y) :
    Real.exp (-c * X) * Real.exp (-c * Z) * Real.exp (-c * Y) ≤
      Real.exp (-(c / 2) * X) * Real.exp (-(c / 2) * Y) *
        Real.exp (-(c / 2) * (T / b)) := by
  simp only [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have H : T / b ≤ X + 2 * Z + Y := by
    apply (div_le_iff₀ (by linarith : 0 < b)).mpr
    nlinarith only [hT, mul_nonneg (sub_nonneg.mpr hb) hX,
      mul_nonneg (sub_nonneg.mpr hb) hY, mul_nonneg (zero_le_one.trans hb) hZ]
  nlinarith only [mul_le_mul_of_nonneg_left H hc]

private theorem lattice_sandwich {A B D : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D)
    {F G f g : Site → ℝ} {M : Site → Site → ℝ}
    (hf : Summable f) (hg : Summable g) (hf₀ : ∀ u, 0 ≤ f u) (hg₀ : ∀ u, 0 ≤ g u)
    (hfB : ∑' u, f u ≤ B) (hgB : ∑' u, g u ≤ B)
    (hle : ∀ u v, |F u * M u v * G v| ≤ (A * f u) * (A * g v) * D) :
    Summable (fun uv : Site × Site => F uv.1 * M uv.1 uv.2 * G uv.2) ∧
      |∑' uv : Site × Site, F uv.1 * M uv.1 uv.2 * G uv.2| ≤ (A * B) ^ 2 * D := by
  have hs₀ := (hf.mul_left A).mul_of_nonneg (hg.mul_left A)
    (fun u => mul_nonneg hA (hf₀ u)) (fun v => mul_nonneg hA (hg₀ v))
  have hs := hs₀.mul_right D
  have h := hs.of_norm_bounded (fun uv : Site × Site => by rw [Real.norm_eq_abs]; exact hle uv.1 uv.2)
  refine ⟨h, ?_⟩
  have hB := (tsum_nonneg hf₀).trans hfB
  calc
    _ ≤ ∑' uv : Site × Site, |F uv.1 * M uv.1 uv.2 * G uv.2| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm h.norm
    _ ≤ ∑' uv : Site × Site, (A * f uv.1) * (A * g uv.2) * D :=
      h.abs.tsum_le_tsum (fun uv => hle uv.1 uv.2) hs
    _ = (A * ∑' u, f u) * (A * ∑' v, g v) * D := by
      rw [tsum_mul_right, hs₀.tsum_prod]
      simp_rw [tsum_mul_left, tsum_mul_right]
      rw [tsum_mul_left]
    _ ≤ _ := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left hfB hA) (mul_le_mul_of_nonneg_left hgB hA)
          (mul_nonneg hA (tsum_nonneg hg₀)) (mul_nonneg hA hB)) hD

/-- The uniform covariance and short-line bounds on `ℤ⁴`, including at mass zero. -/
public theorem stepKernelsOnZ4_of (h1 : GaussianReference.onZ4.Stmt)
    (h2 : ReferenceChain.onZ4.Stmt) (_h3 : ReferenceZ4.limit.Stmt) : StepKernels.onZ4.Stmt := by
  obtain ⟨c, hc, A, hA, H⟩ := h1
  obtain ⟨B, hB, hrow⟩ := lattice_row (half_pos hc)
  let K := (A * B) ^ 2 * A
  have hK : 0 < K := by dsimp only [K]; positivity
  let L := K * (1 + 2 * K + 3 * K ^ 2)
  have hL : K ≤ L := by dsimp only [L]; nlinarith
  intro b _ hb ho
  have hb₁ : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hb₀ : (0 : ℝ) < b := zero_lt_one.trans_le hb₁
  refine ⟨c / 2, half_pos hc, L, hK.trans_le hL, ?_⟩
  intro m ν hν t ht
  let t' := (b : ℝ) ^ 2 * t
  have ht₀ : t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨ht.1, ht.2.trans (inv_le_one_of_one_le₀ (one_le_pow₀ hb₁))⟩
  have ht' : t' ∈ Set.Icc (0 : ℝ) 1 := ⟨mul_nonneg (sq_nonneg _) ht.1,
    (mul_le_mul_of_nonneg_left ht.2 (sq_nonneg _)).trans_eq (mul_inv_cancel₀ (pow_ne_zero _ hb₀.ne'))⟩
  have hp (j : ℕ) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (x u : Site) :
      |condMeanZ4 b 0 j ν τ x u| ≤ A * ((b : ℝ) ^ j)⁻¹ *
        Real.exp (-c * siteNorm (x - ((b ^ j : ℕ) : ℤ) • u) / (b : ℝ) ^ j) := by
    have hh := (H b hb ho j ν hν τ hτ).2.2.2.2.2.1 0 (Nat.zero_le j) x u
    simp only [Nat.sub_zero] at hh
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans
      ((le_add_of_nonneg_right (by positivity)).trans hh)
  have hbound (j : ℕ) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (x y : Site) :
      Summable (fun uv : Site × Site => condMeanZ4 b 0 j ν τ x uv.1 *
        refCovKernelZ4 b j ν τ (uv.2 - uv.1) * condMeanZ4 b 0 j ν τ y uv.2) ∧
      |levelZeroCovZ4 b j ν τ x y| ≤ K * (((b : ℝ) ^ j) ^ 2)⁻¹ := by
    let s := (b : ℝ) ^ j
    let e (x u : Site) := Real.exp (-(c / 2) * siteNorm (x - ((b ^ j : ℕ) : ℤ) • u) / s)
    have hrow' (x : Site) : Summable (e x) ∧ ∑' u, e x u ≤ B := by
      simpa only [e, s, Nat.cast_pow] using hrow (b ^ j) x
    have hh (x u : Site) : |condMeanZ4 b 0 j ν τ x u| ≤ (A * s⁻¹) * e x u := by
      apply (hp j hτ x u).trans
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      dsimp only [e, s]
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith only [mul_nonneg hc.le (refZ4_siteNorm_nonneg (x - ((b ^ j : ℕ) : ℤ) • u))]
    have hcov (z : Site) : |refCovKernelZ4 b j ν τ z| ≤ A :=
      ((H b hb ho j ν hν τ hτ).2.2.2.2.2.2.2.1 z).trans
        (div_le_self hA.le (one_le_pow₀ (le_add_of_nonneg_right (refZ4_siteNorm_nonneg z))))
    obtain ⟨hs, hle⟩ := lattice_sandwich (A := A * s⁻¹) (D := A) (by positivity) hA.le
      (hrow' x).1 (hrow' y).1 (fun _ => Real.exp_nonneg _) (fun _ => Real.exp_nonneg _)
      (hrow' x).2 (hrow' y).2 (F := condMeanZ4 b 0 j ν τ x) (G := condMeanZ4 b 0 j ν τ y)
      (M := fun u v => refCovKernelZ4 b j ν τ (v - u)) (fun u v => by
        rw [abs_mul, abs_mul]
        calc
          _ ≤ ((A * s⁻¹) * e x u) * A * ((A * s⁻¹) * e y v) :=
            mul_le_mul (mul_le_mul (hh x u) (hcov _) (abs_nonneg _) (by positivity))
              (hh y v) (abs_nonneg _) (by positivity)
          _ = _ := by ring)
    exact ⟨hs, hle.trans_eq (by dsimp only [K, s]; field_simp)⟩
  have hi := h2 b hb ho m ν hν t ht
  have hshort := coef_stepDecreaseZ4_one h2 ⟨c, hc, A, hA, H⟩ b hb ho m ν hν t ht
  refine ⟨hi.1, hi.2.1, ?_, hshort, ?_⟩
  · intro x y
    obtain ⟨hs, hh⟩ := hbound m ht₀ x y
    obtain ⟨hs', hh'⟩ := hbound (m + 1) ht' x y
    exact ⟨hs, hs', hh.trans (by gcongr), hh'.trans (by gcongr)⟩
  · intro k hk x y
    let s := (b : ℝ) ^ m
    let e (x u : Site) := Real.exp (-(c / 2) * siteNorm (x - ((b ^ m : ℕ) : ℤ) • u) / s)
    let E := Real.exp (-(c / 2) * siteNorm (x - y) / (b : ℝ) ^ (m + 1))
    have hrow' (x : Site) : Summable (e x) ∧ ∑' u, e x u ≤ B := by
      simpa only [e, s, Nat.cast_pow] using hrow (b ^ m) x
    have hrate (u v : Site) :
        Real.exp (-c * siteNorm (x - ((b ^ m : ℕ) : ℤ) • u) / s) *
          Real.exp (-c * siteNorm (u - v) / b) *
          Real.exp (-c * siteNorm (y - ((b ^ m : ℕ) : ℤ) • v) / s) ≤ e x u * e y v * E := by
      let z (u : Site) := ((b ^ m : ℕ) : ℤ) • u
      have hs : 0 < s := by dsimp only [s]; positivity
      have hh := refZ4_siteNorm_sub_le x (z u) y
      have hh' := refZ4_siteNorm_sub_le (z u) (z v) y
      rw [← smul_sub, refZ4_siteNorm_smul, Nat.cast_pow, refZ4_siteNorm_sub_comm (z v) y] at hh'
      have htri : siteNorm (x - y) / s ≤ siteNorm (x - z u) / s +
          (b : ℝ) * (siteNorm (u - v) / b) + siteNorm (y - z v) / s := by
        rw [mul_div_cancel₀ _ hb₀.ne']
        apply (div_le_iff₀ hs).mpr
        have hmul (a : ℝ) : a / s * s = a := div_mul_cancel₀ _ hs.ne'
        rw [add_mul, add_mul, hmul, hmul]
        dsimp only [s]
        linarith
      have He := kernels_split_exp hc.le hb₁ (div_nonneg (refZ4_siteNorm_nonneg _) hs.le)
        (div_nonneg (refZ4_siteNorm_nonneg _) hs.le)
        (div_nonneg (refZ4_siteNorm_nonneg _) hb₀.le) htri
      simpa only [e, E, z, mul_div_assoc, div_div, s, pow_succ] using He
    have hγ := (H b hb ho m ν hν t ht₀).2.2.2.2.2.2.1
    obtain ⟨_, hdrop⟩ := lattice_sandwich (A := A * s⁻¹) (D := A * E)
      (by positivity) (by dsimp only [E]; positivity) (hrow' x).1 (hrow' y).1
      (fun _ => Real.exp_nonneg _) (fun _ => Real.exp_nonneg _) (hrow' x).2 (hrow' y).2
      (F := condMeanZ4 b 0 m ν t x) (G := condMeanZ4 b 0 m ν t y)
      (M := refGammaZ4 b m ν t) (fun u v => by
        rw [abs_mul, abs_mul]
        calc
          _ ≤ _ := mul_le_mul (mul_le_mul (hp m ht₀ x u) (hγ u v) (abs_nonneg _) (by positivity))
            (hp m ht₀ y v) (abs_nonneg _) (by positivity)
          _ = ((A * s⁻¹) ^ 2 * A) * (_ * _ * _) := by dsimp only [s]; ring
          _ ≤ ((A * s⁻¹) ^ 2 * A) * (e x u * e y v * E) :=
            mul_le_mul_of_nonneg_left (hrate u v) (by positivity)
          _ = _ := by ring)
    rw [(hshort x y).tsum_eq, stepDecreaseZ4, pow_one, pow_one] at hdrop
    have hdrop' : |levelZeroCovZ4 b m ν t x y - levelZeroCovZ4 b (m + 1) ν t' x y| ≤
        K * (s ^ 2)⁻¹ * E := hdrop.trans_eq (by dsimp only [K]; field_simp)
    have hnext : |levelZeroCovZ4 b (m + 1) ν t' x y| ≤ K * (s ^ 2)⁻¹ := by
      apply (hbound (m + 1) ht' x y).2.trans
      gcongr
      rw [pow_succ]
      exact le_mul_of_one_le_right (by positivity) hb₁
    exact kernels_power_le (by positivity) hK hK (Real.exp_nonneg _)
      (hbound m ht₀ x y).2 hnext hdrop' hk

end Phi44.Proofs
