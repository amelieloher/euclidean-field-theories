module

public import SigmaModel.Proofs.Spin.VarianceBelow.Counting
public import SigmaModel.Proofs.Spin.VarianceBelow.Geometry
public import SigmaModel.Proofs.Spin.VarianceBelow.Radial
import SigmaModel.Proofs.Cost.Budget.SeriesTools

/-!
# Lower range of the spin variance sum
SpinVarianceBelow, L3761–L3772. Square summability of the radial majorant
and the fibre count give one geometric power of decay in the depth difference.
-/

public section

namespace SigmaModel

open Classical

namespace SpinVarianceProof

private theorem entry_bound {d K B ν t a r v e u w b : ℝ}
    (hd : 0 ≤ d) (hK : 0 < K) (hB : 0 < B) (ht : 1 ≤ t) (hr : 0 ≤ r)
    (hb : |v| ≤ K * Real.exp (-a * r) ∧
      |e| ≤ K / (B ^ 2 * (1 + r) ^ 2) ∧
      |u| ≤ K * t ^ ν ∧ |w| ≤ K * t ^ ν ∧
      |u * w / b - 1 / B| ≤ K * t ^ (2 * ν + 1) / B ^ 2) :
    |d * (u * w / b - 1 / B) * v + u * w * e| ≤
      (d + K) * K ^ 2 * t ^ (2 * ν + 1) / B ^ 2 *
        (Real.exp (-a * r) + (1 + r)⁻¹ ^ 2) := by
  obtain ⟨hv, he, hu, hw, hdiff⟩ := hb
  have hp : (t ^ ν) ^ 2 ≤ t ^ (2 * ν + 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le ht (by push_cast; linarith)
  let Q := K ^ 2 * t ^ (2 * ν + 1) / B ^ 2
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hfirst : |d * (u * w / b - 1 / B) * v| ≤ d * Q * Real.exp (-a * r) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hd]
    calc
      _ ≤ d * (K * t ^ (2 * ν + 1) / B ^ 2) * (K * Real.exp (-a * r)) := by
        gcongr
      _ = _ := by dsimp [Q]; ring
  have hsecond : |u * w * e| ≤ K * Q * (1 + r)⁻¹ ^ 2 := by
    rw [abs_mul, abs_mul]
    calc
      _ ≤ K * t ^ ν * (K * t ^ ν) * (K / (B ^ 2 * (1 + r) ^ 2)) := by
        gcongr
      _ = K ^ 3 * (t ^ ν) ^ 2 / (B ^ 2 * (1 + r) ^ 2) := by ring
      _ ≤ K ^ 3 * t ^ (2 * ν + 1) / (B ^ 2 * (1 + r) ^ 2) := by gcongr
      _ = _ := by dsimp [Q]; rw [inv_pow, div_eq_mul_inv, mul_inv]; ring
  calc
    _ ≤ |d * (u * w / b - 1 / B) * v| + |u * w * e| := abs_add_le _ _
    _ ≤ d * Q * Real.exp (-a * r) + K * Q * (1 + r)⁻¹ ^ 2 := add_le_add hfirst hsecond
    _ ≤ (d + K) * Q * (Real.exp (-a * r) + (1 + r)⁻¹ ^ 2) := by
      nlinarith [mul_nonneg (mul_nonneg hK.le hQ) (Real.exp_nonneg (-a * r)),
        mul_nonneg (mul_nonneg hd hQ) (sq_nonneg (1 + r)⁻¹)]
    _ = _ := by dsimp [Q]; ring

private theorem level_bound {n L j R i : ℕ} [NeZero R] (hn : 3 ≤ n) (hL : 2 ≤ L)
    (hi : i < j) (hR : L ^ j ∣ R) (φ : ℝ → ℝ) {a K B D : ℝ}
    (hK : 0 < K) (hB : 1 ≤ B) (hD : 0 < D)
    (c : Lattice →₀ ℝ) (hc : c.support ⊆ spinDescendants (L ^ j) 0 none)
    (V E : Lattice → Lattice → ℝ) (w : Lattice → ℝ) (b : ℝ)
    (hrow : ∀ {G : Type} [AddCommGroup G] [Fintype G] (T : Periods G) (x : G),
      (∑ y, (Real.exp (-a * T.dist x y) + (1 + T.dist x y)⁻¹ ^ 2) ^ 2) ≤ D ^ 2)
    (hentry : ∀ x ∈ c.support, ∀ y ∈ c.support,
      let T := Periods.square (R / L ^ i) (R / L ^ i)
      let xᵢ := T.proj (ancestor (fun _ => ordinaryGrid φ L) 0 x i)
      let yᵢ := T.proj (ancestor (fun _ => ordinaryGrid φ L) 0 y i)
      let r := T.dist xᵢ yᵢ
      |V x y| ≤ K * Real.exp (-a * r) ∧
      |E x y| ≤ K / (B ^ 2 * (1 + r) ^ 2) ∧
      |w x| ≤ K * (1 + (j - i : ℕ) : ℝ) ^ spinNu n 1 ∧
      |w x * w y / b - 1 / B| ≤
        K * (1 + (j - i : ℕ) : ℝ) ^ (2 * spinNu n 1 + 1) / B ^ 2) :
    |spinQuadratic (fun x y => ((n : ℝ) - 1) * (w x * w y / b - 1 / B) * V x y +
      w x * w y * E x y) c| ≤
      (((n : ℝ) - 1 + K) * K ^ 2 * D) * spinArraySizeSq L j c / B ^ 2 *
        ((L : ℝ)⁻¹ ^ (j - i) * (1 + (j - i : ℕ) : ℝ) ^ (2 * spinNu n 1 + 1)) := by
  have hLp : 0 < L := by omega
  have hLr : (0 : ℝ) < L := by exact_mod_cast hLp
  have hd : 0 ≤ (n : ℝ) - 1 := by exact sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ n))
  have hdiv : 0 < R / L ^ i := Nat.div_pos
    (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne R)) ((Nat.pow_dvd_pow L hi.le).trans hR))
    (pow_pos hLp i)
  let _ : NeZero (R / L ^ i) := ⟨hdiv.ne'⟩
  let T := Periods.square (R / L ^ i) (R / L ^ i)
  let g (x : Lattice) := T.proj (ancestor (fun _ => ordinaryGrid φ L) 0 x i)
  let t : ℝ := 1 + (j - i : ℕ)
  let S := ((n : ℝ) - 1 + K) * K ^ 2 * t ^ (2 * spinNu n 1 + 1) / B ^ 2
  have hS : 0 ≤ S := by dsimp [S, t]; positivity
  let k (x y : Site (R / L ^ i) (R / L ^ i)) :=
    S * (Real.exp (-a * T.dist x y) + (1 + T.dist x y)⁻¹ ^ 2)
  have hksq (x : Site (R / L ^ i) (R / L ^ i)) : ∑ y, k x y ^ 2 ≤ (S * D) ^ 2 := by
    simp only [k, mul_pow, ← Finset.mul_sum]
    gcongr
    exact hrow T x
  have hpoint (x : Lattice) (hx : x ∈ c.support) (y : Lattice) (hy : y ∈ c.support) :
      |((n : ℝ) - 1) * (w x * w y / b - 1 / B) * V x y + w x * w y * E x y| ≤
        k (g x) (g y) := by
    exact entry_bound hd hK (by linarith)
      (by dsimp [t]; linarith [Nat.cast_nonneg (α := ℝ) (j-i)])
      (Tools.dist_nonneg T _ _) ⟨(hentry x hx y hy).1, (hentry x hx y hy).2.1,
        (hentry x hx y hy).2.2.1, (hentry y hy x hx).2.2.1, (hentry x hx y hy).2.2.2⟩
  have hquad := pullback_quadratic_le c.support g c _ k
    (M := (L : ℝ) ^ i) (N := (L : ℝ) ^ j) (D := S * D)
    (by positivity) (by positivity) (by positivity) (support_card_le hc)
    (support_fibre_card_le hLp hR hi.le φ hc) (fun x y => by dsimp [k]; positivity)
    (fun x y => by simp only [k, Tools.dist_symm T x y]) hksq hpoint
  change |∑ x ∈ c.support, ∑ y ∈ c.support, c x * c y * _| ≤ _
  refine hquad.trans_eq ?_
  have hpow : (L : ℝ) ^ i = (L : ℝ) ^ j * (L : ℝ)⁻¹ ^ (j - i) := by
    rw [inv_pow, ← div_eq_mul_inv]
    apply (eq_div_iff (pow_ne_zero _ hLr.ne')).mpr
    rw [← pow_add, Nat.add_sub_of_le hi.le]
  rw [spinArraySizeSq, Finsupp.sum, show (L : ℝ) ^ i = _ from hpow]
  dsimp [S, t]
  ring

end SpinVarianceProof

open SpinVarianceProof in
theorem SpinVarianceBelow.proof : SpinVarianceBelow.Stmt := by
  intro n L hn hL φ a K ha hK
  obtain ⟨D, hD, hrow⟩ := radial_square_bound ha
  have hd : 0 ≤ (n : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ n))
  have hL' : (1 : ℝ) < L := by exact_mod_cast (by omega : 1 < L)
  let p := 2 * spinNu n 1 + 1
  have hp : 0 ≤ p := by
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
    have h₁ : 0 ≤ (1 : ℝ) + n - 2 := by linarith
    have h₂ : 0 ≤ (n : ℝ) - 2 := by linarith
    norm_num [p, spinNu, harmonicExponent]
    positivity
  let ρ := (L : ℝ)⁻¹
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρ1 : ρ < 1 := by dsimp [ρ]; exact inv_lt_one_of_one_lt₀ hL'
  let f (h : ℕ) := ρ ^ (h+1) * (1 + (↑(h+1) : ℝ)) ^ p
  have hf (h : ℕ) : 0 ≤ f h := by dsimp [f]; positivity
  have hfs : Summable f := by
    have hs := (CostBudget.summable_geometric_affine_rpow hρ hρ1
      (show (0 : ℝ) ≤ 1 by norm_num) hp).mul_left ρ
    convert hs using 1
    ext h
    simp only [f, Nat.cast_add, Nat.cast_one, pow_succ, one_mul]
    ring
  let C := ((n : ℝ) - 1 + K) * K ^ 2 * D
  have hC : 0 < C := by dsimp [C]; positivity
  have hfs0 : 0 ≤ ∑' h, f h := tsum_nonneg hf
  refine ⟨C * (1 + ∑' h, f h), by positivity, ?_⟩
  intro j R _ hR B hB c hc V E w b _ he
  let F (i : ℕ) := spinQuadratic (fun x y =>
    ((n : ℝ) - 1) * (w i x * w i y / b i - 1 / B) * V i x y + w i x * w i y * E i x y) c
  let A := spinArraySizeSq L j c
  have hA : 0 ≤ A := by dsimp [A, spinArraySizeSq, Finsupp.sum]; positivity
  have hcoef : 0 ≤ C * A / B ^ 2 := by positivity
  have hlev (i : ℕ) (hi : i < j) : |F i| ≤ C * A / B ^ 2 * f (j - 1 - i) := by
    have hk : j - 1 - i + 1 = j - i := by omega
    simpa only [F, A, C, f, hk, ρ, p] using
      level_bound hn hL hi hR φ hK hB hD c hc (V i) (E i) (w i) (b i) hrow (he i hi)
  change |∑ i ∈ Finset.range j, F i| ≤ _
  calc
    _ ≤ ∑ i ∈ Finset.range j, |F i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range j, C * A / B ^ 2 * f (j - 1 - i) :=
      Finset.sum_le_sum fun i hi => hlev i (Finset.mem_range.mp hi)
    _ = C * A / B ^ 2 * ∑ i ∈ Finset.range j, f i := by
      rw [← Finset.mul_sum, Finset.sum_range_reflect]
    _ ≤ C * A / B ^ 2 * (1 + ∑' h, f h) :=
      mul_le_mul_of_nonneg_left ((hfs.sum_le_tsum _ (fun h _ => hf h)).trans (by linarith))
        hcoef
    _ = _ := by dsimp [A]; ring

end SigmaModel
