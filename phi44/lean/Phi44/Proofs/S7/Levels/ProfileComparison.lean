module

public import Phi44.Statements.S7.GaussianReference
public import Phi44.Statements.Foundations.Fnd.Fourier
import Phi44.Proofs.S7.Levels.Fourier
import Phi44.Proofs.S7.Levels.Geometry
import Phi44.Proofs.S7.Levels.Mesh
import Mathlib.Algebra.BigOperators.Fin

/-!
# Entrywise quartic profile comparison

We replace the continuum quadrature in paper lines 771–785 by a comparison on
nested spatial grids. The normalized means agree to the required accuracy
at the common grid points, and the discrete derivative bound controls the
variation from those points to the other points on the fine grid.
-/

public section

open scoped Matrix

namespace Phi44.Proofs

private theorem abs_four_mul {a b c d δ K : ℝ} (hK : 0 ≤ K) (ha : |a| ≤ δ)
    (hb : |b| ≤ K) (hc : |c| ≤ K) :
    |a * b * c * d| ≤ δ * K ^ 2 * |d| := by
  simp only [abs_mul]
  have hδ := (abs_nonneg _).trans ha
  have h := mul_le_mul (mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha))
    hc (abs_nonneg _) (mul_nonneg hδ hK)
  simpa only [pow_two, mul_assoc] using mul_le_mul_of_nonneg_right h (abs_nonneg d)

private theorem abs_four_product_difference (f g : Fin 4 → ℝ) (δ K : ℝ) (hK : 0 ≤ K)
    (hf : ∀ i, |f i| ≤ K) (hg : ∀ i, |g i| ≤ K) (hfg : ∀ i, |f i - g i| ≤ δ) :
    |(∏ i, f i) - (∏ i, g i)| ≤ δ * K ^ 2 * (|f 1| + |f 2| + |f 3| + |g 2|) := by
  rw [Fin.prod_univ_four, Fin.prod_univ_four]
  have he :
      f 0 * f 1 * f 2 * f 3 - g 0 * g 1 * g 2 * g 3 =
        (f 0 - g 0) * f 2 * f 3 * f 1 + (f 1 - g 1) * g 0 * f 3 * f 2 +
          (f 2 - g 2) * g 0 * g 1 * f 3 + (f 3 - g 3) * g 0 * g 1 * g 2 := by ring
  rw [he]
  refine (abs_add_le ..).trans ?_
  have htop := (abs_add_le ((f 0 - g 0) * f 2 * f 3 * f 1 + (f 1 - g 1) * g 0 * f 3 * f 2)
    ((f 2 - g 2) * g 0 * g 1 * f 3)).trans
      (add_le_add_left (abs_add_le ((f 0 - g 0) * f 2 * f 3 * f 1)
        ((f 1 - g 1) * g 0 * f 3 * f 2)) _)
  have h₀ := abs_four_mul hK (hfg 0) (hf 2) (hf 3) (d := f 1)
  have h₁ := abs_four_mul hK (hfg 1) (hg 0) (hf 3) (d := f 2)
  have h₂ := abs_four_mul hK (hfg 2) (hg 0) (hg 1) (d := f 3)
  have h₃ := abs_four_mul hK (hfg 3) (hg 0) (hg 1) (d := g 2)
  exact (add_le_add htop le_rfl).trans
    ((add_le_add (add_le_add (add_le_add h₀ h₁) h₂) h₃).trans_eq (by ring))

private theorem levels_product_sum_diff {X : Type} [Fintype X] (f g : Fin 4 → X → ℝ)
    (δ K M : ℝ) (hδ : 0 ≤ δ) (hK : 0 ≤ K)
    (hf : ∀ i x, |f i x| ≤ K) (hg : ∀ i x, |g i x| ≤ K)
    (hfg : ∀ i x, |f i x - g i x| ≤ δ)
    (hfs : ∀ i, ∑ x, |f i x| ≤ M) (hgs : ∀ i, ∑ x, |g i x| ≤ M) :
    |(∑ x, ∏ i, f i x) - (∑ x, ∏ i, g i x)| ≤ 4 * δ * K ^ 2 * M := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ x, |(∏ i, f i x) - (∏ i, g i x)| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ x, δ * K ^ 2 * (|f 1 x| + |f 2 x| + |f 3 x| + |g 2 x|) :=
      Finset.sum_le_sum fun x _ => abs_four_product_difference _ _ δ K hK
        (fun i => hf i x) (fun i => hg i x) (fun i => hfg i x)
    _ = δ * K ^ 2 * ((∑ x, |f 1 x|) + (∑ x, |f 2 x|) + (∑ x, |f 3 x|) + (∑ x, |g 2 x|)) := by
      rw [← Finset.mul_sum]
      simp only [Finset.sum_add_distrib]
    _ ≤ δ * K ^ 2 * (M + M + M + M) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add (hfs 1) (hfs 2)) (hfs 3)) (hgs 2))
        (by positivity)
    _ = _ := by ring

private theorem levels_mean_mesh_bounds (hG : GaussianReference.Stmt) :
    ∃ C > (0 : ℝ), ∃ G > (0 : ℝ), ∀ (b : ℕ) [NeZero b], 3 ≤ b → Odd b →
      ∀ (m N : ℕ) [NeZero N], Even N →
      ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ y : TorusSite N,
       (∀ x, |(b : ℝ) ^ m * condMean b 0 m N ν t x y| ≤ C) ∧
       (∀ (x : TorusSite (b ^ m * N)) i,
         |(b : ℝ) ^ m * condMean b 0 m N ν t (x + unitSite i) y -
           (b : ℝ) ^ m * condMean b 0 m N ν t x y| ≤ C / (b : ℝ) ^ m) ∧
       ∑ x, |(b : ℝ) ^ m * condMean b 0 m N ν t x y| ≤ G * ((b : ℝ) ^ m) ^ 4 := by
  obtain ⟨a, ha, C, hC, hG⟩ := hG
  let G := C * (2 * (1 + (a / 2)⁻¹)) ^ 4
  have ha₂ : 0 < a / 2 := by positivity
  have hG₀ : 0 < G :=
    mul_pos hC (pow_pos (mul_pos (by norm_num) (add_pos_of_pos_of_nonneg zero_lt_one (by positivity))) _)
  refine ⟨C, hC, G, hG₀, ?_⟩
  intro b _ hb₃ hb m N _ hN ν hν t ht y
  obtain ⟨_, _, _, _, _, _, hJ, _⟩ := (hG b hb₃ hb).1 N hN m ν hν t ht
  let s := (b : ℝ) ^ m
  have hs₁ : 1 ≤ s := one_le_pow₀ (by exact_mod_cast NeZero.pos b)
  have hs : 0 < s := zero_lt_one.trans_le hs₁
  have hraw x := hJ 0 m.zero_le x y
  simp only [Nat.sub_zero] at hraw
  have hdecay (x : TorusSite (b ^ m * N)) :
      |s * condMean b 0 m N ν t x y| ≤ C * Real.exp (-(a / 2) * torusDist1 x (scaleSite (b ^ m) y) / s) := by
    have h := hraw x
    have he : |condMean b 0 m N ν t x y| ≤ C * s⁻¹ *
        Real.exp (-a * torusDist x (scaleSite (b ^ m) y) / s) := by
      exact (le_add_of_nonneg_right (abs_nonneg _) |>.trans
        (le_add_of_nonneg_right (by positivity))).trans h
    rw [abs_mul, abs_of_pos hs]
    refine (mul_le_mul_of_nonneg_left he hs.le).trans ?_
    rw [← mul_assoc s (C * s⁻¹),
      show s * (C * s⁻¹) = C by rw [← mul_assoc, mul_comm s C, mul_assoc, mul_inv_cancel₀ hs.ne', mul_one]]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hC.le
    apply div_le_div_of_nonneg_right _ hs.le
    have hdist := levels_dist1_le_two_dist x (scaleSite (b ^ m) y)
    linarith only [mul_le_mul_of_nonneg_left hdist ha.le]
  refine ⟨fun x => (hdecay x).trans ?_, ?_, ?_⟩
  · exact mul_le_of_le_one_right hC.le (Real.exp_le_one_iff.mpr (by
      have hh := Nat.cast_nonneg (α := ℝ) (torusDist1 x (scaleSite (b ^ m) y))
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) hh) hs.le))
  · intro x i
    change |s * condMean b 0 m N ν t (x + unitSite i) y - s * condMean b 0 m N ν t x y| ≤ C / s
    rw [← mul_sub, abs_mul, abs_of_pos hs]
    have hstep := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => abs_nonneg
      (condMean b 0 m N ν t (x + unitSite j) y - condMean b 0 m N ν t x y)) (Finset.mem_univ i)
    refine (mul_le_mul_of_nonneg_left hstep hs.le).trans ?_
    have h := hraw x
    have hexp : Real.exp (-a * torusDist x (scaleSite (b ^ m) y) / s) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (Real.sqrt_nonneg _)) hs.le)
    exact (le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _)) |>.trans h).trans
      (mul_le_of_le_one_right (by positivity) hexp)
  · calc
      _ ≤ ∑ x : TorusSite (b ^ m * N), C * Real.exp
          (-(a / 2) * torusDist1 x (scaleSite (b ^ m) y) / s) := Finset.sum_le_sum (fun x _ => hdecay x)
      _ ≤ G * s ^ 4 := by
        rw [← Finset.mul_sum]
        simp_rw [levels_dist1_symm _ (scaleSite (b ^ m) y)]
        refine (mul_le_mul_of_nonneg_left
          (levels_sum_exp_dist1_mesh (a / 2) s ha₂ hs₁ (scaleSite (b ^ m) y)) hC.le).trans_eq ?_
        dsimp [G]
        rw [mul_assoc]

/-- At fixed block size the entrywise difference of quartic profiles is of order
one fine mesh spacing. -/
theorem levels_profile_entries (hG : GaussianReference.Stmt) (hF : TorusFourier.Stmt) :
    ∀ (b : ℕ) [NeZero b], 3 ≤ b → Odd b → ∃ K > (0 : ℝ),
      ∀ (m : ℕ), 1 ≤ m → ∀ (N : ℕ) [NeZero N], Even N →
      ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ ys : Fin 4 → TorusSite N,
        |quarticProfile b m N ν t ys - quarticProfile b (m - 1) N ν t ys| ≤ K / (b : ℝ) ^ m := by
  obtain ⟨C, hC, G, hG₀, hmesh⟩ := levels_mean_mesh_bounds hG
  obtain ⟨L, hL, hmatch⟩ := levels_mean_entries_at_matching_sites hF
  intro b _ hb₃ hb
  let K := ((b : ℝ) * (L + 4 * C))
  have hb₀ : 0 < (b : ℝ) := by exact_mod_cast NeZero.pos b
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨4 * K * C ^ 2 * G, by positivity, ?_⟩
  intro m hm N _ hN ν hν t ht ys
  let s := (b : ℝ) ^ m
  let l := (b : ℝ) ^ (m - 1)
  have hs : 0 < s := pow_pos hb₀ m
  have hl : 0 < l := pow_pos hb₀ _
  have he : b ^ m = b ^ (m - 1) * b := by
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ]
  have hscale : s = l * b := by dsimp [s, l]; exact_mod_cast he
  have hP : b * (b ^ (m - 1) * N) = b ^ m * N := by rw [he, ← Nat.mul_assoc, Nat.mul_comm b]
  let e := levelsMeshIndex hP
  let f (i : Fin 4) (x : TorusSite (b ^ m * N)) := s * condMean b 0 m N ν t x (ys i)
  let g₀ (i : Fin 4) (x : TorusSite (b ^ (m - 1) * N)) := l * condMean b 0 (m - 1) N ν t x (ys i)
  let g (i : Fin 4) (x : TorusSite (b ^ m * N)) := g₀ i (e.symm x).1
  have hf i := hmesh b hb₃ hb m N hN ν hν t ht (ys i)
  have hg i := hmesh b hb₃ hb (m - 1) N hN ν hν t ht (ys i)
  have hfg i x : |f i x - g i x| ≤ K / s := by
    let p := e.symm x
    have hx : e (p.1, p.2) = x := e.apply_symm_apply x
    have hstep := levels_mesh_oscillation hP (f i) (C / s) (by positivity) (hf i).2.1 p.1 p.2
    change |f i (e (p.1, p.2)) - f i (e (p.1, 0))| ≤ _ at hstep
    rw [hx] at hstep
    have hpoint := hmatch b hb₃ hb m hm N hN ν hν t ht (e (p.1, 0)) p.1
      (levelsMeshIndex_zero_val hP p.1) (ys i)
    refine (abs_sub_le _ (f i (e (p.1, 0))) _).trans ?_
    change |f i (e (p.1, 0)) - g i x| ≤ L / l at hpoint
    refine (add_le_add hstep hpoint).trans_eq ?_
    dsimp [K]
    rw [hscale]
    field_simp [hl.ne', hb₀.ne']
    ring
  have hgs i : ∑ x, |g i x| ≤ G * s ^ 4 := by
    change ∑ x, |g₀ i (e.symm x).1| ≤ _
    rw [levels_mesh_sum hP (fun z => |g₀ i z|)]
    exact (mul_le_mul_of_nonneg_left (hg i).2.2 (by positivity)).trans_eq (by rw [hscale, mul_pow]; ring)
  have hsum := levels_product_sum_diff f g (K / s) C (G * s ^ 4) (by positivity) hC.le
    (fun i x => (hf i).1 x) (fun i x => (hg i).1 (e.symm x).1) hfg (fun i => (hf i).2.2) hgs
  have hfq : (∑ x, ∏ i, f i x) = s ^ 4 * quarticProfile b m N ν t ys := by
    unfold quarticProfile
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    simp only [f, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hgq : (∑ x, ∏ i, g i x) = s ^ 4 * quarticProfile b (m - 1) N ν t ys := by
    refine (levels_mesh_sum hP (fun z => ∏ i, g₀ i z)).trans ?_
    have hcoarse : ∑ x, ∏ i, g₀ i x = l ^ 4 * quarticProfile b (m - 1) N ν t ys := by
      unfold quarticProfile
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      simp only [g₀, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hcoarse, hscale, mul_pow]
    ring
  rw [hfq, hgq, ← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg hs.le _)] at hsum
  exact (mul_le_mul_iff_right₀ (pow_pos hs 4)).mp (hsum.trans_eq (by ring))

end Phi44.Proofs
