module

public import SigmaModel.Statements.Loc.Filling
public import SigmaModel.Proofs.Bg.Sphere.Polar.Packing
public import Mathlib.Analysis.Normed.Module.Normalize

/-!
# Lipschitz filling of one square

`LocSquareFill` (L2842-L2852). A mesh on each side gives the centers for sphere
packing. Interpolate radially from the resulting pole and normalize.
-/

public section

open Metric

namespace SigmaModel

namespace LocSquareFill

private abbrev SquarePlane := Fin 2 → ℝ
private abbrev SquareBoundary := {z : SquarePlane // ‖z‖ = 1}
private abbrev SideMesh (k : ℕ) := Fin 2 × Bool × Fin (k + 1)

private theorem norm_eq_of_side (z : SquarePlane) (i : Fin 2)
    (hi : |z i| = 1) (hz : ∀ j, |z j| ≤ 1) : ‖z‖ = 1 :=
  le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => by
    simpa only [Real.norm_eq_abs] using hz j)
    (hi ▸ (show |z i| ≤ ‖z‖ from norm_le_pi_norm z i))

private theorem exists_unit_coordinate (z : SquareBoundary) : ∃ i, |z.val i| = 1 := by
  have hle (i : Fin 2) : |z.val i| ≤ 1 := by
    simpa only [Real.norm_eq_abs, z.property] using norm_le_pi_norm z.val i
  by_contra! h
  let R := max |z.val 0| |z.val 1|
  have hR : 0 ≤ R := (abs_nonneg _).trans (le_max_left _ _)
  have hR₁ : R < 1 := max_lt (lt_of_le_of_ne (hle 0) (h 0)) (lt_of_le_of_ne (hle 1) (h 1))
  have hz : ‖z.val‖ ≤ R := (pi_norm_le_iff_of_nonneg hR).2 <| by
    rw [Fin.forall_fin_two]
    exact ⟨le_max_left _ _, le_max_right _ _⟩
  exact (not_lt_of_ge (z.property ▸ hz)) hR₁

private theorem mesh_range {k : ℕ} (hk : 0 < k) (j : Fin (k + 1)) :
    |2 * (j.val : ℝ) / k - 1| ≤ 1 := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hj : (j.val : ℝ) ≤ k := by exact_mod_cast (show j.val ≤ k by omega)
  apply abs_le.mpr
  constructor
  · have : 0 ≤ 2 * (j.val : ℝ) / k := by positivity
    linarith
  · have : 2 * (j.val : ℝ) / k ≤ 2 := (div_le_iff₀ hk').2 (by linarith)
    linarith

private noncomputable def meshPoint {k : ℕ} (hk : 0 < k) (m : SideMesh k) :
    SquareBoundary := by
  let s : ℝ := if m.2.1 then 1 else -1
  have hs : |s| = 1 := by cases h : m.2.1 <;> simp [s, h]
  let z : SquarePlane := fun i => if i = m.1 then s else 2 * (m.2.2.val : ℝ) / k - 1
  refine ⟨z, norm_eq_of_side z m.1 (by simpa [z] using hs) fun i => ?_⟩
  by_cases hi : i = m.1
  · simpa [z, hi] using hs.le
  · simpa [z, hi] using mesh_range hk m.2.2

private theorem mesh_interval {k : ℕ} (hk : (0 : ℝ) < k) {t : ℝ} (ht : |t| ≤ 1) :
    ∃ j : Fin (k + 1), |t - (2 * (j.val : ℝ) / k - 1)| ≤ 2 / k := by
  obtain ⟨hl, hu⟩ := abs_le.mp ht
  let a := (t + 1) * (k : ℝ) / 2
  have ha₀ : 0 ≤ a := div_nonneg (mul_nonneg (by linarith) hk.le) (by norm_num)
  have ha₁ : a ≤ k := (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2 <| by
    nlinarith [mul_le_mul_of_nonneg_right (show t + 1 ≤ 2 by linarith) hk.le]
  let j : Fin (k + 1) := ⟨⌊a⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le ha₁)⟩
  refine ⟨j, ?_⟩
  have h₀ : (j.val : ℝ) ≤ a := Nat.floor_le ha₀
  have h₁ : a < (j.val : ℝ) + 1 := Nat.lt_floor_add_one a
  have h₀' : 2 * (j.val : ℝ) / k ≤ t + 1 :=
    (div_le_iff₀ hk).2 (by dsimp [a] at h₀; linarith)
  have h₁' : t + 1 - 2 * (j.val : ℝ) / k ≤ 2 / k := by
    apply (le_div_iff₀ hk).2
    rw [sub_mul, div_mul_cancel₀ _ hk.ne']
    dsimp [a] at h₁
    linarith
  rw [abs_of_nonneg (by linarith : 0 ≤ t - (2 * (j.val : ℝ) / k - 1))]
  linarith

private theorem mesh_approx {k : ℕ} (hk : 0 < k) (z : SquareBoundary) :
    ∃ m : SideMesh k, dist z (meshPoint hk m) ≤ 2 / k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨i, hi⟩ := exists_unit_coordinate z
  let l : Fin 2 := if i = 0 then 1 else 0
  have hl (a : Fin 2) (ha : a ≠ i) : a = l := by
    revert ha
    fin_cases i <;> fin_cases a <;> decide
  have hz : |z.val l| ≤ 1 := by
    simpa only [Real.norm_eq_abs, z.property] using norm_le_pi_norm z.val l
  obtain ⟨j, hj⟩ := mesh_interval hk' hz
  let b := decide (z.val i = 1)
  have hb : (if b then (1 : ℝ) else -1) = z.val i := by
    rcases lt_or_ge (z.val i) 0 with h | h
    · rw [abs_of_neg h] at hi
      have he : z.val i = -1 := by linarith
      norm_num [b, he]
    · rw [abs_of_nonneg h] at hi
      simp [b, hi]
  refine ⟨⟨i, b, j⟩, ?_⟩
  change dist z.val (meshPoint hk (i, b, j)).val ≤ 2 / k
  apply (dist_pi_le_iff (by positivity)).2
  intro a
  by_cases ha : a = i
  · subst a
    simpa [meshPoint, hb] using (show (0 : ℝ) ≤ 2 / k by positivity)
  · rw [Real.dist_eq]
    have he : (meshPoint hk (i, b, j)).val a = 2 * (j.val : ℝ) / k - 1 := by
      simp [meshPoint, ha]
    rwa [he, hl a ha]

private noncomputable def antipode {n : ℕ} (p : Sph n) : Sph n :=
  ⟨-(p : Amb n), mem_sphere_zero_iff_norm.mpr (by
    rw [norm_neg]
    exact mem_sphere_zero_iff_norm.mp p.property)⟩

private theorem exists_uniform_pole (n : ℕ) (hn : 3 ≤ n) (A : NNReal) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ f : SquareBoundary → Sph n, LipschitzWith A f →
      ∃ p : Sph n, ∀ z, δ ≤ ‖(p : Amb n) + f z‖ := by
  obtain ⟨c, hc, hpack⟩ := Bg.SpherePacking.proof n hn
  let K : ℝ := 4 * ((A : ℝ) + 1)
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨k, hk⟩ := exists_nat_gt (max K (8 * K ^ 2 / c))
  have hKk : K < (k : ℝ) := (le_max_left _ _).trans_lt hk
  have hk₀ : (0 : ℝ) < k := hK.trans hKk
  have hk' : 0 < k := by exact_mod_cast hk₀
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast hk'
  let r := K / (k : ℝ)
  have hr : 0 < r := div_pos hK hk₀
  have hr₁ : r ≤ 1 := (div_le_iff₀ hk₀).2 (by simpa using hKk.le)
  let e := Fintype.equivFin (SideMesh k)
  have hcard : Fintype.card (SideMesh k) = 4 * (k + 1) := by norm_num [SideMesh, ← Nat.mul_assoc]
  have hs : (Fintype.card (SideMesh k) : ℝ) * r ^ 2 < c := calc
    _ ≤ (8 * (k : ℝ)) * r ^ 2 := by
      rw [hcard, Nat.cast_mul, Nat.cast_add]
      exact mul_le_mul_of_nonneg_right (by norm_num; linarith) (sq_nonneg _)
    _ = 8 * K ^ 2 / k := by dsimp [r]; field_simp
    _ < c := (div_lt_iff₀ hk₀).2 (by
      have hkc := (div_lt_iff₀ hc).1 ((le_max_right K _).trans_lt hk)
      simpa only [mul_comm] using hkc)
  refine ⟨r / 2, by positivity, by linarith, fun f hf => ?_⟩
  let center := fun i => antipode (f (meshPoint hk' (e.symm i)))
  obtain ⟨p, hp⟩ := hpack _ r hr hr₁ hs center
  refine ⟨p, fun z => ?_⟩
  obtain ⟨m, hm⟩ := mesh_approx hk' z
  have hp' : r < dist p (antipode (f (meshPoint hk' m))) := by
    simpa only [center, Equiv.symm_apply_apply] using hp (e m)
  have hnear : dist (antipode (f z)) (antipode (f (meshPoint hk' m))) ≤ r / 2 := calc
    _ = dist (f z) (f (meshPoint hk' m)) := by
      change dist (-(f z : Amb n)) (-(f (meshPoint hk' m) : Amb n)) = _
      rw [dist_neg_neg]
      rfl
    _ ≤ (A : ℝ) * (2 / k) :=
      (hf.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left hm A.coe_nonneg)
    _ ≤ r / 2 := by dsimp [r, K]; field_simp; linarith
  have hdist := dist_triangle p (antipode (f z)) (antipode (f (meshPoint hk' m)))
  have h : r / 2 ≤ dist p (antipode (f z)) := by linarith
  change r / 2 ≤ dist (p : Amb n) (-(f z : Amb n)) at h
  simpa only [dist_eq_norm, sub_neg_eq_add] using h

/-- On rays with unit directions, rescaling the difference of directions by the
first radius costs at most twice the difference of the scaled points. -/
private theorem scaled_direction_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    r * ‖a - b‖ ≤ 2 * ‖r • a - s • b‖ := by
  have hsplit : r • (a - b) = (r • a - s • b) + (s - r) • b := by
    rw [smul_sub, sub_smul]
    abel
  have hdiff : |s - r| ≤ ‖r • a - s • b‖ := calc
    _ = |r - s| := abs_sub_comm s r
    _ ≤ _ := by
      simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, abs_of_nonneg hs,
        ha, hb, mul_one] using abs_norm_sub_norm_le (r • a) (s • b)
  calc
    r * ‖a - b‖ = ‖r • (a - b)‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]
    _ ≤ ‖r • a - s • b‖ + ‖(s - r) • b‖ := by rw [hsplit]; exact norm_add_le _ _
    _ ≤ _ := by rw [norm_smul, Real.norm_eq_abs, hb, mul_one]; linarith

private noncomputable def ray (x : SquarePlane) : SquareBoundary :=
  if hx : x = 0 then ⟨fun _ => 1, norm_eq_of_side _ 0 (abs_one) (fun _ => abs_one.le)⟩
  else ⟨NormedSpace.normalize x, NormedSpace.norm_normalize hx⟩

private theorem norm_smul_ray (x : SquarePlane) : ‖x‖ • (ray x).val = x := by
  by_cases hx : x = 0
  · subst x
    simp
  · simp [ray, hx]

private theorem ray_boundary (z : SquareBoundary) : ray z.val = z := by
  have hz : z.val ≠ 0 := by
    intro h
    simpa [h] using z.property
  apply Subtype.ext
  simpa [ray, hz] using NormedSpace.normalize_eq_self_of_norm_eq_one z.property

private noncomputable def cone {n : ℕ} (p : Sph n) (f : SquareBoundary → Sph n)
    (x : SquarePlane) : Amb n :=
  (p : Amb n) + ‖x‖ • ((f (ray x) : Amb n) - p)

private theorem cone_sub_le {n : ℕ} {A : NNReal} {f : SquareBoundary → Sph n}
    (hf : LipschitzWith A f) (p : Sph n) (x y : SquarePlane) :
    ‖cone p f x - cone p f y‖ ≤ (2 * (A : ℝ) + 2) * ‖x - y‖ := by
  let a : Amb n := f (ray x)
  let b : Amb n := f (ray y)
  have hrad := scaled_direction_le (ray x).property (ray y).property
    (norm_nonneg x) (norm_nonneg y)
  rw [norm_smul_ray, norm_smul_ray] at hrad
  have hab : ‖a - b‖ ≤ (A : ℝ) * ‖(ray x).val - (ray y).val‖ := by
    simpa only [Subtype.dist_eq, dist_eq_norm] using hf.dist_le_mul (ray x) (ray y)
  have h₁ : ‖x‖ * ‖a - b‖ ≤ (A : ℝ) * (2 * ‖x - y‖) := calc
    _ ≤ ‖x‖ * ((A : ℝ) * ‖(ray x).val - (ray y).val‖) :=
      mul_le_mul_of_nonneg_left hab (norm_nonneg _)
    _ = (A : ℝ) * (‖x‖ * ‖(ray x).val - (ray y).val‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hrad A.coe_nonneg
  have hbp : ‖b - (p : Amb n)‖ ≤ 2 := by
    have hb : ‖b‖ = 1 := mem_sphere_zero_iff_norm.mp (f (ray y)).property
    calc
      _ ≤ ‖b‖ + ‖(p : Amb n)‖ := norm_sub_le _ _
      _ = 2 := by norm_num [hb, mem_sphere_zero_iff_norm.mp p.property]
  have h₂ : |‖x‖ - ‖y‖| * ‖b - (p : Amb n)‖ ≤ ‖x - y‖ * 2 :=
    mul_le_mul (abs_norm_sub_norm_le x y) hbp (norm_nonneg _) (norm_nonneg _)
  have hsplit : cone p f x - cone p f y =
      ‖x‖ • (a - b) + (‖x‖ - ‖y‖) • (b - (p : Amb n)) := by
    change (p : Amb n) + ‖x‖ • (a - p) - ((p : Amb n) + ‖y‖ • (b - p)) = _
    simp only [sub_smul, smul_sub]
    abel
  calc
    _ ≤ ‖‖x‖ • (a - b)‖ + ‖(‖x‖ - ‖y‖) • (b - (p : Amb n))‖ := by
      rw [hsplit]
      exact norm_add_le _ _
    _ ≤ _ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x),
        norm_smul, Real.norm_eq_abs]
      linarith only [h₁, h₂]

private theorem segment_norm_lower {n : ℕ} (p a : Sph n) {δ t : ℝ}
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hp : δ ≤ ‖(p : Amb n) + a‖) (ht : 0 ≤ t) (ht₁ : t ≤ 1) :
    δ / 2 ≤ ‖(1 - t) • (p : Amb n) + t • (a : Amb n)‖ := by
  have hp' := mem_sphere_zero_iff_norm.mp p.property
  have ha := mem_sphere_zero_iff_norm.mp a.property
  have hnorm : ‖(1 - t) • (p : Amb n) + t • (a : Amb n)‖ ^ 2 =
      (1 - 2 * t) ^ 2 + t * (1 - t) * ‖(p : Amb n) + a‖ ^ 2 := by
    rw [norm_add_sq_real, norm_add_sq_real (p : Amb n), real_inner_smul_left,
      real_inner_smul_right, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr ht₁), abs_of_nonneg ht, hp', ha]
    ring
  apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
  rw [hnorm]
  have hsq := (sq_le_sq₀ hδ.le (norm_nonneg _)).2 hp
  have hδsq : δ ^ 2 ≤ 1 := by simpa only [one_pow] using (sq_le_sq₀ hδ.le zero_le_one).2 hδ₁
  have ht' : 0 ≤ t * (1 - t) := mul_nonneg ht (sub_nonneg.mpr ht₁)
  calc
    (δ / 2) ^ 2 ≤ (1 - 2 * t) ^ 2 + t * (1 - t) * δ ^ 2 := by
      nlinarith only [mul_nonneg (sq_nonneg (1 - 2 * t)) (show 0 ≤ 1 - δ ^ 2 / 4 by linarith)]
    _ ≤ _ := add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hsq ht')

private theorem cone_norm_lower {n : ℕ} {f : SquareBoundary → Sph n} (p : Sph n)
    {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hp : ∀ z, δ ≤ ‖(p : Amb n) + f z‖)
    (x : SquarePlane) (hx : ‖x‖ ≤ 1) : δ / 2 ≤ ‖cone p f x‖ := by
  have heq : cone p f x = (1 - ‖x‖) • (p : Amb n) + ‖x‖ • (f (ray x) : Amb n) := by
    rw [cone, sub_smul, one_smul, smul_sub]
    abel
  rw [heq]
  exact segment_norm_lower p (f (ray x)) hδ hδ₁ (hp (ray x)) (norm_nonneg x) hx

private theorem normalize_sub_le {n : ℕ} {a b : Amb n} {η : ℝ}
    (hη : 0 < η) (ha : η ≤ ‖a‖) (hb : η ≤ ‖b‖) :
    ‖NormedSpace.normalize a - NormedSpace.normalize b‖ ≤ (2 / η) * ‖a - b‖ := by
  have ha₀ : a ≠ 0 := by
    intro h
    simp [h] at ha
    exact (not_le_of_gt hη) ha
  have hb₀ : b ≠ 0 := by
    intro h
    simp [h] at hb
    exact (not_le_of_gt hη) hb
  have h := scaled_direction_le (NormedSpace.norm_normalize ha₀)
    (NormedSpace.norm_normalize hb₀) (norm_nonneg a) (norm_nonneg b)
  rw [NormedSpace.norm_smul_normalize, NormedSpace.norm_smul_normalize] at h
  calc
    _ ≤ (2 * ‖a - b‖) / η := (le_div_iff₀ hη).2 (by
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans h)
    _ = _ := by ring

end LocSquareFill

open LocSquareFill in
theorem LocSquareFill.proof : LocSquareFill.Stmt := by
  classical
  intro n hn A
  obtain ⟨δ, hδ, hδ₁, hpole⟩ := exists_uniform_pole n hn A
  let C : NNReal := ⟨(2 / (δ / 2)) * (2 * (A : ℝ) + 2), by positivity⟩
  refine ⟨C, fun f hf => ?_⟩
  obtain ⟨p, hp⟩ := hpole f hf
  have hη : 0 < δ / 2 := by positivity
  have hlower (x : SquarePlane) (hx : x ∈ closedBall (0 : SquarePlane) 1) :
      δ / 2 ≤ ‖cone p f x‖ :=
    cone_norm_lower p hδ hδ₁ hp x (by simpa only [mem_closedBall, dist_zero_right] using hx)
  have hne (x : SquarePlane) (hx : x ∈ closedBall (0 : SquarePlane) 1) :
      cone p f x ≠ 0 := by
    intro he
    have hh := hlower x hx
    rw [he, norm_zero] at hh
    exact (not_le_of_gt hη) hh
  let g (x : SquarePlane) : Sph n :=
    if hx : x ∈ closedBall (0 : SquarePlane) 1 then
      ⟨NormedSpace.normalize (cone p f x),
        mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize (hne x hx))⟩
    else p
  have hg (x : SquarePlane) (hx : x ∈ closedBall (0 : SquarePlane) 1) :
      (g x : Amb n) = NormedSpace.normalize (cone p f x) := by
    have hx' : ‖x‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hx
    simp [g, hx']
  refine ⟨g, LipschitzOnWith.of_dist_le_mul (fun x hx y hy => ?_), fun z => ?_⟩
  · rw [Subtype.dist_eq, dist_eq_norm, hg x hx, hg y hy]
    calc
      _ ≤ (2 / (δ / 2)) * ‖cone p f x - cone p f y‖ :=
        normalize_sub_le hη (hlower x hx) (hlower y hy)
      _ ≤ (2 / (δ / 2)) * ((2 * (A : ℝ) + 2) * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left (cone_sub_le hf p x y) (by positivity)
      _ = _ := by
        change (2 / (δ / 2)) * ((2 * (A : ℝ) + 2) * ‖x - y‖) =
          ((2 / (δ / 2)) * (2 * (A : ℝ) + 2)) * ‖x - y‖
        exact (mul_assoc _ _ _).symm
  · have hz : z.val ∈ closedBall (0 : SquarePlane) 1 := by
      simp only [mem_closedBall, dist_zero_right, z.property, le_refl]
    have he : cone p f z.val = (f z : Amb n) := by
      rw [cone, z.property, ray_boundary, one_smul]
      abel
    apply Subtype.ext
    rw [hg z.val hz, he]
    exact NormedSpace.normalize_eq_self_of_norm_eq_one (mem_sphere_zero_iff_norm.mp (f z).property)

end SigmaModel
