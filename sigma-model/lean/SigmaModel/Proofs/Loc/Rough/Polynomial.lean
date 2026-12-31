module

public import SigmaModel.Defs.Obs.Class
import SigmaModel.Proofs.Loc.SiteSums.PolyGeometry

/-! The masked polynomial bound for `LocRoughMoment` (L2789–L2797).
The displacement weight estimate follows this project's
`SigmaModel/Proofs/Loc/SiteSums/PolyMagnitude.lean`. -/

public section

namespace SigmaModel.LocRough

open Classical LocSiteSums

private noncomputable def displacementProduct {k : ℕ}
    (r : Fin k → Site 0 0 × Site 0 0) : ℝ :=
  ∏ j, (1 + √(sqNorm (r j).1)) * (1 + √(sqNorm (r j).2))

private theorem one_le_displacementProduct {k : ℕ} (r : Fin k → Site 0 0 × Site 0 0) :
    1 ≤ displacementProduct r := by
  unfold displacementProduct
  have h (i : Fin k) : 1 ≤ (1 + √(sqNorm (r i).1)) * (1 + √(sqNorm (r i).2)) :=
    one_le_mul_of_one_le_of_one_le (by linarith [Real.sqrt_nonneg (sqNorm (r i).1)])
      (by linarith [Real.sqrt_nonneg (sqNorm (r i).2)])
  simpa only [Finset.prod_const_one] using
    Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ => 1) (fun _ _ => zero_le_one)
      (fun i _ => h i)

private theorem displacementProduct_cubed_le {k : ℕ} (r : Fin k → Site 0 0 × Site 0 0)
    {σ : ℝ} (hσ : 0 ≤ σ) :
    displacementProduct r ^ 3 ≤ ∏ j, polyWeight σ (r j).1 * polyWeight σ (r j).2 := by
  rw [displacementProduct, ← Finset.prod_pow]
  refine Finset.prod_le_prod₀ (fun j _ => by positivity) (fun j _ => ?_)
  rw [mul_pow]
  have h (v : Site 0 0) : (1 + √(sqNorm v)) ^ 3 ≤ polyWeight σ v := by
    exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))
  exact mul_le_mul (h _) (h _) (by positivity)
    ((by positivity : 0 ≤ (1 + √(sqNorm (r j).1)) ^ 3).trans (h _))

private theorem int_chord_le {E : Type*} [NormedAddCommGroup E] (f : ℤ → E)
    (a : ℤ) {u : ℝ}
    (h : ∀ k ∈ Finset.Ico (min 0 a) (max 0 a), ‖f (k + 1) - f k‖ ≤ u) :
    ‖f a - f 0‖ ≤ (a.natAbs : ℝ) * u := by
  let l := min 0 a
  let r := max 0 a
  let m := (r - l).toNat
  have hml : l + (m : ℤ) = r := by
    dsimp [m, l, r]
    omega
  have hm : m = a.natAbs := by
    dsimp [m, l, r]
    omega
  have hsum := dist_le_range_sum_dist (fun k : ℕ => f (l + (k : ℤ))) m
  have hb : dist (f l) (f r) ≤ (m : ℝ) * u := by
    simp only [Nat.cast_zero, add_zero, hml] at hsum
    refine hsum.trans ?_
    calc
      _ ≤ ∑ _ ∈ Finset.range m, u := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk' : (k : ℤ) < (m : ℤ) := by exact_mod_cast Finset.mem_range.mp hk
        rw [Nat.cast_succ, ← add_assoc, dist_comm, dist_eq_norm]
        exact h _ (Finset.mem_Ico.mpr ⟨by change l ≤ l + (k : ℤ); omega,
          by change l + (k : ℤ) < r; omega⟩)
      _ = _ := by simp
  rw [hm] at hb
  by_cases ha : 0 ≤ a
  · simpa only [l, r, min_eq_left ha, max_eq_right ha, dist_comm (f 0),
      dist_eq_norm] using hb
  · have ha' := le_of_not_ge ha
    simpa only [l, r, min_eq_right ha', max_eq_left ha', dist_eq_norm] using hb


private theorem path_chord_le {n : ℕ} (q : Config (Site 0 0) n) (o d : Site 0 0)
    {u : ℝ} (h : IsShort u (pathBonds o d) q) :
    ‖(q (o + d) : Amb n) - q o‖ ≤ (stepNorm (toLattice d) : ℝ) * u := by
  obtain ⟨a, b⟩ := d
  let fv (k : ℤ) : Amb n := q (o + ((0, k) : Site 0 0))
  let fh (k : ℤ) : Amb n := q (o + ((k, b) : Site 0 0))
  have hv := int_chord_le fv (coordInt b) (u := u) (by
    intro k hk
    have he : (o + ((0, k) : Site 0 0), (1 : Fin 2)) ∈ pathBonds o (a, b) :=
      Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(0, k), Finset.mem_product.mpr ⟨by simp, hk⟩, rfl⟩)
    have hh := h _ he
    dsimp [fv]
    have hs : o + ((0, k) : Site 0 0) + step 0 0 1 =
        o + ((0, (k + 1 : ℤ)) : Site 0 0) := by
      change (o + ((0, k) : Site 0 0)) + ((0, 1) : Site 0 0) = _
      rw [add_assoc]
      rfl
    rwa [bondDiff, Bond.tip, hs] at hh)
  have hh := int_chord_le fh (coordInt a) (u := u) (by
    intro k hk
    have he : (o + ((k, b) : Site 0 0), (0 : Fin 2)) ∈ pathBonds o (a, b) :=
      Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨(k, coordInt b), Finset.mem_product.mpr ⟨hk, by simp⟩, rfl⟩)
    have hh := h _ he
    dsimp [fh]
    have hs : (o + ((k, b) : Site 0 0)) + step 0 0 0 =
        o + (((k + 1 : ℤ), b) : Site 0 0) := by
      change (o + ((k, b) : Site 0 0)) + ((1, 0) : Site 0 0) = _
      rw [add_assoc]
      congr 1
      exact Prod.ext rfl (add_zero b)
    rwa [bondDiff, Bond.tip, hs] at hh)
  have htri : ‖fh (coordInt a) - fv 0‖ ≤ ‖fh (coordInt a) - fv (coordInt b)‖ +
      ‖fv (coordInt b) - fv 0‖ := by
    have h := dist_triangle (fh (coordInt a)) (fv (coordInt b)) (fv 0)
    simpa only [dist_eq_norm] using h
  have hv' : fv 0 = q o := by
    change (q (o + (0 : Site 0 0)) : Amb n) = q o
    rw [add_zero]
  have hmid : fh 0 = fv (coordInt b) := rfl
  change ‖fh (coordInt a) - (q o : Amb n)‖ ≤
    (((coordInt a).natAbs + (coordInt b).natAbs : ℕ) : ℝ) * u
  rw [← hv', Nat.cast_add, add_mul]
  rw [hmid] at hh
  exact htri.trans (add_le_add hh hv)


private theorem tangent_le_chord {n : ℕ} (q : Config (Site 0 0) n) (o x : Site 0 0) :
    ‖tangAt q o x‖ ≤ ‖(q x : Amb n) - q o‖ := by
  unfold tangAt tang
  let a := inner ℝ (q o : Amb n) (q x : Amb n)
  have hab : inner ℝ (q x : Amb n) (q o : Amb n) = a := real_inner_comm _ _
  have h₁ : ‖(q x : Amb n) - a • (q o : Amb n)‖ ^ 2 = 1 - a ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, hab,
      norm_smul, Real.norm_eq_abs]
    simp only [norm_eq_of_mem_sphere, mul_one, one_pow, sq_abs]
    ring
  have h₂ : ‖(q x : Amb n) - q o‖ ^ 2 = 2 - 2 * a := by
    rw [norm_sub_sq_real, hab]
    simp
    ring
  change ‖(q x : Amb n) - a • (q o : Amb n)‖ ≤ _
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by
    simp only [← pow_two, h₁, h₂]
    nlinarith [sq_nonneg (a - 1)])

private theorem stepNorm_sqMap (g : Bool × Bool × Bool) (v : Site 0 0) :
    stepNorm (toLattice (sqMap g v)) = stepNorm (toLattice v) := by
  have hn (x : ZMod 0) : Int.natAbs (-x) = Int.natAbs x := Int.natAbs_neg (x : ℤ)
  obtain ⟨a, b, c⟩ := g
  cases a <;> cases b <;> cases c <;>
    simp [sqMap, stepNorm, toLattice, coordInt, hn, Nat.add_comm]

private theorem stepNorm_le_sqrt (v : Site 0 0) :
    (stepNorm (toLattice v) : ℝ) ≤ 2 * (1 + √(sqNorm v)) := by
  have he : sqNorm v = (coordInt v.1 : ℝ) ^ 2 + (coordInt v.2 : ℝ) ^ 2 := rfl
  have h₁ : |(coordInt v.1 : ℝ)| ≤ √(sqNorm v) := by
    rw [he]
    exact Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have h₂ : |(coordInt v.2 : ℝ)| ≤ √(sqNorm v) := by
    rw [he, add_comm]
    exact Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have he' : (stepNorm (toLattice v) : ℝ) =
      |(coordInt v.1 : ℝ)| + |(coordInt v.2 : ℝ)| := by
    change (((coordInt v.1).natAbs + (coordInt v.2).natAbs : ℕ) : ℝ) = _
    simp
  rw [he']
  linarith


private theorem tangent_path_bound {n : ℕ} (q : Config (Site 0 0) n) (o d : Site 0 0)
    {u : ℝ} (h : IsShort u (pathBonds o d) q) :
    ‖tangAt q o (o + d)‖ ≤ (stepNorm (toLattice d) : ℝ) * u :=
  (tangent_le_chord q o (o + d)).trans (path_chord_le q o d h)

private theorem unitSquare_short {n k : ℕ} (q : Config (Site 0 0) n)
    (sym : Finset (Bool × Bool × Bool)) (o : Site 0 0) (r : Fin k → Site 0 0 × Site 0 0)
    {u : ℝ} (h : IsShort u (polyGraphOn sym r o) q) :
    unitSquare q o ≤ u ^ 2 := by
  have hpath (j : Fin 2) :
      IsShort u (pathBonds o (step 0 0 j)) q ∧ IsShort u (pathBonds o (-step 0 0 j)) q := by
    constructor <;> intro e he <;> apply h e <;> apply Finset.mem_union_right _ <;>
      apply Finset.mem_biUnion.mpr <;> refine ⟨j, Finset.mem_univ _, ?_⟩
    · exact Finset.mem_union_left _ he
    · exact Finset.mem_union_right _ he
  have hs (j : Fin 2) :
      stepNorm (toLattice (step 0 0 j)) = 1 ∧ stepNorm (toLattice (-step 0 0 j)) = 1 := by
    fin_cases j <;> decide
  unfold unitSquare
  apply (div_le_iff₀ (by norm_num)).mpr
  calc
    _ ≤ ∑ _ : Fin 2, (u ^ 2 + u ^ 2) := Finset.sum_le_sum fun j _ => by
      have h₁ := tangent_path_bound q o _ (hpath j).1
      have h₂ := tangent_path_bound q o _ (hpath j).2
      simp only [(hs j).1, (hs j).2, Nat.cast_one, one_mul, ← sub_eq_add_neg] at h₁ h₂
      exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) h₁ 2)
        (pow_le_pow_left₀ (norm_nonneg _) h₂ 2)
    _ = _ := by simp; ring

private theorem average_short {n k : ℕ} (q : Config (Site 0 0) n)
    (sym : Finset (Bool × Bool × Bool)) (o : Site 0 0) (r : Fin k → Site 0 0 × Site 0 0)
    {u : ℝ} (hu : 0 ≤ u) (h : IsShort u (polyGraphOn sym r o) q) :
    |(∑ g ∈ sym, ∏ j, inner ℝ (tangAt q o (o + sqMap g (r j).1))
      (tangAt q o (o + sqMap g (r j).2))) / sym.card| ≤
      (4 * u ^ 2) ^ k * displacementProduct r := by
  have hT {g : Bool × Bool × Bool} (hg : g ∈ sym) (j : Fin k) :
      ‖tangAt q o (o + sqMap g (r j).1)‖ ≤ 2 * (1 + √(sqNorm (r j).1)) * u ∧
      ‖tangAt q o (o + sqMap g (r j).2)‖ ≤ 2 * (1 + √(sqNorm (r j).2)) * u := by
    have stepBound (d : Site 0 0) (hd : IsShort u (pathBonds o (sqMap g d)) q) :
        ‖tangAt q o (o + sqMap g d)‖ ≤ 2 * (1 + √(sqNorm d)) * u := by
      refine (tangent_path_bound q o _ hd).trans ?_
      rw [stepNorm_sqMap]
      exact mul_le_mul_of_nonneg_right (stepNorm_le_sqrt _) hu
    have hpaths : pathBonds o (sqMap g (r j).1) ∪ pathBonds o (sqMap g (r j).2) ⊆
        polyGraphOn sym r o := fun e he => Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨g, hg, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, he⟩⟩)
    exact ⟨stepBound _ fun e he => h e (hpaths (Finset.mem_union_left _ he)),
      stepBound _ fun e he => h e (hpaths (Finset.mem_union_right _ he))⟩
  by_cases hcard : 0 < sym.card
  · rw [abs_div, abs_of_nonneg (Nat.cast_nonneg sym.card : (0 : ℝ) ≤ sym.card),
      div_le_iff₀ (by exact_mod_cast hcard)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ sym, (4 * u ^ 2) ^ k * displacementProduct r := by
        refine Finset.sum_le_sum fun g hg => ?_
        have hconst : (4 * u ^ 2) ^ k = ∏ _ : Fin k, 4 * u ^ 2 := by simp
        rw [Finset.abs_prod, displacementProduct, hconst, ← Finset.prod_mul_distrib]
        refine Finset.prod_le_prod₀ (fun j _ => abs_nonneg _) fun j _ => ?_
        refine (abs_real_inner_le_norm _ _).trans
          ((mul_le_mul (hT hg j).1 (hT hg j).2 (norm_nonneg _) (by positivity)).trans_eq ?_)
        ring
      _ = _ := by simp; ring
  · simp only [show sym.card = 0 by omega, Nat.cast_zero, div_zero, abs_zero]
    exact mul_nonneg (by positivity) (zero_le_one.trans (one_le_displacementProduct r))

private theorem polyTerm_short {n k : ℕ} (q : Config (Site 0 0) n)
    (sym : Finset (Bool × Bool × Bool)) (o : Site 0 0) (r : Fin k → Site 0 0 × Site 0 0)
    {u : ℝ} (hu : 0 ≤ u) (h : IsShort u (polyGraphOn sym r o) q) :
    |polyTermOn sym r o q| ≤ (4 * u ^ 2) ^ k *
      (displacementProduct r + if k = 1 then ∑ j, |dispInner (r j).1 (r j).2| else 0) := by
  unfold polyTermOn
  refine (abs_sub _ _).trans ((add_le_add (average_short q sym o r hu h) le_rfl).trans ?_)
  split_ifs with hk
  · subst k
    rw [abs_mul, abs_of_nonneg (show 0 ≤ unitSquare q o by unfold unitSquare; positivity),
      mul_add, pow_one]
    apply add_le_add le_rfl
    exact (mul_le_mul (Finset.abs_sum_le_sum_abs _ _) (unitSquare_short q sym o r h)
      (by unfold unitSquare; positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)).trans
        (by rw [mul_comm]; gcongr; linarith [sq_nonneg u])
  · simp


private theorem scaled_degree_le {p : ℕ × ℕ} (hp : p ∈ polyOrders)
    {b u : ℝ} (hb : 1 ≤ b) (hu : 0 ≤ u) (hu₁ : u ≤ 1) (h₄ : b * u ^ 4 ≤ 2) :
    b ^ ((p.2 : ℤ) - p.1) * (4 * u ^ 2) ^ p.2 ≤ 128 := by
  have hu₂ : u ^ 2 ≤ 1 := pow_le_one₀ hu hu₁
  have hu₄ : u ^ 4 ≤ 1 := pow_le_one₀ hu hu₁
  have hb₁ : b⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb
  have hbu : 0 ≤ b * u ^ 4 := by positivity
  simp [polyOrders] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · norm_num
    linarith only [h₄]
  · norm_num
    linarith only [hu₂]
  · norm_num
    have h := mul_le_mul h₄ hu₂ (sq_nonneg u) (by norm_num : (0 : ℝ) ≤ 2)
    linarith only [h]
  · norm_num
    linarith only [hu₄]
  · norm_num
    have h := mul_le_mul hb₁ hu₂ (sq_nonneg u) (by norm_num : (0 : ℝ) ≤ 1)
    linarith only [h]

private theorem one_le_polyWeight {σ : ℝ} (hσ : 0 ≤ σ) (d : Site 0 0) :
    1 ≤ polyWeight σ d := by
  unfold polyWeight
  refine (one_le_pow₀ (by linarith [Real.sqrt_nonneg (sqNorm d)] : 1 ≤ 1 + √(sqNorm d))).trans
    (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity)))

private theorem poly_anchor_abs_le {G : Type} [AddCommGroup G] {n : ℕ}
    (T : Periods G) (sym : Finset (Bool × Bool × Bool)) {a : PolyCoef} {σ : ℕ → ℕ → ℝ}
    {C : ℝ} (ha : CoefBound a σ C) {p : ℕ × ℕ} (hp : p ∈ polyOrders)
    (o : G) (q : Config G n) {b u : ℝ} (hb : 1 ≤ b) (hu : 0 ≤ u) (hu₁ : u ≤ 1)
    (h₄ : b * u ^ 4 ≤ 2) :
    |b ^ ((p.2 : ℤ) - p.1) * ∑' r, a p.1 p.2 r * maskedPoly T sym u o r q| ≤ 128 * C := by
  let α := σ p.1 p.2
  let W (r : Fin p.2 → Site 0 0 × Site 0 0) :=
    (∏ i, polyWeight α (r i).1 * polyWeight α (r i).2) +
      if p.2 = 1 then (∑ i, |dispInner (r i).1 (r i).2|) * polyWeight α (1, 0) ^ 2 else 0
  have hα : 0 ≤ α := (ha p hp).1.le
  have hW (r) : 0 ≤ W r := by
    unfold W polyWeight
    split_ifs <;> positivity
  have hweights (r) : displacementProduct r + (if p.2 = 1 then
      ∑ i, |dispInner (r i).1 (r i).2| else 0) ≤ W r := by
    apply add_le_add
    · have hd := one_le_displacementProduct r
      exact (show displacementProduct r ≤ displacementProduct r ^ 3 by
        simpa using pow_le_pow_right₀ hd (show 1 ≤ 3 by decide)).trans
          (displacementProduct_cubed_le r hα)
    · split_ifs <;> try rfl
      exact le_mul_of_one_le_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (one_le_pow₀ (one_le_polyWeight hα _))
  let f (r : Fin p.2 → Site 0 0 × Site 0 0) :=
    b ^ ((p.2 : ℤ) - p.1) * (a p.1 p.2 r * maskedPoly T sym u o r q)
  let w (r : Fin p.2 → Site 0 0 × Site 0 0) := |a p.1 p.2 r| * W r
  have hw : Summable w := summable_of_sum_le (fun r => mul_nonneg (abs_nonneg _) (hW r))
    (ha p hp).2
  have hf (r) : ‖f r‖ ≤ 128 * w r := by
    have hm : |maskedPoly T sym u o r q| ≤ (4 * u ^ 2) ^ p.2 * W r := by
      unfold maskedPoly
      dsimp only
      split_ifs with hs
      · exact (polyTerm_short _ _ _ _ hu hs).trans
          (mul_le_mul_of_nonneg_left (hweights r) (by positivity))
      · rw [abs_zero]
        exact mul_nonneg (by positivity) (hW r)
    have hb' : 0 ≤ b ^ ((p.2 : ℤ) - p.1) := zpow_nonneg (by positivity) _
    rw [Real.norm_eq_abs, show f r = _ from rfl, abs_mul, abs_of_nonneg hb', abs_mul]
    calc
      _ ≤ b ^ ((p.2 : ℤ) - p.1) * (|a p.1 p.2 r| * ((4 * u ^ 2) ^ p.2 * W r)) := by
        gcongr
      _ = (b ^ ((p.2 : ℤ) - p.1) * (4 * u ^ 2) ^ p.2) * w r := by dsimp [w]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (scaled_degree_le hp hb hu hu₁ h₄)
        (mul_nonneg (abs_nonneg _) (hW r))
  have hf' : Summable (fun r => ‖f r‖) :=
    (hw.mul_left 128).of_nonneg_of_le (fun _ => norm_nonneg _) hf
  rw [← tsum_mul_left]
  change |∑' r, f r| ≤ _
  calc
    _ ≤ ∑' r, ‖f r‖ := by rw [← Real.norm_eq_abs]; exact norm_tsum_le_tsum_norm hf'
    _ ≤ ∑' r, 128 * w r := hf'.tsum_le_tsum hf (hw.mul_left 128)
    _ ≤ _ := by
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (hw.tsum_le_of_sum_le (ha p hp).2) (by norm_num)

theorem poly_abs_le {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ}
    (T : Periods G) (sym : Finset (Bool × Bool × Bool)) {a : PolyCoef} {σ : ℕ → ℕ → ℝ}
    {C b u : ℝ} (ha : CoefBound a σ C) (hb : 1 ≤ b) (hu : 0 ≤ u) (hu₁ : u ≤ 1)
    (h₄ : b * u ^ 4 ≤ 2) (q : Config G n) :
    |T.polySum sym a b u q| ≤ 640 * C * Fintype.card G := by
  unfold Periods.polySum
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ polyOrders, ∑ _ : G, (128 * C) := by
      refine Finset.sum_le_sum fun p hp => ?_
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun o _ => ?_)
      exact poly_anchor_abs_le T sym ha hp o q hb hu hu₁ h₄
    _ = _ := by
      have hcard : polyOrders.card = 5 := by decide
      simp only [Finset.sum_const, hcard, Finset.card_univ, nsmul_eq_mul, Nat.cast_ofNat]
      ring

end SigmaModel.LocRough
