module

public import SigmaModel.Statements.Obs.Energy
import SigmaModel.Proofs.Obs.TorusStep.Grid
import SigmaModel.Proofs.Obs.Grid.IndexSpread

/-!
# ParentSpread (L1244-L1247)

Use a shortest displacement on the fine torus and walk along the two coarse axes. Every bond
base on the walk is in the coordinate rectangle of the two lifted parents.
-/

public section

open scoped Matrix

namespace SigmaModel

open ObsTorus

private theorem axis_bound {E : Type} [SeminormedAddCommGroup E] (F : ℤ → E) (m : ℤ) (t : ℝ)
    (h : ∀ i, min 0 m ≤ i → i < max 0 m → ‖F i - F (i + 1)‖ ≤ t) :
    ‖F 0 - F m‖ ≤ (m.natAbs : ℝ) * t := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have hold := ih (fun i h0 h1 => h i (by omega) (by omega))
    have hnew := h (k : ℤ) (by omega) (by omega)
    have he : ((↑k + 1 : ℤ).natAbs : ℝ) = ((k : ℤ).natAbs : ℝ) + 1 := by
      have : (↑k + 1 : ℤ).natAbs = (k : ℤ).natAbs + 1 := by omega
      exact_mod_cast this
    rw [he, add_mul, one_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (F k) _).trans (add_le_add hold hnew)
  | pred k ih =>
    have hold := ih (fun i h0 h1 => h i (by omega) (by omega))
    have he' : -(k : ℤ) - 1 + 1 = -(k : ℤ) := by omega
    have hnew := h (-(k : ℤ) - 1) (by omega) (by omega)
    rw [he', norm_sub_rev] at hnew
    have he : ((-↑k - 1 : ℤ).natAbs : ℝ) = ((-(k : ℤ)).natAbs : ℝ) + 1 := by
      have : (-↑k - 1 : ℤ).natAbs = (-(k : ℤ)).natAbs + 1 := by omega
      exact_mod_cast this
    rw [he, add_mul, one_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (F (-↑k)) _).trans (add_le_add hold hnew)

private theorem rectangle_walk {E : Type} [SeminormedAddCommGroup E]
    (F : Lattice → E) (a b : Lattice) (t : ℝ)
    (h : ∀ z i, (∀ j, |(z - a) j| ≤ |(b - a) j|) → ‖F z - F (z + unitStep i)‖ ≤ t) :
    ‖F a - F b‖ ≤ (stepNorm (b - a) : ℝ) * t := by
  let d := b - a
  let F₀ (k : ℤ) := F (a + ![k, 0])
  let F₁ (k : ℤ) := F (a + ![d 0, k])
  have walk (i : Fin 2) (v : ℤ → Lattice)
      (hv : ∀ k, v (k + 1) = v k + unitStep i)
      (hb : ∀ k, min 0 (d i) ≤ k → k < max 0 (d i) → ∀ j, |v k j| ≤ |d j|) :
      ‖F (a + v 0) - F (a + v (d i))‖ ≤ ((d i).natAbs : ℝ) * t := by
    refine axis_bound (fun k => F (a + v k)) (d i) t ?_
    intro k h₀ h₁
    rw [hv, ← add_assoc]
    exact h _ _ (by simpa [d] using hb k h₀ h₁)
  have hw₀ : ‖F₀ 0 - F₀ (d 0)‖ ≤ ((d 0).natAbs : ℝ) * t := by
    refine walk 0 (fun k => ![k, 0]) ?_ ?_
    · intro k
      ext j
      fin_cases j <;> simp [unitStep]
    · intro k hk hl j
      fin_cases j
      · change |k| ≤ |d 0|
        rw [abs_le]
        by_cases hd : 0 ≤ d 0
        · rw [abs_of_nonneg hd]; constructor <;> omega
        · rw [abs_of_nonpos (by omega : d 0 ≤ 0)]; constructor <;> omega
      · exact abs_nonneg _
  have hw₁ : ‖F₁ 0 - F₁ (d 1)‖ ≤ ((d 1).natAbs : ℝ) * t := by
    refine walk 1 (fun k => ![d 0, k]) ?_ ?_
    · intro k
      ext j
      fin_cases j <;> simp [unitStep]
    · intro k hk hl j
      fin_cases j
      · rfl
      · change |k| ≤ |d 1|
        rw [abs_le]
        by_cases hd : 0 ≤ d 1
        · rw [abs_of_nonneg hd]; constructor <;> omega
        · rw [abs_of_nonpos (by omega : d 1 ≤ 0)]; constructor <;> omega
  have he₀ : a + ![(0 : ℤ), 0] = a := by ext j; fin_cases j <;> simp
  have he₁ : a + ![d 0, d 1] = b := by
    ext j
    fin_cases j <;> simp [d]
  change ‖F a - F b‖ ≤ (stepNorm d : ℝ) * t
  rw [stepNorm, Nat.cast_add, add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (F₁ 0) _).trans
    (add_le_add (by simpa only [F₀, F₁, he₀] using hw₀)
      (by simpa only [F₁, he₁] using hw₁))

private theorem blockOf_project {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    {g : StepGrid} {T : Periods G} {T' : Periods G'} (hg : g.IsLawful)
    (hT : Periods.IsCoarse g T T') (x : Lattice) :
    T.blockOf g T' (T.proj x) = T'.proj (g.index x) := by
  have hp : T.proj (T.lift (T.proj x) - x) = 0 := by rw [map_sub, T.proj_lift, sub_self]
  obtain ⟨Y, hY, he⟩ := (hT _).mp hp
  change T'.proj (g.index (T.lift (T.proj x))) = _
  rw [show T.lift (T.proj x) = x + g.mat *ᵥ Y by rw [← he]; abel,
    hg.index_add, map_add, hY, add_zero]

theorem ParentSpread.proof : ParentSpread.Stmt := by
  intro g G G' _ _ T T' n V x y r t hg hT hxy hchord
  obtain ⟨w, hw, hw'⟩ := exists_shortest T x y
  let u := T.lift x
  let v := u + w
  let a := g.index u
  let b := g.index v
  have hu : T.proj u = x := T.proj_lift _
  have hv : T.proj v = y := by dsimp [v]; rw [map_add, hu, hw]; abel
  have hd : euclNorm (u - v) ≤ r := by
    rw [show u - v = -w by dsimp [v]; abel, euclNorm_neg, hw']
    exact hxy
  have hr : 0 ≤ r := (euclNorm_nonneg _).trans hd
  have ha : euclNorm (u - g.mat *ᵥ a) ≤ 2 * g.side := by
    linarith [base_displacement hg u a, (IndexSpread.proof g hg u u).2.1]
  have hb : euclNorm (v - g.mat *ᵥ b) ≤ 2 * g.side := by
    linarith [base_displacement hg v b, (IndexSpread.proof g hg v v).2.1]
  have hnear (z : Lattice) (hz : ∀ i, |(z - a) i| ≤ |(b - a) i|) :
      T.dist x (T.blockBase g T' (T'.proj z)) ≤ 2 * r + 8 * g.side := by
    change T.dist x (T.siteOf g T' (T'.proj z) 0) ≤ _
    rw [base_project hT, ← hu]
    have hsegment : euclNorm (g.mat *ᵥ (z - a)) ≤ euclNorm (g.mat *ᵥ (b - a)) := by
      rw [norm_mat hg, norm_mat hg]
      exact mul_le_mul_of_nonneg_left (euclNorm_mono hz) (Nat.cast_nonneg _)
    simp only [Matrix.mulVec_sub] at hsegment
    have htri (A B C : Lattice) :
        euclNorm (A - C) ≤ euclNorm (A - B) + euclNorm (C - B) := by
      have he : A - C = (A - B) + -(C - B) := by abel
      rw [he]
      simpa only [euclNorm_neg] using euclNorm_add_le (A - B) (-(C - B))
    have hend := htri (g.mat *ᵥ b) u (g.mat *ᵥ a)
    have hmid := htri (g.mat *ᵥ b) v u
    rw [← neg_sub u (g.mat *ᵥ a), euclNorm_neg] at hend
    rw [← neg_sub v (g.mat *ᵥ b), euclNorm_neg] at hmid
    exact (dist_sub_le T _ _).trans (by linarith [htri u (g.mat *ᵥ a) (g.mat *ᵥ z)])
  have ht : 0 ≤ t := (norm_nonneg _).trans (hchord (T'.proj a, 0)
    (hnear a (by intro i; simp)))
  let F (z : Lattice) : Amb n := (V (T'.proj z) : Amb n)
  have hwalk := rectangle_walk F a b t (fun z i hz => by
    have h := hchord (T'.proj z, i) (hnear z hz)
    simpa [F, map_add, Periods.diff, Periods.tip, Periods.step, norm_sub_rev] using h)
  rw [← hu, ← hv, blockOf_project hg hT, blockOf_project hg hT]
  change ‖F a - F b‖ ≤ _
  refine hwalk.trans (mul_le_mul_of_nonneg_right ?_ ht)
  have hside : (0 : ℝ) < g.side := by exact_mod_cast hg.side_pos
  have hlen := (IndexSpread.proof g hg v u).1
  have hdist : euclNorm (v - u) ≤ r := by rw [← neg_sub u v, euclNorm_neg]; exact hd
  have hh := div_le_div_of_nonneg_right hdist hside.le
  linarith

end SigmaModel
