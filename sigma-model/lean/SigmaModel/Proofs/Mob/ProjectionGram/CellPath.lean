module

public import SigmaModel.Proofs.Mob.ProjectionGram.Product
public import SigmaModel.Proofs.Mob.ProjectionGram.Defect

/-! Cell-wise projection factors and readouts for L5324–L5333. -/

public section

open MeasureTheory Matrix
open scoped Matrix Matrix.Norms.L2Operator

namespace SigmaModel.MobProjectionGramAux

noncomputable section

variable {t w n L : ℕ} [NeZero L]

@[expose] def cellDir (k : ℕ) (a : Site t w) (q : Config (Site t w) n) : Amb n :=
  meanDir (mobCellSpins (s := L ^ k) a q) Finset.univ

@[expose] def childCorner (l : ℕ) (a : Site t w) {d : ℕ} (x : MobOffset d) : Site t w :=
  a + (((L ^ l * x.1.val : ℕ) : ZMod t), ((L ^ l * x.2.val : ℕ) : ZMod w))

@[expose] def cellScale (ρ : ℝ → ℝ) (c : ℝ) (B : ℕ → ℝ) (k : ℕ)
    (a : Site t w) (q : Config (Site t w) n) : ℝ :=
  let l := costNextLevel B k
  Real.sqrt (B k / B l) / mobDenom ρ c (B k)
    ‖mobChildDirections (s := L ^ l) (d := L ^ (k - l)) (mobCellSpins (s := L ^ k) a q)‖

@[expose] def cellDefect (r : ℕ) (ρ : ℝ → ℝ) (c : ℝ) (B : ℕ → ℝ) (k : ℕ)
    (a : Site t w) (q : Config (Site t w) n) : ℝ :=
  let l := costNextLevel B k
  powerDefect r (cellDir (L := L) k a q)
    (fun x : MobOffset (L ^ (k - l)) => cellDir (L := L) l (childCorner (L := L) l a x) q)
    (cellScale (L := L) ρ c B k a q)

@[expose] def cellProduct (ρ : ℝ → ℝ) (c : ℝ) (B : ℕ → ℝ) (k : ℕ)
    (a : Site t w) (q : Config (Site t w) n) (x : MobOffset (L ^ k)) :
    Matrix (Fin n) (Fin n) ℝ :=
  mobProjectionProduct ρ c B k (mobCellSpins a q) x

omit [NeZero L] in
theorem cellDir_cases (k : ℕ) (a : Site t w) (q : Config (Site t w) n) :
    cellDir (L := L) k a q = 0 ∨ ‖cellDir (L := L) k a q‖ = 1 := meanDir_norm_cases _ _

omit [NeZero L] in
theorem cellDir_norm (k : ℕ) (a : Site t w) (q : Config (Site t w) n) :
    ‖cellDir (L := L) k a q‖ ≤ 1 := meanDir_norm_le _ _

omit [NeZero L] in
theorem measurable_cellRead (k : ℕ) (a : Site t w) :
    Measurable (mobCellSpins (n := n) (s := L ^ k) a) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

omit [NeZero L] in
theorem measurable_cellDir (k : ℕ) (a : Site t w) :
    Measurable (cellDir (L := L) (n := n) k a) :=
  (measurable_meanDir _).comp (measurable_cellRead k a)

theorem measurable_cellScale {ρ : ℝ → ℝ} (hρ : IsMobMollifier ρ) (c : ℝ) (B : ℕ → ℝ)
    (k : ℕ) (a : Site t w) :
    Measurable (cellScale (L := L) (n := n) ρ c B k a) := by
  have hm : Continuous (mobDenom ρ c (B k)) := by
    apply LipschitzWith.continuous (K := 1)
    apply LipschitzWith.of_dist_le_mul
    intro r s
    simpa [Real.dist_eq] using denom_lipschitz hρ c (B k) r s
  have hd := (measurable_childDirections (n := n) (s := L ^ costNextLevel B k)
    (d := L ^ (k - costNextLevel B k)) (S := L ^ k)).comp (measurable_cellRead k a)
  exact measurable_const.div (hm.measurable.comp hd.norm)

theorem measurable_cellDefect {ρ : ℝ → ℝ} (hρ : IsMobMollifier ρ) (r : ℕ) (c : ℝ)
    (B : ℕ → ℝ) (k : ℕ) (a : Site t w) :
    Measurable (cellDefect (L := L) (n := n) r ρ c B k a) :=
  measurable_powerDefect (measurable_cellDir k a) (fun _ => measurable_cellDir _ _)
    (measurable_cellScale hρ c B k a)

theorem cellProduct_zero (ρ : ℝ → ℝ) (c : ℝ) (B : ℕ → ℝ) (a : Site t w)
    (q : Config (Site t w) n) (x : MobOffset (L ^ 0)) :
    cellProduct ρ c B 0 a q x = mobProjection (cellDir (L := L) 0 a q) :=
  projection_product_zero _ _ _ _ _

theorem cellProduct_child {ρ : ℝ → ℝ} {c : ℝ} {B : ℕ → ℝ} {k : ℕ} (hk : k ≠ 0)
    (a : Site t w) (q : Config (Site t w) n)
    (x : MobOffset (L ^ (k - costNextLevel B k))) (y : MobOffset (L ^ costNextLevel B k)) :
    cellProduct (L := L) ρ c B k a q (mobChild (sParent := L ^ k) x y) =
      cellScale (L := L) ρ c B k a q •
        (cellProduct (L := L) ρ c B (costNextLevel B k)
          (childCorner (L := L) (costNextLevel B k) a x) q y *
          mobProjection (cellDir (L := L) k a q)) := by
  rw [cellProduct, projection_product_child hk]
  have h : L ^ costNextLevel B k * L ^ (k - costNextLevel B k) = L ^ k := by
    rw [← pow_add, Nat.add_sub_of_le (CostAngleSpeed.next_lt hk).le]
  simp_rw [child_read h]
  rfl

theorem product_right_cellDir (ρ : ℝ → ℝ) (c : ℝ) (B : ℕ → ℝ) (k : ℕ) (a : Site t w)
    (q : Config (Site t w) n) (x : MobOffset (L ^ k)) :
    cellProduct ρ c B k a q x * mobProjection (cellDir (L := L) k a q) =
      cellProduct ρ c B k a q x := product_right_projection _ _ _ _ _ _

theorem cellProduct_norm_bound {ρ : ℝ → ℝ} {c : ℝ} {B : ℕ → ℝ} {J : ℕ}
    (hscale : ∀ k ≤ J, k ≠ 0 → ∀ a (q : Config (Site t w) n),
      0 ≤ cellScale (L := L) ρ c B k a q ∧ cellScale (L := L) ρ c B k a q ≤ 2) :
    ∀ k ≤ J, ∀ a (q : Config (Site t w) n) (x : MobOffset (L ^ k)),
      ‖cellProduct ρ c B k a q x‖ ≤ (2 : ℝ) ^ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hkJ a q x
    by_cases hk : k = 0
    · subst k
      rw [cellProduct_zero, pow_zero]
      exact projection_norm _ (cellDir_norm 0 a q)
    let l := costNextLevel B k
    have hl : l < k := CostAngleSpeed.next_lt hk
    have hs : L ^ l * L ^ (k - l) = L ^ k := by
      rw [← pow_add, Nat.add_sub_of_le hl.le]
    obtain ⟨⟨a', y⟩, rfl⟩ := (childEquiv hs).surjective x
    rw [childEquiv_apply hs, cellProduct_child hk, norm_smul,
      Real.norm_of_nonneg (hscale k hkJ hk a q).1]
    calc
      _ ≤ 2 * (‖cellProduct (L := L) ρ c B l (childCorner (L := L) l a a') q y‖ * 1) := by
        apply mul_le_mul (hscale k hkJ hk a q).2 _ (norm_nonneg _) (by norm_num)
        exact (Matrix.l2_opNorm_mul _ _).trans
          (mul_le_mul_of_nonneg_left (projection_norm _ (cellDir_norm k a q)) (norm_nonneg _))
      _ ≤ 2 * (2 : ℝ) ^ l := by rw [mul_one]; gcongr; exact ih l hl (hl.le.trans hkJ) _ _ _
      _ ≤ _ := by
        rw [mul_comm, ← pow_succ]
        exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem action_mul {A B : Matrix (Fin n) (Fin n) ℝ} {v : Amb n} :
    toEuclideanLin (A * B) v = toEuclideanLin A (toEuclideanLin B v) := by
  change WithLp.toLp 2 ((A * B) *ᵥ v.ofLp) = WithLp.toLp 2 (A *ᵥ (B *ᵥ v.ofLp))
  rw [mulVec_mulVec]

theorem action_smul (A : Matrix (Fin n) (Fin n) ℝ) (v : Amb n) (s : ℝ) :
    toEuclideanLin (s • A) v = s • toEuclideanLin A v := by
  rw [map_smul, LinearMap.smul_apply]

end

end SigmaModel.MobProjectionGramAux

