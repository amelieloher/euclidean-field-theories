module

public import SigmaModel.Statements.Exp.Terms
import SigmaModel.Proofs.Exp.SquareNormal.Jets

/-!
# Rotation jets of matrix factors (L1604–L1614)

The quadratic chord factor pays two powers of the chord bound. Each tangent
endpoint is the contraction of a first-order relative spin and a first-order
endpoint displacement. The matrix kernels themselves are spin independent.
-/

public section

namespace SigmaModel.ExpMatrixTerms

open ContinuousLinearMap ObsJets

noncomputable def jetProductConstant : ℝ := 2 ^ (8 : ℕ) * (((8 : ℝ) + 1) ^ (8 : ℕ)) ^ 2

theorem jetProductConstant_pos : 0 < jetProductConstant := by
  unfold jetProductConstant
  positivity

theorem jet_mul {G : Type} {n : ℕ} {u B C : ℝ} {V : Config G n}
    {f g : Config G n → ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hf : JetAt 8 u f V B) (hg : JetAt 8 u g V C) :
    JetAt 8 u (fun W => f W * g W) V (jetProductConstant * B * C) := by
  exact SquareNormal.jet_bilinear (lsmul ℝ ℝ) (norm_smul_bilinear (W := ℝ)) hB hC hf hg

theorem jet_inner {G : Type} {n : ℕ} {u B C : ℝ} {V : Config G n}
    {f g : Config G n → Amb n} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hf : JetAt 8 u f V B) (hg : JetAt 8 u g V C) :
    JetAt 8 u (fun W => inner ℝ (f W) (g W)) V (jetProductConstant * B * C) := by
  exact SquareNormal.jet_bilinear (innerSL ℝ) (norm_innerSL_le ℝ) hB hC hf hg

theorem jet_smul_field {G E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {u B C : ℝ} {V : Config G n} {f : Config G n → ℝ} {g : Config G n → E}
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hf : JetAt 8 u f V B) (hg : JetAt 8 u g V C) :
    JetAt 8 u (fun W => f W • g W) V (jetProductConstant * B * C) := by
  exact SquareNormal.jet_bilinear (lsmul ℝ ℝ) (norm_smul_bilinear (W := E)) hB hC hf hg

/-- The projection contributes only a fixed number of bilinear products. -/
theorem jet_tang {G : Type} {n : ℕ} {u B C : ℝ} {V : Config G n}
    {f g : Config G n → Amb n} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hf : JetAt 8 u f V B) (hg : JetAt 8 u g V C) :
    JetAt 8 u (fun W => tang (f W) (g W)) V
      ((1 + jetProductConstant ^ 2 * B ^ 2) * C) := by
  have hJ := jetProductConstant_pos.le
  have hi := jet_inner hB hC hf hg
  have hs := jet_smul_field (by positivity : 0 ≤ jetProductConstant * B * C) hB hi hf
  unfold tang
  convert SquareNormal.jet_sub hg hs using 1
  ring

/-- Repeated products have a geometric jet bound, with a constant per link. -/
theorem jet_prod {G J : Type} {n : ℕ} {u : ℝ} {V : Config G n}
    (S : Finset J) (f : J → Config G n → ℝ) (B : J → ℝ)
    (hB : ∀ j ∈ S, 0 ≤ B j) (hf : ∀ j ∈ S, JetAt 8 u (f j) V (B j)) :
    JetAt 8 u (fun W => ∏ j ∈ S, f j W) V
      (jetProductConstant ^ S.card * ∏ j ∈ S, B j) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa using SquareNormal.jet_const (G := G) (r := 8) (u := u) (V := V) (1 : ℝ)
  | insert j S hj ih =>
    have hJ := jetProductConstant_pos.le
    have hjB := hB j (Finset.mem_insert_self _ _)
    have hSB : ∀ i ∈ S, 0 ≤ B i := fun i hi => hB i (Finset.mem_insert_of_mem hi)
    have hp : 0 ≤ jetProductConstant ^ S.card * ∏ i ∈ S, B i :=
      mul_nonneg (pow_nonneg hJ _) (Finset.prod_nonneg hSB)
    have h := jet_mul hjB hp (hf j (Finset.mem_insert_self _ _))
      (ih hSB (fun i hi => hf i (Finset.mem_insert_of_mem hi)))
    simp only [Finset.card_insert_of_notMem hj, Finset.prod_insert hj, pow_succ]
    convert h using 1
    ring

theorem jet_value {G E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n r : ℕ} {u B : ℝ} {V : Config G n} {f : Config G n → E} (hf : JetAt r u f V B) :
    ‖f V‖ ≤ B := by
  let A : Fin 0 → G → Skew n := fun i => i.elim0
  have h := hf.2 0 (Nat.zero_le _) A (fun i => i.elim0)
  rw [iteratedFDeriv_zero_apply] at h
  have he : rotateSpins A 0 V = V := by
    funext x
    apply Subtype.ext
    simp [rotateSpins_ambient]
  rwa [he] at h

/-- Unit-spin and difference jets, with the size of the relative chord retained. -/
theorem spin_difference_jets (n : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (G : Type) (V : Config G n) (x y : G) (u B : ℝ),
      0 ≤ u → u ≤ 1 → u ≤ B → ‖(V x : Amb n) - V y‖ ≤ B →
      JetAt 8 u (fun W => (W x : Amb n)) V C ∧
        JetAt 8 u (fun W => (W x : Amb n) - (W y : Amb n)) V (2 * C * B) := by
  obtain ⟨C, hC, h⟩ := SquareNormal.relative_spin_bound n
  refine ⟨C, hC, ?_⟩
  intro G V x y u B hu hu' huB hxy
  constructor
  · simpa using h G V x 0 u 1 hu hu' hu' (by simp)
  · have hx := h G V x (V y) u B hu hu' huB hxy
    have hy := h G V y (V y) u B hu hu' huB (by simpa using hu.trans huB)
    have hsub := SquareNormal.jet_sub hx hy
    have he : (fun W : Config G n => ((W x : Amb n) - V y) - ((W y : Amb n) - V y)) =
        fun W => (W x : Amb n) - W y := by
      funext W
      abel
    rw [he] at hsub
    convert hsub using 1
    ring

/-- Projection against the moving unit spin preserves the order of a relative vector. -/
theorem tang_relative {n : ℕ} (e : Sph n) (v : Amb n) :
    tang (e : Amb n) (v - e) = tang (e : Amb n) v := by
  have he : inner ℝ (e : Amb n) (e : Amb n) = 1 := by
    rw [real_inner_self_eq_norm_sq]
    simp
  simp only [tang, inner_sub_right, he, sub_smul, one_smul]
  abel

end SigmaModel.ExpMatrixTerms
