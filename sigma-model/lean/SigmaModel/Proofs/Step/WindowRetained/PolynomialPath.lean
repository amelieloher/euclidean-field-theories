module

public import SigmaModel.Proofs.Step.WindowRetained.MatrixJets
public import SigmaModel.Proofs.Tools.Jet.Products
public import SigmaModel.Proofs.Exp.PolynomialTerms.Coefficients

/-! Ordinary parameter jets of the retained polynomial templates, L2028–L2034. -/

public section

namespace SigmaModel.WindowRetained

open Classical LiftFlatScore

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {n : ℕ}
  (q : D → Config (Site 0 0) n) (a : D) (R : ℝ)

private theorem tangent_path_uniform (hR : 1 ≤ R)
    (o x : Site 0 0)
    (hq : ∀ y, LiftFlatScore.JetAt 8 (fun t => (q t y : Amb n)) a R) :
    LiftFlatScore.JetAt 8 (fun t => tangAt (q t) o x) a ((1 + 2 ^ 16) * R ^ 3) := by
  have h := tangent_jet (hq o) (hq x)
  apply h.mono
  have hR' : R ≤ R ^ 3 := le_self_pow₀ hR (by norm_num)
  calc
    _ ≤ R ^ 3 + 2 ^ 8 * (2 ^ 8 * R * R) * R := by gcongr
    _ = _ := by ring

/-- The inner product of two relative spin vectors has a common ordinary jet budget. -/
theorem relative_inner_path (hR : 1 ≤ R) (o x y : Site 0 0)
    (hq : ∀ z, LiftFlatScore.JetAt 8 (fun t => (q t z : Amb n)) a R) :
    LiftFlatScore.JetAt 8 (fun t => inner ℝ (tangAt (q t) o x) (tangAt (q t) o y))
      a (2 ^ 8 * ((1 + 2 ^ 16) * R ^ 3) ^ 2) := by
  have h := (tangent_path_uniform q a R hR o x hq).inner
    (tangent_path_uniform q a R hR o y hq)
  apply h.mono
  ring_nf
  rfl

/-- The stationary unit-square subtraction has the same bound. -/
theorem unitSquare_path (hR : 1 ≤ R) (o : Site 0 0)
    (hq : ∀ z, LiftFlatScore.JetAt 8 (fun t => (q t z : Amb n)) a R) :
    LiftFlatScore.JetAt 8 (fun t => unitSquare (q t) o) a
      (2 ^ 8 * ((1 + 2 ^ 16) * R ^ 3) ^ 2) := by
  let S := 2 ^ 8 * ((1 + 2 ^ 16) * R ^ 3) ^ 2
  have h (i : Fin 2) :
      LiftFlatScore.JetAt 8 (fun t => ‖tangAt (q t) o (o + step 0 0 i)‖ ^ 2 +
        ‖tangAt (q t) o (o - step 0 0 i)‖ ^ 2) a (S + S) := by
    have h₁ := relative_inner_path q a R hR o (o + step 0 0 i) (o + step 0 0 i) hq
    have h₂ := relative_inner_path q a R hR o (o - step 0 0 i) (o - step 0 0 i) hq
    simpa only [real_inner_self_eq_norm_sq] using h₁.add h₂
  have H := (LiftFlatScore.JetAt.sum Finset.univ (fun i _ => h i)).smul (4 : ℝ)⁻¹
  have he : (fun t => unitSquare (q t) o) = fun t => (4 : ℝ)⁻¹ •
      ∑ i, (‖tangAt (q t) o (o + step 0 0 i)‖ ^ 2 +
        ‖tangAt (q t) o (o - step 0 0 i)‖ ^ 2) := by
    funext t
    simp [unitSquare, div_eq_mul_inv, mul_comm]
  rw [he]
  apply H.mono
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Real.norm_eq_abs, abs_inv, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
  dsimp [S]
  ring_nf
  rfl

/-- All templates of the retained polynomial orders have a polynomial jet envelope.
The displacement-dependent term is precisely the affine subtraction at degree two. -/
theorem template_path_jet (hR : 1 ≤ R) (sym : Finset (Bool × Bool × Bool)) (o : Site 0 0)
    {h : ℕ} (hh : h ≤ 3) (r : Fin h → Site 0 0 × Site 0 0)
    (hq : ∀ z, LiftFlatScore.JetAt 8 (fun t => (q t z : Amb n)) a R) :
    LiftFlatScore.JetAt 8 (fun t => polyTermOn sym r o (q t)) a
      (3 ^ 8 * (2 ^ 8 * ((1 + 2 ^ 16) * R ^ 3) ^ 2) ^ 3 *
        (1 + ∑ i, |dispInner (r i).1 (r i).2|)) := by
  let S := 2 ^ 8 * ((1 + 2 ^ 16) * R ^ 3) ^ 2
  have hS : 1 ≤ S := by
    dsimp [S]
    exact one_le_mul_of_one_le_of_one_le (by norm_num)
      (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hR)))
  let M := 3 ^ 8 * S ^ 3
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hp (g : Bool × Bool × Bool) :
      LiftFlatScore.JetAt 8 (fun t => ∏ i, inner ℝ
        (tangAt (q t) o (o + sqMap g (r i).1))
        (tangAt (q t) o (o + sqMap g (r i).2))) a M := by
    have H := Tools.jetAt_finset_prod (Finset.univ : Finset (Fin h))
      (fun i _ => relative_inner_path q a R hR o
        (o + sqMap g (r i).1) (o + sqMap g (r i).2) hq)
    apply H.mono
    simp only [Finset.card_univ, Fintype.card_fin, Finset.prod_const]
    change _ ≤ 3 ^ 8 * S ^ 3
    gcongr
    exact max_le (by norm_num) (by exact_mod_cast hh)
  have hs := (LiftFlatScore.JetAt.sum sym (fun g _ => hp g)).smul ((sym.card : ℝ)⁻¹)
  have hv : LiftFlatScore.JetAt 8 (fun t =>
      (∑ g ∈ sym, ∏ i, inner ℝ (tangAt (q t) o (o + sqMap g (r i).1))
        (tangAt (q t) o (o + sqMap g (r i).2))) / sym.card) a M := by
    have he : (fun t => (∑ g ∈ sym, ∏ i, inner ℝ
      (tangAt (q t) o (o + sqMap g (r i).1))
      (tangAt (q t) o (o + sqMap g (r i).2))) / sym.card) =
        fun t => (sym.card : ℝ)⁻¹ • ∑ g ∈ sym, ∏ i, inner ℝ
          (tangAt (q t) o (o + sqMap g (r i).1))
          (tangAt (q t) o (o + sqMap g (r i).2)) := by
      funext t
      simp [div_eq_mul_inv, mul_comm]
    rw [he]
    apply hs.mono
    simp only [Finset.sum_const, nsmul_eq_mul, Real.norm_eq_abs,
      abs_inv, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
    by_cases hcard : sym.card = 0
    · simp [hcard,hM]
    · rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hcard), one_mul]
  unfold polyTermOn
  by_cases hone : h = 1
  · simp only [hone, ite_true]
    have hsub := (unitSquare_path q a R hR o hq).smul (∑ i, dispInner (r i).1 (r i).2)
    apply (hv.sub hsub).mono
    have habs := Finset.abs_sum_le_sum_abs (fun i : Fin h => dispInner (r i).1 (r i).2)
      Finset.univ
    have hSM : S ≤ M := (le_self_pow₀ hS (by norm_num)).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))
    rw [Real.norm_eq_abs]
    calc
      _ ≤ M + (∑ i, |dispInner (r i).1 (r i).2|) * M := by gcongr
      _ = _ := by dsimp [M, S]; ring
  · simp only [hone, ite_false, sub_zero]
    apply hv.mono
    change M ≤ M * (1 + ∑ i, |dispInner (r i).1 (r i).2|)
    exact le_mul_of_one_le_right hM (le_add_of_nonneg_right (Finset.sum_nonneg
      fun i _ => abs_nonneg _))

end SigmaModel.WindowRetained
