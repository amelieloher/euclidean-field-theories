module

public import SigmaModel.Proofs.Loc.Score.PolyCalculus
public import SigmaModel.Proofs.Loc.Score.PolySites

/-! A derivative bound for each polynomial in `LocChordScore`, L3065. -/

public section

namespace SigmaModel.LocScore

open Bg

variable {n h : ℕ}

@[expose] noncomputable def polyDerivativeWeight (r : Fin h → Site 0 0 × Site 0 0) : ℝ :=
  1 + if h = 1 then ∑ j, |dispInner (r j).1 (r j).2| else 0

theorem polyDerivativeWeight_pos (r : Fin h → Site 0 0 × Site 0 0) :
    0 < polyDerivativeWeight r := by unfold polyDerivativeWeight; split_ifs <;> positivity

theorem polyTerm_deriv_bound (sym : Finset (Bool × Bool × Bool))
    (r : Fin h → Site 0 0 × Site 0 0) (o : Site 0 0)
    (q : ℝ → Config (Site 0 0) n) (v : Site 0 0 → Amb n)
    {t D A : ℝ} (hD : 0 ≤ D) (hA : 0 ≤ A)
    (hq : ∀ x, HasDerivAt (fun s => (q s x : Amb n)) (v x) t)
    (hDv : ∀ x ∈ bondSites (polyGraphOn sym r o), ‖(q t x : Amb n) - q t o‖ ≤ D)
    (hAv : ∀ x, ‖v x‖ ≤ A) :
    ∃ w, HasDerivAt (fun s => polyTermOn sym r o (q s)) w t ∧
      |w| ≤ (8 * h * (D ^ 2) ^ (h - 1) * D * A) * polyDerivativeWeight r := by
  classical
  let C (x y : Site 0 0) (s : ℝ) :=
    inner ℝ (spinProj (q s o : Amb n) (q s x : Amb n))
      (spinProj (q s o : Amb n) (q s y : Amb n))
  have hC {x y : Site 0 0} (hx : x ∈ bondSites (polyGraphOn sym r o))
      (hy : y ∈ bondSites (polyGraphOn sym r o)) :
      |C x y t| ≤ D ^ 2 ∧ ∃ w, HasDerivAt (C x y) w t ∧ |w| ≤ 8 * D * A := by
    have hb := relativeInner_deriv (f := fun s => (q s o : Amb n))
      (g₁ := fun s => (q s x : Amb n)) (g₂ := fun s => (q s y : Amb n))
      (f' := v o) (g₁' := v x) (g₂' := v y) (t := t) (S := D) (A := A)
      (hq o) (hq x) (hq y) (spinNorm (q t o)) (spinNorm (q t x)) (spinNorm (q t y))
      hD hA (hAv o) (hAv x) (hAv y) (hDv x hx) (hDv y hy)
    exact hb
  let M (g : Bool × Bool × Bool) (i : Fin h) :=
    C (o + sqMap g (r i).1) (o + sqMap g (r i).2)
  have hM (g : Bool × Bool × Bool) (hg : g ∈ sym) (i : Fin h) :=
    hC (polyOffsets_mem sym r o hg i).1 (polyOffsets_mem sym r o hg i).2
  let D₀ := 8 * (h : ℝ) * (D ^ 2) ^ (h - 1) * D * A
  have hM' (g : Bool × Bool × Bool) (hg : g ∈ sym) :
      ∃ w, HasDerivAt (fun s => ∏ i, M g i s) w t ∧ |w| ≤ D₀ := by
    choose a ha htotal using fun i => (hM g hg i).2
    obtain ⟨w, hw, hW⟩ := product_deriv_bound (M g) a (sq_nonneg D) (by positivity)
      ha (fun i => (hM g hg i).1) htotal
    refine ⟨w, hw, hW.trans_eq ?_⟩
    dsimp [D₀]
    ring
  choose m hm hmB using hM'
  let v₀ := (∑ g : sym, m g g.property) / (sym.card : ℝ)
  have dv₀ : HasDerivAt (fun s => (∑ g ∈ sym, ∏ i, M g i s) / sym.card) v₀ t := by
    simp only [v₀, ← Finset.sum_attach sym]
    exact (HasDerivAt.fun_sum fun g (_ : g ∈ sym.attach) => hm g g.property).div_const _
  have hb₀ : |v₀| ≤ D₀ := by
    by_cases hS : sym.card = 0
    · simp only [v₀, hS, Nat.cast_zero, div_zero, abs_zero]
      positivity
    · have hc : (0 : ℝ) < sym.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS)
      dsimp only [v₀]
      rw [abs_div, abs_of_pos hc, div_le_iff₀ hc]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _ : sym, D₀ := Finset.sum_le_sum fun (g : sym) _ => hmB g g.property
        _ = _ := by simp [mul_comm]
  by_cases h1 : h = 1
  · choose s₁ hs₁ hS₁ using fun i : Fin 2 =>
      (hC (polyUnit_mem sym r o i).1 (polyUnit_mem sym r o i).1).2
    choose s₂ hs₂ hS₂ using fun i : Fin 2 =>
      (hC (polyUnit_mem sym r o i).2 (polyUnit_mem sym r o i).2).2
    let w := (∑ i : Fin 2, (s₁ i + s₂ i)) / 4
    have hw : HasDerivAt (fun s => unitSquare (q s) o) w t := by
      unfold unitSquare
      simpa only [C, tangAt, tang, spinProj, real_inner_self_eq_norm_sq, Pi.add_apply] using
        (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (hs₁ i).add (hs₂ i))).div_const 4
    have hwB : |w| ≤ 8 * D * A := by
      dsimp only [w]
      rw [abs_div, abs_of_pos (by norm_num : 0 < (4 : ℝ)), div_le_iff₀ (by norm_num)]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum (fun i _ =>
        (abs_add_le ..).trans (add_le_add (hS₁ i) (hS₂ i)))).trans ?_
      simp
      ring_nf
      exact le_rfl
    let a := ∑ j, dispInner (r j).1 (r j).2
    refine ⟨v₀ - a * w, ?_, ?_⟩
    · have he : (fun s => polyTermOn sym r o (q s)) =
          (fun s => (∑ g ∈ sym, ∏ i, M g i s) / sym.card) -
          (fun s => a * unitSquare (q s) o) := by
        funext s
        rw [Pi.sub_apply]
        simp only [polyTermOn, ite_eq_left h1, a, M, C, tangAt, tang, spinProj]
      rw [he]
      exact dv₀.sub (hw.const_mul a)
    · have ha := Finset.abs_sum_le_sum_abs (fun j => dispInner (r j).1 (r j).2) Finset.univ
      refine (show |v₀ - a * w| ≤ |v₀| + |a * w| by simpa using abs_sub_le v₀ 0 (a * w)).trans ?_
      rw [abs_mul]
      refine (add_le_add hb₀ (mul_le_mul ha hwB (abs_nonneg _) (by positivity))).trans_eq ?_
      simp only [D₀, h1, Nat.cast_one, mul_one, Nat.sub_self, pow_zero, polyDerivativeWeight,
        ite_true]
      ring
  · refine ⟨v₀, ?_, ?_⟩
    · simpa only [polyTermOn, ite_eq_right h1, sub_zero, M, C, tangAt, tang, spinProj] using dv₀
    · simpa only [polyDerivativeWeight, ite_eq_right h1, add_zero, mul_one, D₀] using hb₀

theorem polyTerm_bound (sym : Finset (Bool × Bool × Bool))
    (r : Fin h → Site 0 0 × Site 0 0) (o : Site 0 0) (q : Config (Site 0 0) n) :
    |polyTermOn sym r o q| ≤ polyDerivativeWeight r := by
  classical
  have hnorm (j : Site 0 0) : ‖tangAt q o j‖ ≤ 1 := by
    exact (spinProj_norm (q o) (q j)).trans_eq (spinNorm (q j))
  have hterm (g : Bool × Bool × Bool) :
      |∏ i, inner ℝ (tangAt q o (o + sqMap g (r i).1)) (tangAt q o (o + sqMap g (r i).2))| ≤ 1 := by
    rw [Finset.abs_prod]
    refine (Finset.prod_le_prod₀ (g := fun _ => (1 : ℝ)) (fun _ _ => abs_nonneg _) ?_).trans_eq
      (Finset.prod_const_one)
    intro i _
    exact (abs_real_inner_le_norm _ _).trans
      (by simpa only [one_mul] using mul_le_mul (hnorm _) (hnorm _) (norm_nonneg _) zero_le_one)
  have hmain : |(∑ g ∈ sym, ∏ i, inner ℝ
      (tangAt q o (o + sqMap g (r i).1)) (tangAt q o (o + sqMap g (r i).2))) / sym.card| ≤ 1 := by
    by_cases hs : sym.card = 0
    · simp [hs]
    · have hpos : (0 : ℝ) < sym.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs)
      rw [abs_div, abs_of_pos hpos, div_le_one hpos]
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun g _ => hterm g).trans_eq (by simp))
  have hUnit : |unitSquare q o| ≤ 1 := by
    unfold unitSquare
    rw [abs_of_nonneg (by positivity), div_le_one (by norm_num)]
    have hb (j : Site 0 0) : ‖tangAt q o j‖ ^ 2 ≤ 1 := by
      exact (sq_le_one_iff₀ (norm_nonneg _)).mpr (hnorm j)
    rw [Fin.sum_univ_two]
    linarith [hb (o + step 0 0 0), hb (o - step 0 0 0),
      hb (o + step 0 0 1), hb (o - step 0 0 1)]
  unfold polyTermOn polyDerivativeWeight
  by_cases h1 : h = 1
  · rw [ite_eq_left h1, ite_eq_left h1]
    have hSub (x y : ℝ) : |x - y| ≤ |x| + |y| := by simpa using abs_sub_le x 0 y
    refine (hSub _ _).trans ?_
    rw [abs_mul]
    exact add_le_add hmain ((mul_le_of_le_one_right (abs_nonneg _) hUnit).trans
      (Finset.abs_sum_le_sum_abs _ _))
  · simpa only [ite_eq_right h1, sub_zero, add_zero] using hmain

end SigmaModel.LocScore
