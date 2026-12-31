module

public import YMFlow.M2.Proofs.TaylorRules.CSeries
public import YMFlow.M2.Proofs.TaylorRules.CLeib
public import YMFlow.M2.Proofs.TaylorRules.PartB

/-!
# x.taylorrules (c), part 4: anchors, sums of the insertions, the product rule for one pair

* `coeffBound_anchor`: fewer anchors (or permuted ones) keep `CoeffBound`.
* `insert_sum_bound`: `Σ_f |D^kF(0)[(f, A_f)]| ≤ K e^{-c|x-y|/2}` for `F` with anchors `(x, y)`, `K`
  independent of `F` and `y`.
* `taylorInsert_mul_of_decay`: the insertion of a product is the Cauchy product (from (b) with
  `Ψ(u) = u_0 u_1`).
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.TaylorRules

open YMFlow YMFlow.M2

variable {N : ℕ}

theorem ptDiam_anchor_mono {m m' k : ℕ} (xs : Fin m → Pt ℤ) (ys : Fin m' → Pt ℤ)
    (h : ∀ i, ∃ j, xs i = ys j) (g : Fin k → Pt ℤ) :
    ptDiam (Fin.append xs g) ≤ ptDiam (Fin.append ys g) :=
  ptDiam_mono _ _ fun i => Fin.addCases
    (fun l => by obtain ⟨j, hj⟩ := h l; exact ⟨Fin.castAdd _ j, by simp [hj]⟩)
    (fun l => ⟨Fin.natAdd _ l, by simp⟩) i

theorem coeffBound_anchor {G : Field ℤ (Lie N) → ℝ} {B : Field ℤ (Lie N)} {m m' k : ℕ}
    {xs : Fin m → Pt ℤ} {ys : Fin m' → Pt ℤ} {c C : ℝ} (h : CoeffBound G B ys k c C)
    (hxy : ∀ i, ∃ j, xs i = ys j) (hc : 0 ≤ c) (hC : 0 ≤ C) : CoeffBound G B xs k c C := by
  refine ⟨h.1, fun fs Ys => (h.2 fs Ys).trans ?_⟩
  have hd : (ptDiam (Fin.append xs fun i => (fs i).1) : ℝ) ≤
      ptDiam (Fin.append ys fun i => (fs i).1) := by
    exact_mod_cast ptDiam_anchor_mono xs ys hxy (fun i => (fs i).1)
  have hP : 0 ≤ ∏ i, ‖Ys i‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  gcongr

theorem anchor_drop (x y : Pt ℤ) : ∀ i : Fin 1, ∃ j : Fin 2, ![x] i = ![x, y] j :=
  fun i => ⟨0, by fin_cases i; rfl⟩

theorem anchor_drop' (x y : Pt ℤ) : ∀ i : Fin 1, ∃ j : Fin 2, ![y] i = ![x, y] j :=
  fun i => ⟨1, by fin_cases i; rfl⟩

theorem anchor_swap (x y : Pt ℤ) : ∀ i : Fin 2, ∃ j : Fin 2, ![y, x] i = ![x, y] j := by
  intro i
  fin_cases i
  · exact ⟨1, rfl⟩
  · exact ⟨0, rfl⟩

theorem abs_le_of_coeffBound0 {F : Field ℤ (Lie N) → ℝ} {B : Field ℤ (Lie N)} {a b : Pt ℤ} {c C : ℝ}
    (hc : 0 ≤ c) (hC : 0 ≤ C) (h : CoeffBound F B ![a, b] 0 c C) :
    |F B| ≤ C * Real.exp (-(c * (pdist a b : ℝ))) := by
  obtain ⟨fs0, Ys0⟩ : (Fin 0 → Link ℤ) × (Fin 0 → Lie N) := ⟨Fin.elim0, Fin.elim0⟩
  have h1 := h.2 fs0 Ys0
  have e : dirDeriv F B fs0 Ys0 = F B := by
    simp [dirDeriv]
  rw [e] at h1
  refine h1.trans ?_
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  have hd : (pdist a b : ℝ) ≤ ptDiam (Fin.append ![a, b] fun i => (fs0 i).1) := by
    exact_mod_cast pdist_le_ptDiam_anchor a b fun i => (fs0 i).1
  gcongr

theorem exp_split {c : ℝ} (hc : 0 ≤ c) (x y : Pt ℤ) {k : ℕ} (g : Fin k → Pt ℤ) :
    Real.exp (-(c * (ptDiam (Fin.append ![x, y] g) : ℝ))) ≤
      Real.exp (-(c / 2 * (pdist x y : ℝ))) * Real.exp (-(c / 2 * (ptDiam (Fin.append ![x] g) : ℝ))) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 : (pdist x y : ℝ) ≤ ptDiam (Fin.append ![x, y] g) := by
    exact_mod_cast pdist_le_ptDiam_anchor x y g
  have h2 : (ptDiam (Fin.append ![x] g) : ℝ) ≤ ptDiam (Fin.append ![x, y] g) := by
    exact_mod_cast ptDiam_anchor_mono _ _ (anchor_drop x y) g
  nlinarith

/-- The sum of the derivatives along `A`, with decay in the second anchor. -/
theorem insert_sum_bound {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (x : Pt ℤ) {A : Field ℤ (Lie N)}
    (hA : GrowsPoly A) (k : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (F : Field ℤ (Lie N) → ℝ) (y : Pt ℤ),
      CoeffBound F 0 ![x, y] k c C →
        Summable (fun fs : Fin k → Link ℤ => |dirDeriv F 0 fs fun i => A (fs i)|) ∧
        ∑' fs : Fin k → Link ℤ, |dirDeriv F 0 fs fun i => A (fs i)| ≤
          K * Real.exp (-(c / 2 * (pdist x y : ℝ))) := by
  obtain ⟨K, a, ha, hK, hKb⟩ := exp_ptDiam_prod_le (half_pos hc) x hA k
  have hW := summable_prod_wexp ha k
  set W := ∑' gs : Fin k → Link ℤ, ∏ j, wexp a (gs j)
  have hW0 : 0 ≤ W := tsum_nonneg fun gs => Finset.prod_nonneg fun j _ => (wexp_pos a _).le
  refine ⟨C * K * W, by positivity, fun F y h => ?_⟩
  set exy := Real.exp (-(c / 2 * (pdist x y : ℝ)))
  have hb : ∀ fs : Fin k → Link ℤ, |dirDeriv F 0 fs fun i => A (fs i)| ≤
      (C * exy * K) * ∏ j, wexp a (fs j) := by
    intro fs
    refine (h.2 fs _).trans ?_
    have hs := exp_split hc.le x y fun i => (fs i).1
    have hk := hKb fs
    have hP : 0 ≤ ∏ i, ‖A (fs i)‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
    calc C * Real.exp (-(c * (ptDiam (Fin.append ![x, y] fun i => (fs i).1) : ℝ))) *
          ∏ i, ‖A (fs i)‖
        ≤ C * (exy * Real.exp (-(c / 2 * (ptDiam (Fin.append ![x] fun i => (fs i).1) : ℝ)))) *
          ∏ i, ‖A (fs i)‖ := by gcongr
      _ = C * exy * (Real.exp (-(c / 2 * (ptDiam (Fin.append ![x] fun i => (fs i).1) : ℝ))) *
          ∏ i, ‖A (fs i)‖) := by ring
      _ ≤ C * exy * (K * ∏ j, wexp a (fs j)) := by gcongr
      _ = _ := by ring
  have hs : Summable fun fs : Fin k → Link ℤ => |dirDeriv F 0 fs fun i => A (fs i)| :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hb (hW.mul_left _)
  refine ⟨hs, (hs.tsum_le_tsum hb (hW.mul_left _)).trans (le_of_eq ?_)⟩
  rw [tsum_mul_left]
  ring

theorem abs_taylorInsert_le (F : Field ℤ (Lie N) → ℝ) (A : Field ℤ (Lie N)) (k : ℕ)
    (hs : Summable fun fs : Fin k → Link ℤ => |dirDeriv F 0 fs fun i => A (fs i)|) :
    |taylorInsert F A k| ≤ (k.factorial : ℝ)⁻¹ * ∑' fs : Fin k → Link ℤ,
      |dirDeriv F 0 fs fun i => A (fs i)| := by
  unfold taylorInsert
  rw [abs_mul, abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have := norm_tsum_le_tsum_norm (f := fun fs : Fin k → Link ℤ => dirDeriv F 0 fs fun i => A (fs i))
    (by simpa [Real.norm_eq_abs] using hs)
  simpa [Real.norm_eq_abs] using this

/-- The Taylor coefficient of a product of two polynomials. -/
theorem taylorCoeff_mul_poly (a b : ℕ → ℝ) (n : ℕ) :
    YMFlow.taylorCoeff n (fun t => (∑ k ∈ Finset.range (n + 1), t ^ k * a k) *
      ∑ k ∈ Finset.range (n + 1), t ^ k * b k) = ∑ k ∈ Finset.range (n + 1), a k * b (n - k) := by
  have hP : ∀ b : ℕ → ℝ, ContDiffAt ℝ n (fun t : ℝ => ∑ k ∈ Finset.range (n + 1), t ^ k * b k) 0 :=
    fun b => (ContDiff.sum fun k _ => (contDiff_id.pow k).mul contDiff_const).contDiffAt
  unfold YMFlow.taylorCoeff
  rw [iteratedDeriv_fun_mul (hP a) (hP b), Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [iteratedDeriv_poly a hi', iteratedDeriv_poly b (Nat.sub_le n i)]
  have h := Nat.choose_mul_factorial_mul_factorial hi'
  have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  rw [div_eq_iff hn, ← h]
  push_cast
  ring

/-- **The product rule for one pair**, from (b). -/
theorem taylorInsert_mul_of_decay {F G : Field ℤ (Lie N) → ℝ} {x y : Pt ℤ} (hF : HasDecayCoeffs F x)
    (hG : HasDecayCoeffs G y) {A : Field ℤ (Lie N)} (hA : GrowsPoly A) (n : ℕ) :
    taylorInsert (fun B => F B * G B) A n =
      ∑ k ∈ Finset.range (n + 1), taylorInsert F A k * taylorInsert G A (n - k) := by
  have hd : ∀ i, HasDecayCoeffs (![F, G] i) (![x, y] i) := by
    intro i
    fin_cases i
    · exact hF
    · exact hG
  have hΨ : ∀ j : ℕ, ContDiffAt ℝ j (fun u : Fin 2 → ℝ => u 0 * u 1) fun i => ![F, G] i 0 :=
    fun j => by fun_prop
  have h := (partB (N := N) 2 ![F, G] ![x, y] hd (fun u => u 0 * u 1) hΨ A hA n).2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
  rw [h, taylorCoeff_mul_poly]

end YMFlow.M2.Proofs.TaylorRules
