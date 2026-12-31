module

public import YMFlow.M2.Proofs.LocalCoeff.BdA
import YMFlow.Lib.Misc.Misc05
public import YMFlow.Lib.Poly.PJ2
public import YMFlow.Lib.Poly.PJ3
public import YMFlow.Lib.Poly.PJ4

/-!
# l.localcoeff: the bounds (i), (ii) (Step 1, 12:296-309)

From `unroll`, `chain_bound` and `delta_bound`: `‖P_{i,j}‖ ≤ A`, `‖P_{i,j} - P_{i,j}(0)‖ ≤ Ae^{-ri}`
(`bd_norms`); `P_{i+1,j}(0) - P_{i,j}(0) = (T_{m+i}(P_{i,j} - P_{i,j}(0)))(0) + Δ_i(0)` (`const_diff`), so the
increments decay too. By strong induction on `j ≤ n` (`bd_all`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.LocalCoeff

open YMFlow Finset M2
open scoped ENNReal

variable {N : ℕ} {ε : ℝ}

theorem nonConst_zero' : nonConst (0 : ZPoly N) = 0 := by
  funext d; by_cases hd : d = 0 <;> simp [nonConst, hd]

theorem nonConst_sum {ι : Type} (s : Finset ι) (f : ι → ZPoly N) :
    nonConst (∑ x ∈ s, f x) = ∑ x ∈ s, nonConst (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using nonConst_zero'
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, Lib.Poly.nonConst_add, ih]

theorem exp_mono_rate {r r' : ℝ} (h : r ≤ r') (i : ℕ) : Real.exp (-(r' * i)) ≤ Real.exp (-(r * i)) :=
  Real.exp_le_exp.2 (by nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])

variable (K : Construction N ε) (H : HaarChart N) {n : ℕ} (Fd : PertFlow K n) (F : Field ℤ (SU N) → ℝ)

theorem bd_norms (hT : Lib.Poly.TPF N) (hB : FormalZ.PartBound K) (hA : FormalZ.PartAlg K) (hL : FormalZ.PartLin K)
    (hW : FormalZ.PartWick K) (hMS : ManySteps.Stmt N ε K) (X : Finset (Link ℤ))
    (hDep : DependsOn F (X : Set (Link ℤ))) (hCk : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) F X) {j : ℕ} (hj : j ≤ n)
    {ν₁ K' rΔ : ℝ} (hν₁ : 0 < ν₁) (hK' : 0 ≤ K') (hrΔ : 0 < rΔ)
    (hD : ∀ m i : ℕ, ZPoly.wnorm ν₁ (Lib.Poly.Dl K H Fd F m i j) ≤ ENNReal.ofReal (K' * Real.exp (-(rΔ * i)))) :
    ∃ ν₃ A r : ℝ, 0 < ν₃ ∧ 0 ≤ A ∧ 0 < r ∧ ∀ m i : ℕ,
      ZPoly.wnorm ν₃ (Ploc K H n Fd.W Fd.a m F i j) ≤ ENNReal.ofReal A ∧
      ZPoly.wnorm ν₃ (nonConst (Ploc K H n Fd.W Fd.a m F i j)) ≤ ENNReal.ofReal (A * Real.exp (-(r * i))) := by
  obtain ⟨ν₃, Cc, cc, hν₃, -, hcc, hCc, hch⟩ := Lib.Poly.chain_bound K H Fd hT hA hW hMS hν₁ n
  obtain ⟨Kv, ρ, hKv, hρ, hconv⟩ := conv_exp hcc hrΔ
  have gP := Lib.Poly.P0_good F X hDep hCk j
  have gPn := gP.mono hj
  set B0 := (ZPoly.wnorm ν₁ (Lib.Poly.P0 F j)).toReal
  have hB0 : ZPoly.wnorm ν₁ (Lib.Poly.P0 F j) = ENNReal.ofReal B0 :=
    (ENNReal.ofReal_toReal (Lib.Poly.P0_wnorm_ne_top F X hDep hCk j ν₁)).symm
  set G := (1 - Real.exp (-rΔ))⁻¹
  have hG : 0 ≤ G := geom_const_nonneg hrΔ
  refine ⟨ν₃, Cc * B0 + Cc * K' * G + Cc * K' * Kv, min cc ρ, hν₃, by positivity, lt_min hcc hρ,
    fun m i => ?_⟩
  have gD := fun i' => (Lib.Poly.Dl_good K H Fd F hT hB hA X hDep hCk m i' j).mono hj
  have hDf : ∀ i', ZPoly.wnorm ν₁ (Lib.Poly.Dl K H Fd F m i' j) ≠ ⊤ := fun i' =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hD m i')
  have hc0 := hch m i (Lib.Poly.P0 F j) gPn.1 gPn.2.1 (Lib.Poly.P0_wnorm_ne_top F X hDep hCk j ν₁)
  have hci := fun i' => hch (m + i' + 1) (i - 1 - i') _ (gD i').1 (gD i').2.1 (hDf i')
  rw [Lib.Poly.unroll K H Fd F hT hB hA hL X hDep hCk m j i]
  constructor
  · refine (Lib.Poly.wnorm_add_le _ _ _).trans ?_
    have h2 : ZPoly.wnorm ν₃ (∑ i' ∈ range i, Lib.Poly.chainT K H Fd (m + i' + 1) (i - 1 - i') (Lib.Poly.Dl K H Fd F m i' j)) ≤
        ENNReal.ofReal (Cc * K' * G) := by
      refine (Lib.Poly.wnorm_sum_le _ _ _).trans ((sum_ofReal_le _ (fun _ _ => by positivity) fun i' _ =>
        (hci i').1.trans (Lib.Misc.ofReal_mul_le hCc le_rfl (hD m i'))).trans
        (ENNReal.ofReal_le_ofReal (sum_geom_le hCc hK' hrΔ i)))
    have h1 : ZPoly.wnorm ν₃ (Lib.Poly.chainT K H Fd m i (Lib.Poly.P0 F j)) ≤ ENNReal.ofReal (Cc * B0) := by
      refine hc0.1.trans (le_of_eq ?_)
      rw [hB0, ← ENNReal.ofReal_mul hCc]
    refine (add_le_add h1 h2).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [mul_nonneg (mul_nonneg hCc hK') hKv])
  · rw [Lib.Poly.nonConst_add, nonConst_sum]
    refine (Lib.Poly.wnorm_add_le _ _ _).trans ?_
    have h2 : ZPoly.wnorm ν₃ (∑ i' ∈ range i,
        nonConst (Lib.Poly.chainT K H Fd (m + i' + 1) (i - 1 - i') (Lib.Poly.Dl K H Fd F m i' j))) ≤
        ENNReal.ofReal (Cc * K' * (Kv * Real.exp (-(ρ * i)))) := by
      refine (Lib.Poly.wnorm_sum_le _ _ _).trans ((sum_ofReal_le _ (fun _ _ => by positivity) fun i' _ =>
        (hci i').2.trans (Lib.Misc.ofReal_mul_le (by positivity) le_rfl (hD m i'))).trans ?_)
      refine ENNReal.ofReal_le_ofReal ((le_of_eq ?_).trans (mul_le_mul_of_nonneg_left (hconv i)
        (by positivity)))
      rw [mul_sum]; refine sum_congr rfl fun i' _ => by ring
    have h1 : ZPoly.wnorm ν₃ (nonConst (Lib.Poly.chainT K H Fd m i (Lib.Poly.P0 F j))) ≤
        ENNReal.ofReal (Cc * B0 * Real.exp (-(cc * i))) := by
      refine hc0.2.trans (le_of_eq ?_)
      rw [hB0, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    refine (add_le_add h1 h2).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 := exp_mono_rate (min_le_left cc ρ) i
    have e2 := exp_mono_rate (min_le_right cc ρ) i
    have : 0 ≤ Cc * K' * G * Real.exp (-(min cc ρ * i)) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left e1 (mul_nonneg hCc (ENNReal.toReal_nonneg (a := ZPoly.wnorm ν₁ (Lib.Poly.P0 F j)))),
      mul_le_mul_of_nonneg_left e2 (mul_nonneg (mul_nonneg hCc hK') hKv)]

theorem const_diff (hT : Lib.Poly.TPF N) (hB : FormalZ.PartBound K) (hA : FormalZ.PartAlg K) (hL : FormalZ.PartLin K)
    (hW : FormalZ.PartWick K) (X : Finset (Link ℤ)) (hDep : DependsOn F (X : Set (Link ℤ)))
    (hCk : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) F X) (m i j : ℕ) :
    constTerm (Ploc K H n Fd.W Fd.a m F (i + 1) j) - constTerm (Ploc K H n Fd.W Fd.a m F i j) =
      constTerm (Lib.Poly.Tm K H n Fd.W (m + i) (nonConst (Ploc K H n Fd.W Fd.a m F i j))) +
        constTerm (Lib.Poly.Dl K H Fd F m i j) := by
  rw [Lib.Poly.Ploc_succ', Tm_nonConst K H Fd hT hA hL hW (Lib.Poly.Ploc_good K H Fd F hT hB hA X hDep hCk m i j).1,
    Lib.Poly.constTerm_add, Lib.Poly.constTerm_add, constTerm_cpart]
  ring

/-- The bounds (i), (ii) for one `j`, with one rate for the norm and the decay. -/
def BdJ (j : ℕ) : Prop := ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ m i : ℕ,
  ZPoly.wnorm r (Ploc K H n Fd.W Fd.a m F i j) ≤ ENNReal.ofReal C ∧
  ZPoly.wnorm r (nonConst (Ploc K H n Fd.W Fd.a m F i j)) ≤ ENNReal.ofReal (C * Real.exp (-(r * i))) ∧
  |constTerm (Ploc K H n Fd.W Fd.a m F (i + 1) j) - constTerm (Ploc K H n Fd.W Fd.a m F i j)| ≤
    C * Real.exp (-(r * i))

theorem bd_step (hT : Lib.Poly.TPF N) (hB : FormalZ.PartBound K) (hA : FormalZ.PartAlg K) (hL : FormalZ.PartLin K)
    (hW : FormalZ.PartWick K) (hMS : ManySteps.Stmt N ε K) (X : Finset (Link ℤ))
    (hDep : DependsOn F (X : Set (Link ℤ))) (hCk : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) F X) {j : ℕ} (hj : j ≤ n)
    (ih : ∀ j' < j, BdJ K H Fd F j') : BdJ K H Fd F j := by
  obtain ⟨ν₀, C₀, hν₀, hC₀, hU⟩ := Lib.Poly.exists_uniform (range j) (fun j' r C => 0 ≤ C ∧ ∀ m i : ℕ,
      ZPoly.wnorm r (nonConst (Ploc K H n Fd.W Fd.a m F i j')) ≤ ENNReal.ofReal (C * Real.exp (-(r * i))))
    (fun _ r₁ r₂ C₁ C₂ _ hr hC hQ => ⟨hQ.1.trans hC, fun m i => (Lib.Poly.wnorm_mono hr _).trans ((hQ.2 m i).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul hC (exp_mono_rate hr i) (Real.exp_pos _).le
        (hQ.1.trans hC))))⟩)
    (fun j' hj' => by
      obtain ⟨r, C, hr, hC, h⟩ := ih j' (mem_range.1 hj')
      exact ⟨r, C, hr, hC, hC, fun m i => (h m i).2.1⟩)
  obtain ⟨ν₁, K', rΔ, hν₁, hK', hrΔ, hD⟩ := delta_bound K H Fd F hT hB hA hL X hDep hCk hj hν₀ hν₀ hC₀
    (fun j' hj' m i => (hU j' (mem_range.2 hj')).2 m i)
  obtain ⟨ν₃, A, r₁, hν₃, hA0, hr₁, hN⟩ := bd_norms K H Fd F hT hB hA hL hW hMS X hDep hCk hj hν₁ hK' hrΔ hD
  obtain ⟨ν₄, C₄, c₄, -, -, -, hC₄, hch⟩ := Lib.Poly.chain_bound K H Fd hT hA hW hMS hν₃ n
  refine ⟨min ν₃ (min r₁ rΔ), A + C₄ * A + K', lt_min hν₃ (lt_min hr₁ hrΔ), by positivity, fun m i => ?_⟩
  have e1 := exp_mono_rate ((min_le_right _ _).trans (min_le_left _ _) : min ν₃ (min r₁ rΔ) ≤ r₁) i
  have e2 := exp_mono_rate ((min_le_right _ _).trans (min_le_right _ _) : min ν₃ (min r₁ rΔ) ≤ rΔ) i
  have e0 := (Real.exp_pos (-(min ν₃ (min r₁ rΔ) * i))).le
  have e1' := (Real.exp_pos (-(r₁ * i))).le
  obtain ⟨hn1, hn2⟩ := hN m i
  have hm := Lib.Poly.wnorm_mono (N := N) (min_le_left ν₃ (min r₁ rΔ))
  have hb2 : A * Real.exp (-(r₁ * i)) ≤ (A + C₄ * A + K') * Real.exp (-(min ν₃ (min r₁ rΔ) * i)) := by
    nlinarith [mul_le_mul_of_nonneg_left e1 hA0, mul_nonneg (add_nonneg (mul_nonneg hC₄ hA0) hK') e0]
  refine ⟨(hm _).trans (hn1.trans (ENNReal.ofReal_le_ofReal (by nlinarith [mul_nonneg hC₄ hA0]))),
    (hm _).trans (hn2.trans (ENNReal.ofReal_le_ofReal hb2)), ?_⟩
  rw [const_diff K H Fd F hT hB hA hL hW X hDep hCk]
  have hG := (YMFlow.M2.Proofs.LocalCoeff.Good.nonConst (Lib.Poly.Ploc_good K H Fd F hT hB hA X hDep hCk m i j).1).mono hj
  have h3 := (hch (m + i) 1 _ hG.1 hG.2.1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hn2)).1
  have h4 : |constTerm (Lib.Poly.Tm K H n Fd.W (m + i) (nonConst (Ploc K H n Fd.W Fd.a m F i j)))| ≤
      C₄ * (A * Real.exp (-(r₁ * i))) :=
    Lib.Poly.abs_const_le (by positivity) (h3.trans (Lib.Misc.ofReal_mul_le hC₄ le_rfl hn2))
  have h5 := Lib.Poly.abs_const_le (by positivity) (hD m i)
  refine (abs_add_le _ _).trans ((add_le_add h4 h5).trans ?_)
  nlinarith [mul_le_mul_of_nonneg_left e1 (mul_nonneg hC₄ hA0), mul_le_mul_of_nonneg_left e2 hK']

theorem bd_all (hT : Lib.Poly.TPF N) (hB : FormalZ.PartBound K) (hA : FormalZ.PartAlg K) (hL : FormalZ.PartLin K)
    (hW : FormalZ.PartWick K) (hMS : ManySteps.Stmt N ε K) (X : Finset (Link ℤ))
    (hDep : DependsOn F (X : Set (Link ℤ))) (hCk : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) F X) :
    ∀ j, j ≤ n → BdJ K H Fd F j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    exact bd_step K H Fd F hT hB hA hL hW hMS X hDep hCk hj fun j' hj' => ih j' hj' (by omega)

end YMFlow.M2.Proofs.LocalCoeff
