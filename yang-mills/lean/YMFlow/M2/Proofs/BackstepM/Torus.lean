module

public import YMFlow.Lib.Graphs.Graphs05
public import YMFlow.Lib.Poly.Poly04
public import YMFlow.M2.Proofs.BackstepM.Local
public import YMFlow.M2.Proofs.BackstepM.PolyBd

/-!
# BackstepM, helper: from the torus to `ℤ⁴` (Step 3)

The formal averages of `f̃` on the torus at the coarse field `B` against those of `f` on `ℤ⁴` at a field `A`
which agrees with `B` on the box of radius `R` (12:167-177):
* `freeHat b R`, the links of `bY` outside the tree; `⟨zres freeHat Q⟩_j = ⟨zres (hatLinks) Q⟩_j`, because the
  fine field vanishes on the tree;
* `torus_to_Z`: `|⟨f̃⟩^T_j(B) - ⟨f⟩_j^{(m')}(A)| ≤ C (e^{-c L_f} + e^{-c R}) (1 + ρ)^{D+j}` for `‖f‖°_ν ≤ 1` and
  `|A|, |B| ≤ ρ`.
-/

public section

namespace YMFlow.M2.Proofs.BackstepM

open YMFlow M2 YMFlow.Lib.Poly YMFlow.Lib.Misc
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- The links of the cells of the cube of radius `R` which are not in the tree. -/
@[expose] noncomputable def freeHat (b R : ℕ) : Finset (Link ℤ) := by
  classical exact (hatLinks b R).filter fun e => ¬ inTree b e

theorem mem_freeHat {b R : ℕ} {e : Link ℤ} : e ∈ freeHat b R ↔ HatLink b R e ∧ ¬ inTree b e := by
  classical
  unfold freeHat
  rw [Finset.mem_filter, mem_hatLinks]

theorem toFine_zres (b R : ℕ) (Q : ZPoly N) :
    (zres (freeHat b R) Q).toFine b = (zres (hatLinks b R) Q).toFine b := by
  funext d s
  unfold ZPoly.toFine fineSlots
  split_ifs with h
  · simp only [zres]
    refine if_congr (forall_congr' fun i => ?_) rfl rfl
    rw [mem_freeHat, mem_hatLinks]
    exact and_iff_left (((s i).1.getLeft (h i)).2)
  · rfl

theorem avgLevel_zres {c : ℝ} {Cj : ℕ → ℝ} (H : HaarChart N) (n : ℕ)
    (W : ℕ → Fin (n + 1) → LocalAction N c Cj) (m' R : ℕ) (Q : ZPoly N) (j : ℕ) :
    avgLevel K H n W m' (zres (freeHat K.b R) Q) j = avgLevel K H n W m' (zres (hatLinks K.b R) Q) j := by
  unfold avgLevel
  rw [toFine_zres]

/-- The formal average is homogeneous. -/
theorem formalAvgT_const_mul {Lc Lf : ℕ+} (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ)
    (J : Link (Torus Lf) → Link (Torus Lc) → ℝ)
    (Y : ℕ → Field (Torus Lf) (Lie N) → Field (Torus Lc) (Lie N) → ℝ) (a : ℝ)
    (f : Field (Torus Lf) (Lie N) → Field (Torus Lc) (Lie N) → ℝ) (j : ℕ) (B : Field (Torus Lc) (Lie N)) :
    formalAvgT Γ J Y (fun A B => a * f A B) j B = a * formalAvgT Γ J Y f j B := by
  have hnum : ∀ k, formalNum Γ J Y (fun A B => a * f A B) k B = a * formalNum Γ J Y f k B := by
    intro k
    unfold formalNum sumCompositions gaussExpT
    simp only [mul_assoc, MeasureTheory.integral_const_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> ring
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rw [formalAvgT_eq, formalAvgT_eq, hnum, mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [ih i (Finset.mem_range.1 hi)]
    ring

/-- The value of the local polynomial of `f̃` at every fine field. -/
theorem localEval_locPoly {b : ℕ} {Lc Lf : ℕ+} (h : (Lf : ℕ) = b * Lc) {ν : ℝ} (hν : 0 ≤ ν) (R : ℕ)
    {Q : ZPoly N} {D : ℕ} (hd : Q.DegLE D) (hS : Q.IsSymm) (hQ : ZPoly.wnorm ν Q ≤ 1)
    (A : Field (Torus Lf) (Lie N)) (B : Field (Torus Lc) (Lie N)) :
    localEval (locPoly b Lc Lf (freeHat b R) Q hd hS) A B =
      (((N : ℝ) ^ 2 - 1) ^ D)⁻¹ * (zres (freeHat b R) Q).eval (periodic Lf A) := by
  classical
  set A' : Field (Torus Lf) (Lie N) := fun e => if inTreeT b e then 0 else A e with hA'
  have h1 := (locPoly_spec h hν (freeHat b R) hd hS hQ).2.2 A' B fun e he => by simp [hA', he]
  have h2 : localEval (locPoly b Lc Lf (freeHat b R) Q hd hS) A' B =
      localEval (locPoly b Lc Lf (freeHat b R) Q hd hS) A B := by
    unfold localEval
    congr 2
    funext v
    rcases v with p | p
    · simp [LocalVar.val, hA', p.1.2]
    · rfl
  rw [← h2, h1]
  congr 1
  refine eval_zres_congr _ _ fun e he => ?_
  have h3 : ¬ inTreeT b (projLink Lf e) := fun hh =>
    (mem_freeHat.1 he).2 ((YMFlow.Lib.Graphs.inTreeT_projLink_iff ⟨_, h⟩ e).1 hh)
  simp [periodic, hA', h3]

/-- **From the torus to `ℤ⁴`** (12:167-177). -/
theorem torus_to_Z (hB : FormalZ.PartBound K) (hAl : FormalZ.PartAlg K) (hL : FormalZ.PartLin K)
    (hFT : FormalTorus.PartBound N ε K) (n : ℕ) (Fd : PertFlow K n) (D j : ℕ) {ν : ℝ} (hν : 0 < ν) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ (H : HaarChart N) (m' : ℕ) (Lc Lf : ℕ+) (Q : ZPoly N)
      (B : Field (Torus Lc) (Lie N)) (A : Field ℤ (Lie N)) (ρ : ℝ) (R : ℕ), (Lf : ℕ) = K.b * Lc →
      Q.DegLE D → Q.IsSymm → ZPoly.wnorm ν Q ≤ 1 → 0 ≤ ρ → (∀ e, ‖B e‖ ≤ ρ) → (∀ e, ‖A e‖ ≤ ρ) →
      (∀ e, InBox R e → A e = periodic Lc B e) →
      |formalAvgT (gammaT K.params Lc Lf (Kseq K.params m')) (jmapT K.params Lc Lf (Kseq K.params m'))
          (fun i => torusYj K (Fd.W m') H i)
          (fun A _ => ZPoly.eval (zres (freeHat K.b R) Q) (periodic Lf A)) j B -
        (avgLevel K H n Fd.W m' Q j).eval A| ≤
        C * (Real.exp (-(c * (Lf : ℝ))) + Real.exp (-(c * (R : ℝ)))) * (1 + ρ) ^ (D + j) := by
  obtain ⟨c, C, hc, hT⟩ := hFT n Fd D j ν hν
  obtain ⟨ν', C', hν', hZ⟩ := hB n Fd D j (ν / 2) (half_pos hν)
  set c₀ := min c (min (ν / 2) ν')
  have hc₀ : 0 < c₀ := by positivity
  refine ⟨c₀, |C| + 3 * |C'|, hc₀, by positivity, ?_⟩
  intro H m' Lc Lf Q B A ρ R hLf hd hS hQ hρ hBρ hAρ hAB
  set X := hatLinks K.b R
  set f := zres (freeHat K.b R) Q
  have hfd : f.DegLE D := zres_degLE _ hd
  have hfn : ZPoly.wnorm ν f ≤ 1 := (wnorm_zres_le _ Q ν).trans hQ
  have h1 := (hT H m' Lc Lf f B ρ hLf hfd hfn hρ hBρ).2.2
  set Bp := periodic Lc B
  have hBp : ∀ e, ‖Bp e‖ ≤ ρ := fun e => hBρ _
  have hQ2 : ZPoly.wnorm (ν / 2) Q ≤ 1 := (YMFlow.Lib.Poly.wnorm_mono (by linarith) Q).trans hQ
  have hne : ∀ {G : ZPoly N} {ν : ℝ}, ZPoly.wnorm ν G ≤ 1 → ZPoly.wnorm ν G ≠ ⊤ :=
    fun h => ne_top_of_le_ne_top ENNReal.one_ne_top h
  -- the tail
  have hXd : (zres X Q).DegLE D := zres_degLE _ hd
  have hXn : ZPoly.wnorm (ν / 2) (zres X Q) ≤ 1 := (wnorm_zres_le X Q _).trans hQ2
  set T := Q - zres X Q
  have hTd : T.DegLE D := fun l hl => by simp [T, hd l hl, hXd l hl]
  have hTn : ZPoly.wnorm (ν / 2) T ≤ ENNReal.ofReal (Real.exp (-(ν / 2 * R))) := by
    refine (wnorm_sub_zres_le X Q (by linarith : ν / 2 ≤ ν)
      fun l es h => radius_of_not_hatLinks K.b_pos es h).trans ?_
    rw [show ν - ν / 2 = ν / 2 by ring]
    exact mul_le_of_le_one_right' hQ
  have hTtop : ZPoly.wnorm (ν / 2) T ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hTn
  have hadd := hL n Fd H m' (zres X Q) T D j (ν / 2) (half_pos hν) hXd hTd (hne hXn) hTtop
  rw [show zres X Q + T = Q by simp [T]] at hadd
  -- the three values
  set G := avgLevel K H n Fd.W m' Q j
  set GT := avgLevel K H n Fd.W m' T j
  have hGd : G.DegLE (D + j) := (hAl _ _ n Fd.W H m' Q D j).1 hd
  have hGS : G.IsSymm := (hAl _ _ n Fd.W H m' Q D j).2.2.2
  have hGTd : GT.DegLE (D + j) := (hAl _ _ n Fd.W H m' T D j).1 hTd
  have hGTS : GT.IsSymm := (hAl _ _ n Fd.W H m' T D j).2.2.2
  have hC'le : ENNReal.ofReal C' ≤ ENNReal.ofReal |C'| := ENNReal.ofReal_le_ofReal (le_abs_self _)
  have hGn : ZPoly.wnorm ν' G ≤ ENNReal.ofReal |C'| :=
    (hZ H m' Q hd).trans ((mul_le_of_le_one_right' hQ2).trans hC'le)
  have hGTn : ZPoly.wnorm ν' GT ≤ ENNReal.ofReal (|C'| * Real.exp (-(ν / 2 * R))) := by
    rw [ENNReal.ofReal_mul (abs_nonneg _)]
    exact (hZ H m' T hTd).trans (mul_le_mul' hC'le hTn)
  have hsplit : (avgLevel K H n Fd.W m' f j).eval Bp = G.eval Bp - GT.eval Bp := by
    have hG0 : avgLevel K H n Fd.W m' f j = G - GT := by
      rw [show avgLevel K H n Fd.W m' f j = _ from avgLevel_zres H n Fd.W m' R Q j, hadd]
      exact (add_sub_cancel_right _ _).symm
    rw [hG0]
    exact zeval_sub hGd hGTd hν'.le (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hGn)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hGTn) hBp
  have h2 := zeval_le hGTd hGTS hν'.le (by positivity) hGTn hBp
  have h3 := zeval_box_diff hGd hGS hν'.le (abs_nonneg C') hGn hBp hAρ fun e he => (hAB e he).symm
  rw [hsplit] at h1
  -- the exponentials
  have hP : 0 ≤ (1 + ρ) ^ (D + j) := by positivity
  have hLf0 : (0 : ℝ) ≤ (Lf : ℝ) := Nat.cast_nonneg _
  have hR0 : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg _
  have i1 : Real.exp (-(c * (Lf : ℝ))) ≤ Real.exp (-(c₀ * (Lf : ℝ))) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hLf0))
  have i2 : Real.exp (-(ν / 2 * R)) ≤ Real.exp (-(c₀ * (R : ℝ))) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right
      ((min_le_right _ _).trans (min_le_left _ _)) hR0))
  have i3 : Real.exp (-(ν' * R)) ≤ Real.exp (-(c₀ * (R : ℝ))) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right
      ((min_le_right _ _).trans (min_le_right _ _)) hR0))
  set u := Real.exp (-(c₀ * (Lf : ℝ)))
  set v := Real.exp (-(c₀ * (R : ℝ)))
  have hu : 0 ≤ u := (Real.exp_pos _).le
  have hv : 0 ≤ v := (Real.exp_pos _).le
  have j1 : C * Real.exp (-(c * (Lf : ℝ))) * (1 + ρ) ^ (D + j) ≤ |C| * u * (1 + ρ) ^ (D + j) :=
    mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_left i1 (abs_nonneg C))) hP
  have j2 : |C'| * Real.exp (-(ν / 2 * R)) * (1 + ρ) ^ (D + j) ≤ |C'| * v * (1 + ρ) ^ (D + j) := by
    gcongr
  have j3 : 2 * (|C'| * Real.exp (-(ν' * R))) * (1 + ρ) ^ (D + j) ≤
      2 * (|C'| * v) * (1 + ρ) ^ (D + j) := by gcongr
  have k1 : 0 ≤ |C| * v * (1 + ρ) ^ (D + j) := by positivity
  have k2 : 0 ≤ 3 * |C'| * u * (1 + ρ) ^ (D + j) := by positivity
  have hfin := abs_add_three (formalAvgT (gammaT K.params Lc Lf (Kseq K.params m'))
      (jmapT K.params Lc Lf (Kseq K.params m')) (fun i => torusYj K (Fd.W m') H i)
      (fun A _ => ZPoly.eval f (periodic Lf A)) j B - (G.eval Bp - GT.eval Bp)) (-GT.eval Bp)
      (G.eval Bp - G.eval A)
  rw [abs_neg] at hfin
  refine le_trans (le_of_eq (by congr 1; ring)) (hfin.trans ?_)
  calc _ ≤ |C| * u * (1 + ρ) ^ (D + j) + |C'| * v * (1 + ρ) ^ (D + j) +
        2 * (|C'| * v) * (1 + ρ) ^ (D + j) := by
        refine add_le_add (add_le_add (h1.trans j1) (h2.trans j2)) (h3.trans j3)
    _ ≤ _ := by nlinarith

end YMFlow.M2.Proofs.BackstepM
