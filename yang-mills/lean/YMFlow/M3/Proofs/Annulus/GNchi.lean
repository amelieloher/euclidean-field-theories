module

public import YMFlow.M3.Proofs.Annulus.GDot3

/-!
# l.annulus, helper: the continuum side of the ghost graphs with `𝒩^χ` (B:946-955)

`fN1`, `fN2`: the continuum loops with `N̊^χ` at the first and the second slot; `BdR (-4)`, support in
`R ≤ |y| ≤ 2R`, integrable; `2Σ_{ad}fN1 = 𝔑_y((N̊^χ)*,G̊,N̊)`, `2Σ_{ad}fN2 = 𝔑_y(N̊*,G̊,N̊^χ)`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Annulus

open YMFlow YMFlow.Lib.SUChart MeasureTheory
open YMFlow.Lib.Ward (T3 tT)

variable {N : ℕ} {χ : ℝ → ℝ}

lemma chiBr_on (hχ : IsCutoff χ) {R : ℝ} (hR : 0 < R) {q : ℕ} (hq : q ≠ 0) {x : Dir → ℝ} (h : chiBr χ R q x ≠ 0) :
    R ≤ enorm4 x ∧ enorm4 x ≤ 2 * R := by
  by_contra hc
  rw [not_and_or, not_le, not_le] at hc
  apply h
  by_cases hx : x = 0
  · have : esq (0 : Dir → ℝ) = 0 := by simp [esq]
    simp [chiBr, hx, this, zero_pow hq]
  rcases hc with hc | hc
  · exact chiBr_off hχ hR hq (Or.inl ⟨hx, hc⟩)
  · exact chiBr_off hχ hR hq (Or.inr hc)

lemma NchiCirc_zero {X : Lie N} {R : ℝ} {y : Dir → ℝ} (h1 : chiBr χ R 1 y = 0) (h2 : chiBr χ R 2 y = 0) (t : ℝ)
    (a : Dir) : NchiCirc χ X t R a y = 0 := by
  simp only [NchiCirc, h1, h2, mul_zero, add_zero, zero_mul, zero_div, zero_smul, sub_zero, smul_zero]

lemma NchiCirc_supp (hχ : IsCutoff χ) {X : Lie N} {R : ℝ} (hR : 0 < R) {y : Dir → ℝ}
    (h : ¬(R ≤ enorm4 y ∧ enorm4 y ≤ 2 * R)) (t : ℝ) (a : Dir) : NchiCirc χ X t R a y = 0 := by
  refine NchiCirc_zero ?_ ?_ t a
  · by_contra h1; exact h (chiBr_on hχ hR one_ne_zero h1)
  · by_contra h1; exact h (chiBr_on hχ hR two_ne_zero h1)

lemma cline_Nchi (hχ : IsCutoff χ) (X : Lie N) (a : Dir) : CLine 3 (fun t R y => NchiCirc χ X t R a y) :=
  cline_of (fun t _ w hR _ => NchiCirc_scale χ X t hR a w) fun R _ _ hp => sm_NchiCirc hχ.1 X R a hp

lemma cline_Nchi_neg (hχ : IsCutoff χ) (X : Lie N) (a : Dir) : CLine 3 (fun t R y => NchiCirc χ X t R a (-y)) := by
  refine cline_of (fun t R w hR hw => ?_) fun R hR p hp => ?_
  · rw [← smul_neg]; exact NchiCirc_scale χ X t hR a (-w)
  · have h := sm_NchiCirc hχ.1 X R a (p := (p.1, p.2.1, -p.2.2)) (neg_ne_zero.2 hp)
    exact h.comp (g := fun q : P3 => (q.1, q.2.1, -q.2.2)) (by fun_prop) rfl

/-- The lines `G̊_R`, `N̊_R`, `N̊^χ`. -/
def LGc (X : Lie N) : Dir → Dir → ℝ → ℝ → (Dir → ℝ) → LieEnd N := fun a d t R y => Gcirc X t R a d y
def LNc (X : Lie N) : Dir → ℝ → ℝ → (Dir → ℝ) → LieEnd N := fun a t R y => Ncirc X t R a y
def LNchi (χ : ℝ → ℝ) (X : Lie N) : Dir → ℝ → ℝ → (Dir → ℝ) → LieEnd N := fun a t R y => NchiCirc χ X t R a y

/-- The continuum loop with `N̊^χ` at the first slot. -/
def fN1 (χ : ℝ → ℝ) (X : Lie N) (a d : Dir) (R : ℝ) (y : Dir → ℝ) : ℝ :=
  taylorCoeff 2 (gGen (LGc X) (LNc X) (LNchi χ X) R a d y)

/-- The continuum loop with `N̊^χ` at the second slot. -/
def fN2 (χ : ℝ → ℝ) (X : Lie N) (a d : Dir) (R : ℝ) (y : Dir → ℝ) : ℝ :=
  taylorCoeff 2 (gGen (LGc X) (LNchi χ X) (LNc X) R a d y)

lemma bdR_fN1 (hχ : IsCutoff χ) (X : Lie N) (a d : Dir) : BdR (OA (1 / 8) 8) (-4) 0 (fN1 χ X a d) :=
  (bdR_gGen (L1 := LNchi χ X) (cline_Gcirc X a d) (cline_Ncirc X d) (cline_Nchi_neg hχ X a)).of_eq (by norm_num)

lemma bdR_fN2 (hχ : IsCutoff χ) (X : Lie N) (a d : Dir) : BdR (OA (1 / 8) 8) (-4) 0 (fN2 χ X a d) :=
  (bdR_gGen (L1 := LNc X) (L2 := LNchi χ X) (cline_Gcirc X a d) (cline_Nchi hχ X d)
    (cline_Ncirc_neg X a)).of_eq (by norm_num)

lemma fN1_supp (hχ : IsCutoff χ) (X : Lie N) (a d : Dir) {R : ℝ} (hR : 0 < R) {y : Dir → ℝ}
    (h : fN1 χ X a d R y ≠ 0) : R ≤ enorm4 y ∧ enorm4 y ≤ 2 * R := by
  by_contra hc
  apply h
  have hc' : ¬(R ≤ enorm4 (-y) ∧ enorm4 (-y) ≤ 2 * R) := by rwa [YMFlow.Lib.Taylor.enorm4_neg]
  have e0 : gGen (LGc X) (LNc X) (LNchi χ X) R a d y = fun _ => 0 := funext fun t => by
    simp only [gGen, LNchi, NchiCirc_supp hχ hR hc' t a, Matrix.trace_zero, mul_zero,
      Finset.sum_const_zero]
  simp only [fN1, e0]
  exact YMFlow.Lib.Taylor.taylorCoeff_zero_fun 2

lemma fN2_supp (hχ : IsCutoff χ) (X : Lie N) (a d : Dir) {R : ℝ} (hR : 0 < R) {y : Dir → ℝ}
    (h : fN2 χ X a d R y ≠ 0) : R ≤ enorm4 y ∧ enorm4 y ≤ 2 * R := by
  by_contra hc
  apply h
  have e0 : gGen (LGc X) (LNchi χ X) (LNc X) R a d y = fun _ => 0 := funext fun t => by
    simp only [gGen, LNchi, NchiCirc_supp hχ hR hc t d, Matrix.zero_mul, Matrix.trace_zero,
      mul_zero, Finset.sum_const_zero]
  simp only [fN2, e0]
  exact YMFlow.Lib.Taylor.taylorCoeff_zero_fun 2

lemma fN1_int (hχ : IsCutoff χ) (X : Lie N) (a d : Dir) {R : ℝ} (hR : 32 ≤ R) : Integrable (fN1 χ X a d R) :=
  int_of_bdR (bdR_fN1 hχ X a d) hR fun y hy => by
    have := fN1_supp hχ X a d (by linarith) hy
    exact ⟨by linarith, by linarith⟩

lemma fN2_int (hχ : IsCutoff χ) (X : Lie N) (a d : Dir) {R : ℝ} (hR : 32 ≤ R) : Integrable (fN2 χ X a d R) :=
  int_of_bdR (bdR_fN2 hχ X a d) hR fun y hy => by
    have := fN2_supp hχ X a d (by linarith) hy
    exact ⟨by linarith, by linarith⟩

lemma fN1_ident (X : Lie N) (R : ℝ) (y : Dir → ℝ) :
    Ngraph y (fun t => NchiStar χ X t R) (fun t => Gcirc X t R) (fun t => Ncirc X t R) =
      2 * ∑ a, ∑ d, fN1 χ X a d R y := by
  simp only [fN1]
  rw [gGen_ident]
  rfl

lemma fN2_ident (X : Lie N) (R : ℝ) (y : Dir → ℝ) :
    Ngraph y (fun t => NcircStar X t R) (fun t => Gcirc X t R) (fun t => NchiCirc χ X t R) =
      2 * ∑ a, ∑ d, fN2 χ X a d R y := by
  simp only [fN2]
  rw [gGen_ident]
  congr 1
  funext t i y
  exact (Ncirc_neg_T X t R i y).symm

/-- The integral of a graph `2Σ_{ad}f_{ad}` as the sum over the configurations. -/
lemma int_graph {f : Dir → Dir → (Dir → ℝ) → ℝ} (hf : ∀ a d, Integrable (f a d)) :
    Integrable (fun y => 2 * ∑ a, ∑ d, f a d y) ∧
    ∫ y, 2 * ∑ a, ∑ d, f a d y = (1 / 2 : ℝ) * ∑ s : Dir × Dir × Bool × Bool, ∫ y, f s.1 s.2.1 y := by
  refine ⟨(integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun d _ => hf a d).const_mul 2, ?_⟩
  rw [integral_const_mul, integral_finsetSum _ fun a _ => integrable_finsetSum _ fun d _ => hf a d,
    sum_s_eq (fun a d => ∫ y, f a d y)]
  simp only [integral_finsetSum _ fun d _ => hf _ d]
  ring

end YMFlow.M3.Proofs.Annulus
