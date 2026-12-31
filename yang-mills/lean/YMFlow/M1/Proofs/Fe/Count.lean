module

public import YMFlow.M1.Defs.Torus
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Exp
public import YMFlow.Lib.Graphs.Graphs01

public section

namespace YMFlow.M1.Fe

open YMFlow

theorem coarse_inj {b : ℕ} {Lc Lf : ℕ+} (hb : 0 < b) (h : (Lf : ℕ) = b * Lc) :
    Function.Injective fun t : Torus Lc => (((b * t.val : ℕ)) : Torus Lf) := by
  intro t t' htt
  have hlt : ∀ t : Torus Lc, b * t.val < (Lf : ℕ) := fun t => by
    rw [h]; exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt t) hb
  have := congrArg ZMod.val htt
  simp only [ZMod.val_natCast, Nat.mod_eq_of_lt (hlt t), Nat.mod_eq_of_lt (hlt t')] at this
  exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left hb this)

theorem sum_zmod_le {b : ℕ} {Lc Lf : ℕ+} (hb : 0 < b) (h : (Lf : ℕ) = b * Lc) {c : ℝ} (hc : 0 < c)
    (x : Torus Lf) :
    ∑ t : Torus Lc, Real.exp (-(c * (CoordAbs.cabs (x - (((b * t.val : ℕ)) : Torus Lf)) : ℝ))) ≤
      Lib.Graphs.B1 c := by
  classical
  set φ : Torus Lc → ℤ := fun t => ZMod.valMinAbs (x - (((b * t.val : ℕ)) : Torus Lf)) with hφ
  have hinj : Function.Injective φ := by
    intro t t' htt
    have := ZMod.valMinAbs_inj.mp htt
    exact coarse_inj hb h (sub_right_injective this)
  have hcabs : ∀ t, ((CoordAbs.cabs (x - (((b * t.val : ℕ)) : Torus Lf)) : ℕ) : ℝ) = |((φ t : ℤ) : ℝ)| := by
    intro t
    show (((ZMod.valMinAbs (x - (((b * t.val : ℕ)) : Torus Lf))).natAbs : ℕ) : ℝ) = _
    rw [Nat.cast_natAbs, Int.cast_abs]
  simp_rw [hcabs]
  rw [← Finset.sum_image (f := fun n : ℤ => Real.exp (-(c * |(n : ℝ)|))) (s := Finset.univ)
    (g := φ) (fun a _ b _ hab => hinj hab)]
  exact (Lib.Graphs.summable_B1 hc).sum_le_tsum _ fun n _ => (Real.exp_pos _).le

theorem sum_pt_le {b : ℕ} {Lc Lf : ℕ+} (hb : 0 < b) (h : (Lf : ℕ) = b * Lc) {c : ℝ} (hc : 0 < c)
    (x : Pt (Torus Lf)) :
    ∑ y : Pt (Torus Lc), Real.exp (-(c * (pdist x (coarsePt h y) : ℝ))) ≤ Lib.Graphs.B1 (c / 4) ^ 4 := by
  classical
  have h1 : ∀ y : Pt (Torus Lc), Real.exp (-(c * (pdist x (coarsePt h y) : ℝ))) ≤
      ∏ i : Dir, Real.exp (-(c / 4 * (CoordAbs.cabs (x i - coarsePt h y i) : ℝ))) := fun y => by
    rw [← Real.exp_sum]
    refine Real.exp_le_exp.mpr ?_
    have h4 : ∑ i : Dir, (CoordAbs.cabs (x i - coarsePt h y i) : ℝ) ≤
        4 * (pdist x (coarsePt h y) : ℝ) := by
      have : ∑ i : Dir, CoordAbs.cabs (x i - coarsePt h y i) ≤ 4 * pdist x (coarsePt h y) := by
        have := Finset.sum_le_card_nsmul (Finset.univ : Finset Dir)
          (fun i => CoordAbs.cabs (x i - coarsePt h y i)) (pdist x (coarsePt h y))
          (fun i _ => Finset.le_sup (f := fun i => CoordAbs.cabs (x i - coarsePt h y i))
            (Finset.mem_univ i))
        simpa [mul_comm] using this
      exact_mod_cast this
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum, neg_le_neg_iff]
    nlinarith
  refine (Finset.sum_le_sum fun y _ => h1 y).trans ?_
  have h2 := Finset.sum_prod_piFinset (Finset.univ : Finset (Torus Lc)) (ι := Dir)
    (fun (i : Dir) (t : Torus Lc) =>
      Real.exp (-(c / 4 * (CoordAbs.cabs (x i - (((b * t.val : ℕ)) : Torus Lf)) : ℝ))))
  rw [Fintype.piFinset_univ] at h2
  refine le_trans (le_of_eq ?_) (le_trans (le_of_eq h2) ?_)
  · rfl
  · refine (Finset.prod_le_prod (fun i _ => Finset.sum_nonneg fun t _ => (Real.exp_pos _).le)
      (fun i _ => sum_zmod_le hb h (by positivity) (x i))).trans ?_
    simp

theorem jmap_rowsum (p : BlockParams) (Lc Lf : ℕ+) (K : Kern) (h : (Lf : ℕ) = p.b * Lc) {c C : ℝ}
    (hb : 0 < p.b) (hc : 0 < c)
    (hJ : ∀ e f, |jmapT p Lc Lf K e f| ≤ C * Real.exp (-(c * (pdist e.1 (coarsePt h f.1) : ℝ))))
    (e : Link (Torus Lf)) : ∑ f : Link (Torus Lc), |jmapT p Lc Lf K e f| ≤ 4 * |C| * Lib.Graphs.B1 (c / 4) ^ 4 := by
  classical
  have h1 : ∀ f : Link (Torus Lc), |jmapT p Lc Lf K e f| ≤
      |C| * Real.exp (-(c * (pdist e.1 (coarsePt h f.1) : ℝ))) := fun f =>
    (hJ e f).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)
  rw [Fintype.sum_prod_type]
  calc ∑ y : Pt (Torus Lc), ∑ i : Dir, |jmapT p Lc Lf K e (y, i)|
      ≤ ∑ y : Pt (Torus Lc), ∑ i : Dir, |C| * Real.exp (-(c * (pdist e.1 (coarsePt h y) : ℝ))) :=
        Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun i _ => h1 (y, i)
    _ = 4 * (|C| * ∑ y : Pt (Torus Lc), Real.exp (-(c * (pdist e.1 (coarsePt h y) : ℝ)))) := by
        simp [Finset.sum_const, Finset.mul_sum]
    _ ≤ 4 * (|C| * Lib.Graphs.B1 (c / 4) ^ 4) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sum_pt_le hb h hc e.1)
          (abs_nonneg _)) (by norm_num)
    _ = _ := by ring

end YMFlow.M1.Fe
