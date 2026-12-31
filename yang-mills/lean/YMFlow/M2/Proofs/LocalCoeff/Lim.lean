module

public import YMFlow.M2.Proofs.LocalCoeff.Conv
public import YMFlow.Lib.Poly.PJ2
public import YMFlow.Lib.Poly.PJ3
public import YMFlow.Lib.Taylor.Taylor03
import YMFlow.Lib.Taylor.Taylor23

/-!
# l.localcoeff: convergence in `‖·‖°_ν` (for (iii), 12:310-316)

`Cvg ν R L`: `‖R_m - L‖°_ν → 0`. Stable under sums, under `dsc` with convergent bounded factors
(`Cvg.scale`), and under maps bounded on the differences (`Cvg.of_bound`). A limit of symmetric polynomials of
degree at most `D` may be taken symmetric of degree at most `D` (`limit_good`: truncate, and the kernels
converge pointwise, `ofReal_abs_le_wnorm`). `CvgEx R`: `R` converges to a good limit of finite norm.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.LocalCoeff

open YMFlow Finset Filter M2
open scoped ENNReal Topology

variable {N : ℕ}

/-- `‖R_m - L‖°_ν → 0`. -/
def Cvg (ν : ℝ) (R : ℕ → ZPoly N) (L : ZPoly N) : Prop :=
  Tendsto (fun m => ZPoly.wnorm ν (R m - L)) atTop (𝓝 0)

theorem tendsto_zero_of_le {x y : ℕ → ℝ≥0∞} (hy : Tendsto y atTop (𝓝 0)) (h : ∀ᶠ m in atTop, x m ≤ y m) :
    Tendsto x atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hy (Eventually.of_forall fun _ => zero_le) h

theorem Cvg.mono {ν ν' : ℝ} {R : ℕ → ZPoly N} {L : ZPoly N} (h : Cvg ν R L) (hν : ν' ≤ ν) : Cvg ν' R L :=
  tendsto_zero_of_le h (Eventually.of_forall fun _ => Lib.Poly.wnorm_mono hν _)

theorem Cvg.const (ν : ℝ) (L : ZPoly N) : Cvg ν (fun _ => L) L := by
  unfold Cvg; simp only [sub_self, Lib.Poly.wnorm_zero]; exact tendsto_const_nhds

theorem Cvg.add {ν : ℝ} {R R' : ℕ → ZPoly N} {L L' : ZPoly N} (h : Cvg ν R L) (h' : Cvg ν R' L') :
    Cvg ν (fun m => R m + R' m) (L + L') := by
  have h2 : Tendsto (fun m => ZPoly.wnorm ν (R m - L) + ZPoly.wnorm ν (R' m - L')) atTop (𝓝 0) := by
    simpa using Filter.Tendsto.add h h'
  refine tendsto_zero_of_le h2 (Eventually.of_forall fun m => ?_)
  rw [show R m + R' m - (L + L') = (R m - L) + (R' m - L') by abel]
  exact Lib.Poly.wnorm_add_le _ _ _

theorem Cvg.of_bound {ν ν' C : ℝ} {R : ℕ → ZPoly N} {L g : ZPoly N} (T : ℕ → ZPoly N → ZPoly N)
    (h : Cvg ν R L) (hlin : ∀ᶠ m in atTop, T m (R m) - T m L = T m (R m - L))
    (hb : ∀ᶠ m in atTop, ZPoly.wnorm ν' (T m (R m - L)) ≤ ENNReal.ofReal C * ZPoly.wnorm ν (R m - L))
    (hL : Cvg ν' (fun m => T m L) g) : Cvg ν' (fun m => T m (R m)) g := by
  have h2 : Tendsto (fun m => ENNReal.ofReal C * ZPoly.wnorm ν (R m - L) +
      ZPoly.wnorm ν' (T m L - g)) atTop (𝓝 0) := by
    simpa using (ENNReal.Tendsto.const_mul h (Or.inr ENNReal.ofReal_ne_top)).add hL
  refine tendsto_zero_of_le h2 ?_
  filter_upwards [hlin, hb] with m h1 h2
  rw [show T m (R m) - g = (T m (R m) - T m L) + (T m L - g) by abel, h1]
  exact (Lib.Poly.wnorm_add_le _ _ _).trans (add_le_add h2 le_rfl)

theorem Cvg.scale {ν B : ℝ} {D : ℕ} {R : ℕ → ZPoly N} {L : ZPoly N} (h : Cvg ν R L)
    (hRD : ∀ m, (R m).DegLE D) (hLD : L.DegLE D) (hL : ZPoly.wnorm ν L ≠ ⊤) {f : ℕ → ℕ → ℝ} {f' : ℕ → ℝ}
    (hf : ∀ d ≤ D, Tendsto (fun m => f m d) atTop (𝓝 (f' d))) (hB : ∀ m, ∀ d ≤ D, |f m d| ≤ B) :
    Cvg ν (fun m => Lib.Poly.dsc (f m) (R m)) (Lib.Poly.dsc f' L) := by
  have hy : Tendsto (fun m => ∑ d ∈ range (D + 1), |f m d - f' d|) atTop (𝓝 0) := by
    have := tendsto_finsetSum (range (D + 1)) fun d hd =>
      ((hf d (Nat.lt_succ_iff.1 (mem_range.1 hd))).sub_const (f' d)).abs
    simpa using this
  have h2 : Tendsto (fun m => ENNReal.ofReal B * ZPoly.wnorm ν (R m - L) +
      ENNReal.ofReal (∑ d ∈ range (D + 1), |f m d - f' d|) * ZPoly.wnorm ν L) atTop (𝓝 0) := by
    have t1 := ENNReal.Tendsto.const_mul h (Or.inr ENNReal.ofReal_ne_top) (a := ENNReal.ofReal B)
    have t2 := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal hy) (Or.inr hL) (b := ZPoly.wnorm ν L)
    simpa using t1.add t2
  refine tendsto_zero_of_le h2 (Eventually.of_forall fun m => ?_)
  have e : Lib.Poly.dsc (f m) (R m) - Lib.Poly.dsc f' L = Lib.Poly.dsc (f m) (R m - L) + Lib.Poly.dsc (f m - f') L := by
    rw [Lib.Poly.dsc_sub, ← dsc_sub_left]; abel
  rw [e]
  refine (Lib.Poly.wnorm_add_le _ _ _).trans (add_le_add (Lib.Poly.wnorm_dsc_le (fun d hd => by simp [hRD m d hd, hLD d hd])
    (hB m) ν) (Lib.Poly.wnorm_dsc_le hLD (fun d hd => ?_) ν))
  exact single_le_sum (f := fun d => |f m d - f' d|) (fun _ _ => abs_nonneg _)
    (mem_range.2 (Nat.lt_succ_of_le hd))

/-! ## Good limits -/

theorem ofReal_abs_le_wnorm {ν : ℝ} (hν : 0 ≤ ν) (X : ZPoly N) (d : ℕ) (s : Fin d → Lib.Taylor.Slot N) :
    ENNReal.ofReal |X d s| ≤ ZPoly.wnorm ν X := by
  unfold ZPoly.wnorm
  refine le_trans ?_ (ENNReal.le_tsum d)
  refine le_trans ?_ (ENNReal.le_tsum (fun i => (s i).1))
  refine le_trans ?_ (le_mul_of_one_le_left zero_le (by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by positivity))))
  rw [← ENNReal.ofReal_coe_nnreal, coe_nnnorm]
  exact ENNReal.ofReal_le_ofReal (Lib.Poly.coef_le_toForm (X d) (fun i => (s i).1) (fun i => (s i).2))

/-- The truncation to the degrees at most `D`. -/
def trunc (D : ℕ) (R : ZPoly N) : ZPoly N := fun d => if d ≤ D then R d else 0

theorem wnorm_trunc_le (ν : ℝ) (D : ℕ) (R : ZPoly N) : ZPoly.wnorm ν (trunc D R) ≤ ZPoly.wnorm ν R := by
  refine ENNReal.tsum_le_tsum fun d => ENNReal.tsum_le_tsum fun es => ?_
  unfold trunc
  split_ifs
  · exact le_rfl
  · simp [Lib.Taylor.toForm_zero, nnnorm_zero (E := ContinuousMultilinearMap ℝ (fun _ : Fin d => Lie N) ℝ)]

theorem trunc_sub {R g : ZPoly N} {D : ℕ} (hR : R.DegLE D) : R - trunc D g = trunc D (R - g) := by
  funext d
  by_cases h : d ≤ D
  · simp [trunc, h]
  · simp [trunc, h, hR d (by omega)]

theorem limit_good {ν : ℝ} (hν : 0 < ν) {D : ℕ} {R : ℕ → ZPoly N} {g : ZPoly N}
    (hRD : ∀ m, (R m).DegLE D) (hRS : ∀ m, (R m).IsSymm) (hRn : ∀ m, ZPoly.wnorm ν (R m) ≠ ⊤)
    (h : Cvg ν R g) : ∃ g', Lib.Poly.Good g' D ∧ ZPoly.wnorm ν g' ≠ ⊤ ∧ Cvg ν R g' := by
  have h' : Cvg ν R (trunc D g) := tendsto_zero_of_le h (Eventually.of_forall fun m => by
    rw [trunc_sub (hRD m)]; exact wnorm_trunc_le _ _ _)
  obtain ⟨m₀, hm₀⟩ := (h'.eventually (gt_mem_nhds zero_lt_one)).exists
  have hfin : ZPoly.wnorm ν (trunc D g) ≠ ⊤ := by
    have e : trunc D g = R m₀ - (R m₀ - trunc D g) := by abel
    rw [e]
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hRn m₀, ne_top_of_lt (hm₀.trans ENNReal.one_lt_top)⟩)
      (Lib.Poly.wnorm_sub_le _ _ _)
  refine ⟨trunc D g, ⟨fun d hd => by simp [trunc, show ¬ d ≤ D by omega], ?_, ν, hν, hfin⟩, hfin, h'⟩
  intro d s σ
  have key : ∀ m, ENNReal.ofReal |trunc D g d (s ∘ σ) - trunc D g d s| ≤
      ZPoly.wnorm ν (R m - trunc D g) + ZPoly.wnorm ν (R m - trunc D g) := by
    intro m
    have e : trunc D g d (s ∘ σ) - trunc D g d s =
        -((R m - trunc D g) d (s ∘ σ)) + (R m - trunc D g) d s := by
      simp only [Pi.sub_apply, hRS m d s σ]; ring
    rw [e]
    refine (ENNReal.ofReal_le_ofReal (abs_add_le _ _)).trans ?_
    rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _), abs_neg]
    exact add_le_add (ofReal_abs_le_wnorm hν.le _ d _) (ofReal_abs_le_wnorm hν.le _ d _)
  have hlim : Tendsto (fun m => ZPoly.wnorm ν (R m - trunc D g) + ZPoly.wnorm ν (R m - trunc D g))
      atTop (𝓝 0) := by simpa using Filter.Tendsto.add h' h'
  have h0 := ge_of_tendsto' hlim key
  rw [nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h0
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h0)

/-- `R` converges in some `‖·‖°_ν` to a good limit of finite norm. -/
def CvgEx (R : ℕ → ZPoly N) : Prop :=
  ∃ (ν : ℝ) (D : ℕ) (L : ZPoly N), 0 < ν ∧ Lib.Poly.Good L D ∧ ZPoly.wnorm ν L ≠ ⊤ ∧ Cvg ν R L

theorem CvgEx.add {R R' : ℕ → ZPoly N} (h : CvgEx R) (h' : CvgEx R') : CvgEx (fun m => R m + R' m) := by
  obtain ⟨ν, D, L, hν, hL, hLn, hc⟩ := h
  obtain ⟨ν', D', L', hν', hL', hLn', hc'⟩ := h'
  refine ⟨min ν ν', max D D', L + L', lt_min hν hν', (hL.mono (le_max_left _ _)).add
    (hL'.mono (le_max_right _ _)), ?_, (hc.mono (min_le_left _ _)).add (hc'.mono (min_le_right _ _))⟩
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ne_top_of_le_ne_top hLn (Lib.Poly.wnorm_mono (min_le_left _ _) _),
    ne_top_of_le_ne_top hLn' (Lib.Poly.wnorm_mono (min_le_right _ _) _)⟩) (Lib.Poly.wnorm_add_le _ _ _)

theorem CvgEx.zero : CvgEx (fun _ => (0 : ZPoly N)) :=
  ⟨1, 0, 0, one_pos, Lib.Poly.Good.zero 0, by rw [Lib.Poly.wnorm_zero]; exact ENNReal.zero_ne_top, Cvg.const 1 0⟩

theorem CvgEx.sum {ι : Type} (s : Finset ι) {R : ι → ℕ → ZPoly N} (h : ∀ t ∈ s, CvgEx (R t)) :
    CvgEx (fun m => ∑ t ∈ s, R t m) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (CvgEx.zero : CvgEx (fun _ => (0 : ZPoly N)))
  | insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun t ht => h t (mem_insert_of_mem ht))

theorem CvgEx.const_tendsto {R : ℕ → ZPoly N} (h : CvgEx R) :
    ∃ c : ℝ, Tendsto (fun m => constTerm (R m)) atTop (𝓝 c) := by
  obtain ⟨ν, D, L, hν, -, -, hc⟩ := h
  refine ⟨constTerm L, tendsto_iff_norm_sub_tendsto_zero.2 ?_⟩
  have h1 : Tendsto (fun m => ENNReal.ofReal |constTerm (R m) - constTerm L|) atTop (𝓝 0) :=
    tendsto_zero_of_le hc (Eventually.of_forall fun m => by
      rw [← Lib.Poly.constTerm_sub]; exact Lib.Poly.abs_const_le_wnorm ν _)
  have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
  simp only [Function.comp_def, ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_zero] at h2
  simpa only [Real.norm_eq_abs] using h2

end YMFlow.M2.Proofs.LocalCoeff
