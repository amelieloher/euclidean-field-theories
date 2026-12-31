module

public import YMFlow.M2.Proofs.Curls.Moment
public import YMFlow.M2.Proofs.Curls.ClaimStep
import YMFlow.Lib.LatticeSym.LatticeSym01
import YMFlow.Lib.Misc.Misc01

/-!
# l.curls, degree two: `u_3` vanishes at `k_1 = 0`

For two slots (the paper's `l = 2`), if the first moments `Σ_z z_b F((0,a),(z,j))` vanish, then the sum of
`u_3` over the position of the slot `0` vanishes (06:417-418, "u_3 vanishes at zero, so we may take
u_4 = 0"): twice, a moment of order zero of `Qh w` is a first moment of `w`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace YMFlow.M2.Proofs.Curls

open YMFlow

theorem upd1 (a b c : Cell) : Function.update ![a, b] (Fin.last 1) c = ![a, c] := by
  funext i; fin_cases i <;> rfl

theorem upd0 (a b c : Cell) : Function.update ![a, b] 0 c = ![c, b] := by
  funext i; fin_cases i <;> rfl

theorem tau2 (z : Pt ℤ) (a b : Cell) : tau z ![a, b] = ![shiftC z a, shiftC z b] := by
  funext i; fin_cases i <;> rfl

theorem slice_summable {u : Ch 2} (hu : Good u) (c0 : Cell) : Summable fun c => u ![c0, c] := by
  have := good_slSum hu (s := Fin.last 1) (j := 0) (by decide) ![c0, c0]
  simpa only [upd1] using this

theorem slice_closed {u : Ch 2} (h : bdS (Fin.last 1) u = 0) (c0 : Cell) : bd (fun c => u ![c0, c]) = 0 := by
  funext c
  have h1 := congrFun h ![c0, c]
  rw [bdS_apply] at h1
  have h2 : bd (fun c' => u (Function.update ![c0, c] (Fin.last 1) c')) c = 0 := h1
  simp only [upd1] at h2
  exact h2

theorem slice_degS {u : Ch 2} {d : ℕ} (h : DegSupp u (Fin.last 1) d) (c0 : Cell) :
    DegS (fun c => u ![c0, c]) d := fun _ hc => h _ hc

theorem slice_lift (T : (Cell → ℝ) →ₗ[ℝ] (Cell → ℝ)) (u : Ch 2) (S0 : Finset Dir) (c : Cell) :
    lift T (Fin.last 1) 0 u ![((0 : Pt ℤ), S0), c] = T (fun c' => u ![((0 : Pt ℤ), S0), c']) c := by
  rw [lift_apply]
  show T (fun c' => u (Function.update ![((0 : Pt ℤ), S0), c] (Fin.last 1) (shiftC 0 c')))
    (shiftC (-0) c) = _
  simp only [upd1, shiftC_zero, neg_zero]

theorem abs_le_exp_div {ν : ℝ} (hν : 0 < ν) (t : ℝ) : t ≤ Real.exp (ν * t) / ν := by
  rw [le_div_iff₀ hν]
  have := Real.add_one_le_exp (ν * t)
  nlinarith

/-- Slices of good chains of two slots, at a cube with base point `0`, have summable first moments. -/
theorem msum_of_good {u : Ch 2} (hu : Good u) (S0 : Finset Dir) :
    MSum fun c => u ![((0 : Pt ℤ), S0), c] := by
  refine ⟨slice_summable hu _, fun b S => ?_⟩
  obtain ⟨_, ν, hν, hN⟩ := hu
  refine Summable.of_enorm (ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := 1 / ν)) (hN 0)) ?_)
  have hpt : ∀ y : Pt ℤ, ‖((y b : ℤ) : ℝ) * u ![((0 : Pt ℤ), S0), (y, S)]‖ₑ ≤
      ENNReal.ofReal (1 / ν) * (fun cs : Fin 2 → Cell => if (cs 0).1 = 0 then
        wt ν cs * ‖u cs‖ₑ else 0) ![((0 : Pt ℤ), S0), (y, S)] := by
    intro y
    simp only [Matrix.cons_val_zero, if_true, enorm_mul]
    rw [← mul_assoc]
    refine mul_le_mul_left ?_ _
    rw [Real.enorm_eq_ofReal_abs, wt, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (|((y b : ℤ) : ℝ)|) ≤ dm ![((0 : Pt ℤ), S0), (y, S)] := by
      have h2 := le_dm ![((0 : Pt ℤ), S0), (y, S)] 0 1
      have h3 := Lib.LatticeSym.natAbs_le_pdist (0 : Pt ℤ) y b
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h2
      rw [← Int.cast_abs, Int.abs_eq_natAbs]
      have : (y b).natAbs ≤ dm ![((0 : Pt ℤ), S0), (y, S)] := by
        simp only [Pi.zero_apply, zero_sub, Int.natAbs_neg] at h3; omega
      exact_mod_cast this
    calc |((y b : ℤ) : ℝ)| ≤ Real.exp (ν * |((y b : ℤ) : ℝ)|) / ν := abs_le_exp_div hν _
      _ ≤ Real.exp (ν * dm ![((0 : Pt ℤ), S0), (y, S)]) / ν := by
          gcongr
      _ = 1 / ν * Real.exp (ν * dm ![((0 : Pt ℤ), S0), (y, S)]) := by ring
  refine (ENNReal.tsum_le_tsum hpt).trans ?_
  rw [ENNReal.tsum_mul_left]
  refine mul_le_mul_right ?_ _
  exact ENNReal.tsum_comp_le_tsum_of_injective (f := fun y : Pt ℤ => ![((0 : Pt ℤ), S0), (y, S)])
    (fun y y' h => by
      have := congrFun h 1
      simpa using this) _

theorem summable_moment_shift' {g : Cell → ℝ} (hg : MSum g) (a β : Dir) (I : Finset Dir) :
    Summable fun y : Pt ℤ => ((y a : ℤ) : ℝ) * g (y + unit β, I) := by
  have hf : Summable fun y : Pt ℤ => ((y a : ℤ) : ℝ) * g (y, I) -
      (((unit β : Pt ℤ) a : ℤ) : ℝ) * g (y, I) :=
    (hg.2 a I).sub ((summable_slice hg.1 I).mul_left _)
  refine ((Equiv.addRight (unit β)).summable_iff.2 hf).congr fun y => ?_
  simp only [Function.comp_apply, Equiv.coe_addRight, Pi.add_apply, Int.cast_add]
  ring

theorem tsum_shift_moment' {g : Cell → ℝ} (hg : MSum g) (a β : Dir) (I : Finset Dir) :
    ∑' y : Pt ℤ, ((y a : ℤ) : ℝ) * g (y + unit β, I) =
      ∑' y : Pt ℤ, ((y a : ℤ) : ℝ) * g (y, I) - if a = β then M0 g I else 0 := by
  rw [← (Equiv.subRight (unit β)).tsum_eq]
  simp only [Equiv.subRight_apply, sub_add_cancel, Pi.sub_apply, Lib.Misc.unit_apply, Int.cast_sub, sub_mul]
  rw [Summable.tsum_sub (hg.2 a I) ?_]
  · congr 1
    split_ifs with h
    · subst h; simp [M0]
    · simp
  · split_ifs with h
    · subst h; simpa using summable_slice hg.1 I
    · simp

theorem cons_eq_vec (c : Cell) (cs : Fin 1 → Cell) : (Fin.cons c cs : Fin 2 → Cell) = ![c, cs 0] := by
  funext i; fin_cases i <;> rfl

theorem c2_slice {u : Ch 2} (hu : TI (c1 u)) (y : Pt ℤ) (T : Finset Dir) :
    c2 u ![((0 : Pt ℤ), ∅), (y, T)] = ∑ β : Dir, sgn β ∅ *
      (c1 u ![((0 : Pt ℤ), {β}), (y + unit β, T)] - c1 u ![((0 : Pt ℤ), {β}), (y, T)]) := by
  rw [c2, bdS_apply, bd_apply]
  refine Finset.sum_congr rfl fun β _ => ?_
  show bdβ β (fun c => c1 u (Function.update ![((0 : Pt ℤ), ∅), (y, T)] 0 c)) ((0 : Pt ℤ), ∅) = _
  rw [bdβ_apply]
  simp only [Finset.notMem_empty, if_false, Finset.insert_empty]
  erw [upd0, upd0]
  have key : c1 u ![((0 : Pt ℤ) - unit β, {β}), (y, T)] = c1 u ![((0 : Pt ℤ), {β}), (y + unit β, T)] := by
    rw [← hu (unit β) ![((0 : Pt ℤ) - unit β, {β}), (y, T)], tau2]; simp [shiftC]
  rw [key]

/-- The first moments of `u_2` at `(0,∅)` vanish when the moments of order zero of `u_1` do. -/
theorem M1_c2 {u : Ch 2} (hu : Good (c1 u))
    (hW : ∀ (β : Dir) (T : Finset Dir), M0 (fun c => c1 u ![((0 : Pt ℤ), {β}), c]) T = 0)
    (b : Dir) (T : Finset Dir) : M1 b (fun c => c2 u ![((0 : Pt ℤ), ∅), c]) T = 0 := by
  show ∑' y : Pt ℤ, ((y b : ℤ) : ℝ) * c2 u ![((0 : Pt ℤ), ∅), (y, T)] = 0
  simp only [c2_slice hu.1, Finset.mul_sum]
  have hms := fun β : Dir => msum_of_good hu {β}
  have hsum : ∀ β : Dir, Summable fun y : Pt ℤ => ((y b : ℤ) : ℝ) * (sgn β ∅ *
      (c1 u ![((0 : Pt ℤ), {β}), (y + unit β, T)] - c1 u ![((0 : Pt ℤ), {β}), (y, T)])) := by
    intro β
    refine (((summable_moment_shift' (hms β) b β T).sub ((hms β).2 b T)).mul_left (sgn β ∅)).congr
      fun y => ?_
    simp only; ring
  rw [Summable.tsum_finsetSum fun β _ => hsum β]
  refine Finset.sum_eq_zero fun β _ => ?_
  have h1 : (fun y : Pt ℤ => ((y b : ℤ) : ℝ) * (sgn β ∅ *
      (c1 u ![((0 : Pt ℤ), {β}), (y + unit β, T)] - c1 u ![((0 : Pt ℤ), {β}), (y, T)]))) =
      fun y => sgn β ∅ * (((y b : ℤ) : ℝ) * c1 u ![((0 : Pt ℤ), {β}), (y + unit β, T)] -
        ((y b : ℤ) : ℝ) * c1 u ![((0 : Pt ℤ), {β}), (y, T)]) := by
    funext y; ring
  rw [h1, tsum_mul_left, Summable.tsum_sub (summable_moment_shift' (hms β) b β T) ((hms β).2 b T)]
  have h2 := tsum_shift_moment' (hms β) b β T
  rw [h2, hW β T]
  simp

/-- **`u_3` vanishes at `k_1 = 0`** for two slots, when the first moments of `u` vanish. -/
theorem S1_c3_eq_zero {u : Ch 2} (hu : InC u 1)
    (hm : ∀ (S0 : Finset Dir) (b : Dir) (T : Finset Dir),
      M1 b (fun c => u ![((0 : Pt ℤ), S0), c]) T = 0) : S1 (c3 u) = 0 := by
  obtain ⟨e1, _, d1, _⟩ := stageA (m := 0) hu le_rfl
  obtain ⟨hg, hc, _, hd⟩ := hu
  have hW : ∀ (β : Dir) (T : Finset Dir), M0 (fun c => c1 u ![((0 : Pt ℤ), {β}), c]) T = 0 := by
    intro β T
    have hsl : (fun c => c1 u ![((0 : Pt ℤ), {β}), c]) = Qh (fun c => u ![((0 : Pt ℤ), {β}), c]) :=
      funext (slice_lift Qh u {β})
    have hms := msum_of_good (good_c1 hg) {β}
    rw [hsl] at hms ⊢
    exact M0_Qh_eq_zero (slice_summable hg _) (slice_closed (hc _) _) (slice_degS hd _) le_rfl hms
      (hm {β}) T
  have hc2 : bdS (Fin.last 1) (c2 u) = 0 := by
    rw [c2, bdS_comm (zero_ne_last 0).symm, c1] at *
    rw [e1, hc 0]
  have hd2 : DegSupp (c2 u) (Fin.last 1) 2 := degSupp_bdS_ne (zero_ne_last 0).symm d1
  have hQG : (fun c => c3 u ![((0 : Pt ℤ), ∅), c]) = Qh (fun c => c2 u ![((0 : Pt ℤ), ∅), c]) :=
    funext (slice_lift Qh (c2 u) ∅)
  have hms := msum_of_good (good_c3 hg) ∅
  rw [hQG] at hms
  have hM := M0_Qh_eq_zero (slice_summable (good_c2 hg) _) (slice_closed hc2 _) (slice_degS hd2 _)
    (by norm_num) hms (M1_c2 (good_c1 hg) hW)
  funext cs
  have h3 := good_c3 hg
  have hslice : ∀ x : Pt ℤ, c3 u (Fin.cons (x, ∅) cs) =
      Qh (fun c => c2 u ![((0 : Pt ℤ), ∅), c]) ((cs 0).1 - x, (cs 0).2) := by
    intro x
    rw [← congrFun hQG, cons_eq_vec, ← h3.1 (-x), tau2]
    simp [shiftC, sub_eq_add_neg]
  have hs : Summable fun x : Pt ℤ => c3 u (Fin.cons (x, ∅) cs) := by
    have := good_slSum h3 (s := 0) (j := Fin.last 1) (by decide) (Fin.cons ((0 : Pt ℤ), ∅) cs)
    simp only [Fin.update_cons_zero] at this
    exact this.comp_injective (i := fun x : Pt ℤ => ((x, ∅) : Cell)) fun x y h => by simpa using h
  rw [S1_apply, lsum_eq hs]
  simp only [hslice]
  exact ((Equiv.subLeft (cs 0).1).tsum_eq
    (fun y => Qh (fun c => c2 u ![((0 : Pt ℤ), ∅), c]) (y, (cs 0).2))).trans (hM _)

end YMFlow.M2.Proofs.Curls
