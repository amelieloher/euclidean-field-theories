module

public import YMFlow.M2.Proofs.ScalingAll.Wnorm
import YMFlow.Lib.Graphs.Graphs03
import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Misc.Misc03
public import YMFlow.Lib.Misc.Misc10
public import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.Series.Series01

/-!
# l.scaling: exponential sums at the scale `L`

`ρ(e,f) = |e - Lf|/L ≥ |⌊e/L⌋ - f| - 1`, so `Σ_f e^{-aρ(e,f)} ≤ e^a · 4T(a)` and `Σ_e e^{-aρ(e,f)} ≤ e^a · 4L⁴T(a)`,
`T(a) = Σ_x e^{-a|x|} < ∞`.
-/

public section

noncomputable section

open scoped ENNReal

namespace YMFlow.M2.Proofs.ScalingAll

open YMFlow

/-- `T(a) = Σ_x e^{-a|x|}`. -/
def Texp (a : ℝ) : ℝ≥0∞ := ∑' x : Pt ℤ, ENNReal.ofReal (Real.exp (-(a * (pdist x 0 : ℝ))))

theorem coord_bound (L : ℕ) (hL : 1 ≤ L) (a b : ℤ) :
    L * (a / (L : ℤ) - b).natAbs ≤ (a - (L : ℤ) * b).natAbs + L := by
  have h1 := Int.mul_ediv_add_emod a L
  have h2 : 0 ≤ a % (L : ℤ) := Int.emod_nonneg a (by omega)
  have h3 : a % (L : ℤ) < L := Int.emod_lt_of_pos a (by omega)
  have e1 : (L : ℕ) * (a / (L : ℤ) - b).natAbs = ((L : ℤ) * (a / (L : ℤ) - b)).natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
  rw [e1]
  have e2 : a - (L : ℤ) * b = (L : ℤ) * (a / (L : ℤ) - b) + a % (L : ℤ) := by
    rw [mul_sub]; linarith
  rw [e2]
  generalize (L : ℤ) * (a / (L : ℤ) - b) = u
  omega

theorem pdist_divL_le (L : ℕ) (hL : 1 ≤ L) (x y : Pt ℤ) :
    L * pdist (Lib.Misc.cellOf L x) y ≤ pdist x (coarseZ L y) + L := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset Dir) Finset.univ_nonempty
    (fun i => CoordAbs.cabs (Lib.Misc.cellOf L x i - y i))
  have h1 : pdist (Lib.Misc.cellOf L x) y = (Lib.Misc.cellOf L x i - y i).natAbs := by unfold pdist; rw [hi]; rfl
  rw [h1]
  have h2 : (x i - coarseZ L y i).natAbs ≤ pdist x (coarseZ L y) :=
    Finset.le_sup (f := fun i => CoordAbs.cabs (x i - coarseZ L y i)) (Finset.mem_univ i)
  have := coord_bound L hL (x i) (y i)
  simp only [Lib.Misc.cellOf, coarseZ] at this h2 ⊢
  omega

theorem rho_ge (L : ℕ) (hL : 1 ≤ L) (e f : Link ℤ) :
    (pdist (Lib.Misc.cellOf L e.1) f.1 : ℝ) - 1 ≤ rho L e f := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have h := pdist_divL_le L hL e.1 f.1
  have h' : (L : ℝ) * pdist (Lib.Misc.cellOf L e.1) f.1 ≤ pdist e.1 (coarseZ L f.1) + L := by exact_mod_cast h
  unfold rho
  rw [le_div_iff₀ hL0]
  nlinarith

theorem exp_rho_le (L : ℕ) (hL : 1 ≤ L) {a : ℝ} (ha : 0 ≤ a) (e f : Link ℤ) :
    ENNReal.ofReal (Real.exp (-(a * rho L e f))) ≤
      ENNReal.ofReal (Real.exp a) * ENNReal.ofReal (Real.exp (-(a * (pdist (Lib.Misc.cellOf L e.1) f.1 : ℝ)))) := by
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have := rho_ge L hL e f
  nlinarith

theorem tsum_pt_translate (q : Pt ℤ) (a : ℝ) :
    ∑' y : Pt ℤ, ENNReal.ofReal (Real.exp (-(a * (pdist q y : ℝ)))) = Texp a := by
  rw [← (Equiv.subLeft q).tsum_eq]
  refine tsum_congr fun y => ?_
  simp [pdist]

theorem tsum_pt_translate' (q : Pt ℤ) (a : ℝ) :
    ∑' y : Pt ℤ, ENNReal.ofReal (Real.exp (-(a * (pdist y q : ℝ)))) = Texp a := by
  rw [← tsum_pt_translate q a]
  exact tsum_congr fun y => by rw [Lib.LatticeSym.pdist_comm']

/-- Row sums: `Σ_f e^{-aρ(e,f)} ≤ e^a 4T(a)`. -/
theorem row_sum_le (L : ℕ) (hL : 1 ≤ L) {a : ℝ} (ha : 0 ≤ a) (e : Link ℤ) :
    ∑' f : Link ℤ, ENNReal.ofReal (Real.exp (-(a * rho L e f))) ≤
      ENNReal.ofReal (Real.exp a) * (4 * Texp a) := by
  calc ∑' f : Link ℤ, ENNReal.ofReal (Real.exp (-(a * rho L e f)))
      ≤ ∑' f : Link ℤ, ENNReal.ofReal (Real.exp a) *
          ENNReal.ofReal (Real.exp (-(a * (pdist (Lib.Misc.cellOf L e.1) f.1 : ℝ)))) :=
        ENNReal.tsum_le_tsum fun f => exp_rho_le L hL ha e f
    _ = ENNReal.ofReal (Real.exp a) * (4 * Texp a) := by
        rw [ENNReal.tsum_mul_left, Lib.Series.tsum_link_eq (fun y => ENNReal.ofReal
          (Real.exp (-(a * (pdist (Lib.Misc.cellOf L e.1) y : ℝ))))), tsum_pt_translate]

theorem modL_mem (L : ℕ) (hL : 1 ≤ L) (x : Pt ℤ) : Lib.Misc.modP L x ∈ Lib.Misc.boxN L := by
  simp only [Lib.Misc.boxN, Fintype.mem_piFinset, Finset.mem_Ico, Lib.Misc.modP]
  intro α
  exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩

theorem divL_modL_inj (L : ℕ) : Function.Injective fun x : Pt ℤ => (Lib.Misc.cellOf L x, Lib.Misc.modP L x) := by
  intro x y h
  simp only [Prod.mk.injEq] at h
  funext α
  have h1 := congrFun h.1 α
  have h2 := congrFun h.2 α
  simp only [Lib.Misc.cellOf, Lib.Misc.modP] at h1 h2
  rw [← Int.mul_ediv_add_emod (x α) L, ← Int.mul_ediv_add_emod (y α) L, h1, h2]

/-- `Σ_x h(⌊x/L⌋) ≤ L⁴ Σ_q h(q)`. -/
theorem tsum_divL_le (L : ℕ) (hL : 1 ≤ L) (h : Pt ℤ → ℝ≥0∞) :
    ∑' x : Pt ℤ, h (Lib.Misc.cellOf L x) ≤ (L ^ 4 : ℝ≥0∞) * ∑' q, h q := by
  classical
  set H : Pt ℤ × Pt ℤ → ℝ≥0∞ := fun qr => if qr.2 ∈ Lib.Misc.boxN L then h qr.1 else 0 with hH
  have h1 : ∀ x, h (Lib.Misc.cellOf L x) = H (Lib.Misc.cellOf L x, Lib.Misc.modP L x) := fun x => by
    simp [hH, modL_mem L hL x]
  simp_rw [h1]
  refine (ENNReal.tsum_comp_le_tsum_of_injective (divL_modL_inj L) H).trans (le_of_eq ?_)
  rw [ENNReal.tsum_prod', ← ENNReal.tsum_mul_left]
  refine tsum_congr fun q => ?_
  rw [tsum_eq_sum (s := Lib.Misc.boxN L)]
  · simp only [hH]
    rw [Finset.sum_ite_of_true (fun r hr => hr), Finset.sum_const, Lib.Graphs.card_boxN, nsmul_eq_mul]
    push_cast; ring
  · intro r hr; simp [hH, hr]

/-- Column sums: `Σ_e e^{-aρ(e,f)} ≤ e^a 4L⁴T(a)`. -/
theorem col_sum_le (L : ℕ) (hL : 1 ≤ L) {a : ℝ} (ha : 0 ≤ a) (f : Link ℤ) :
    ∑' e : Link ℤ, ENNReal.ofReal (Real.exp (-(a * rho L e f))) ≤
      ENNReal.ofReal (Real.exp a) * (4 * ((L ^ 4 : ℝ≥0∞) * Texp a)) := by
  calc ∑' e : Link ℤ, ENNReal.ofReal (Real.exp (-(a * rho L e f)))
      ≤ ∑' e : Link ℤ, ENNReal.ofReal (Real.exp a) *
          ENNReal.ofReal (Real.exp (-(a * (pdist (Lib.Misc.cellOf L e.1) f.1 : ℝ)))) :=
        ENNReal.tsum_le_tsum fun e => exp_rho_le L hL ha e f
    _ = ENNReal.ofReal (Real.exp a) * (4 * ∑' x : Pt ℤ,
          ENNReal.ofReal (Real.exp (-(a * (pdist (Lib.Misc.cellOf L x) f.1 : ℝ))))) := by
        rw [ENNReal.tsum_mul_left, Lib.Series.tsum_link_eq (fun y => ENNReal.ofReal
          (Real.exp (-(a * (pdist (Lib.Misc.cellOf L y) f.1 : ℝ)))))]
    _ ≤ ENNReal.ofReal (Real.exp a) * (4 * ((L ^ 4 : ℝ≥0∞) * Texp a)) := by
        refine mul_le_mul_right (mul_le_mul_right ?_ _) _
        refine (tsum_divL_le L hL (fun q => ENNReal.ofReal (Real.exp (-(a * (pdist q f.1 : ℝ)))))).trans
          (le_of_eq ?_)
        rw [tsum_pt_translate']

theorem Texp_ne_top {a : ℝ} (ha : 0 < a) : Texp a ≠ ⊤ := Lib.Series.tsum_pt_exp_ne_top ha

end YMFlow.M2.Proofs.ScalingAll
