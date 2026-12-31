module
public import YMFlow.M2.Statements.Contraction
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import YMFlow.M1.Defs.Forms
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import YMFlow.M1.Statements.Covariance
public import YMFlow.M1.Statements.Kernels
public import Mathlib.MeasureTheory.Integral.MeanInequalities
import YMFlow.Lib.Resolvent.Resolvent05

/-!
# x.thirdgauge: the kernels `J_{m,i}` (10:265, "the sums `Σ_f|J_{k,m-k}(e,f)|` and `Σ_e|J_{k,m-k}(e,f)|`
are at most `C^j`")

Row and column sums of compositions of kernels, the identity kernel, associativity of `Kern.comp`
where the triple sums converge absolutely, `J_{m,i+1} = J_m J_{m+1,i}`, and the action of a composed
kernel on a field.
-/

public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.ThirdGauge

open YMFlow YMFlow.M2

variable {N : ℕ}

theorem enorm_comp_le (K K' : Kern) (e g : Link ℤ) :
    ENNReal.ofReal |K.comp K' e g| ≤ ∑' h, ENNReal.ofReal |K e h| * ENNReal.ofReal |K' h g| := by
  rw [← Real.enorm_eq_ofReal_abs]
  refine enorm_tsum_le_tsum_enorm.trans (le_of_eq (tsum_congr fun h => ?_))
  rw [enorm_mul, Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]

theorem row_comp_le {K K' : Kern} {SK SK' : ℝ≥0∞} (hK : ∀ f, ∑' g, ENNReal.ofReal |K f g| ≤ SK)
    (hK' : ∀ f, ∑' g, ENNReal.ofReal |K' f g| ≤ SK') (e : Link ℤ) :
    ∑' g, ENNReal.ofReal |K.comp K' e g| ≤ SK * SK' := by
  calc ∑' g, ENNReal.ofReal |K.comp K' e g|
      ≤ ∑' g, ∑' h, ENNReal.ofReal |K e h| * ENNReal.ofReal |K' h g| :=
        ENNReal.tsum_le_tsum fun g => enorm_comp_le K K' e g
    _ = ∑' h, ENNReal.ofReal |K e h| * ∑' g, ENNReal.ofReal |K' h g| := by
        rw [ENNReal.tsum_comm]; exact tsum_congr fun h => ENNReal.tsum_mul_left
    _ ≤ ∑' h, ENNReal.ofReal |K e h| * SK' := ENNReal.tsum_le_tsum fun h => by gcongr; exact hK' h
    _ = (∑' h, ENNReal.ofReal |K e h|) * SK' := ENNReal.tsum_mul_right
    _ ≤ SK * SK' := by gcongr; exact hK e

theorem col_comp_le {K K' : Kern} {SK SK' : ℝ≥0∞} (hK : ∀ g, ∑' f, ENNReal.ofReal |K f g| ≤ SK)
    (hK' : ∀ g, ∑' f, ENNReal.ofReal |K' f g| ≤ SK') (g : Link ℤ) :
    ∑' e, ENNReal.ofReal |K.comp K' e g| ≤ SK * SK' := by
  calc ∑' e, ENNReal.ofReal |K.comp K' e g|
      ≤ ∑' e, ∑' h, ENNReal.ofReal |K e h| * ENNReal.ofReal |K' h g| :=
        ENNReal.tsum_le_tsum fun e => enorm_comp_le K K' e g
    _ = ∑' h, (∑' e, ENNReal.ofReal |K e h|) * ENNReal.ofReal |K' h g| := by
        rw [ENNReal.tsum_comm]; exact tsum_congr fun h => ENNReal.tsum_mul_right
    _ ≤ ∑' h, SK * ENNReal.ofReal |K' h g| := ENNReal.tsum_le_tsum fun h => by gcongr; exact hK h
    _ = SK * ∑' h, ENNReal.ofReal |K' h g| := ENNReal.tsum_mul_left
    _ ≤ SK * SK' := by gcongr; exact hK' g

theorem tsum_idK_row (f : Link ℤ) : ∑' g, ENNReal.ofReal |Kern.idK f g| = 1 := by
  rw [tsum_eq_single f fun g hg => by simp [Kern.idK, Ne.symm hg]]
  simp [Kern.idK]

theorem tsum_idK_col (g : Link ℤ) : ∑' f, ENNReal.ofReal |Kern.idK f g| = 1 := by
  rw [tsum_eq_single g fun f hf => by simp [Kern.idK, hf]]
  simp [Kern.idK]

theorem idK_comp (K : Kern) : Kern.idK.comp K = K := by
  funext e g
  unfold Kern.comp
  rw [tsum_eq_single e fun h hh => by simp [Kern.idK, Ne.symm hh]]
  simp [Kern.idK]

/-- Associativity of `Kern.comp` at `(e, g)` where the triple sum converges absolutely. -/
theorem comp_assoc_of {K K' K'' : Kern} {e g : Link ℤ}
    (hfin : ∑' h, ∑' k, ENNReal.ofReal |K e h| * (ENNReal.ofReal |K' h k| * ENNReal.ofReal |K'' k g|)
      ≠ ⊤) :
    (K.comp K').comp K'' e g = K.comp (K'.comp K'') e g := by
  have hs : Summable (Function.uncurry fun h k => K e h * (K' h k * K'' k g)) := by
    refine Summable.of_enorm ?_
    refine ne_top_of_le_ne_top hfin (le_of_eq ?_)
    rw [ENNReal.tsum_prod']
    refine tsum_congr fun h => tsum_congr fun k => ?_
    simp only [Function.uncurry_apply_pair, enorm_mul, Real.enorm_eq_ofReal_abs]
  unfold Kern.comp
  calc ∑' k, (∑' h, K e h * K' h k) * K'' k g = ∑' k, ∑' h, K e h * (K' h k * K'' k g) := by
        refine tsum_congr fun k => ?_
        rw [← tsum_mul_right]
        exact tsum_congr fun h => by ring
    _ = ∑' h, ∑' k, K e h * (K' h k * K'' k g) := hs.tsum_comm
    _ = ∑' h, K e h * ∑' k, K' h k * K'' k g := tsum_congr fun h => tsum_mul_left

section Jmulti

variable {p : BlockParams} {S : ℝ≥0∞}

theorem row_jmulti (hJ : ∀ ℓ f, ∑' g, ENNReal.ofReal |Jseq p ℓ f g| ≤ S) (L : ℕ) :
    ∀ (i : ℕ) (f : Link ℤ), ∑' g, ENNReal.ofReal |Jmulti p L i f g| ≤ S ^ i
  | 0, f => by simp [Jmulti, tsum_idK_row]
  | i + 1, f => by
      rw [pow_succ]
      exact row_comp_le (row_jmulti hJ L i) (hJ (L + i)) f

theorem col_jmulti (hJ : ∀ ℓ g, ∑' f, ENNReal.ofReal |Jseq p ℓ f g| ≤ S) (L : ℕ) :
    ∀ (i : ℕ) (g : Link ℤ), ∑' f, ENNReal.ofReal |Jmulti p L i f g| ≤ S ^ i
  | 0, g => by simp [Jmulti, tsum_idK_col]
  | i + 1, g => by
      rw [pow_succ]
      exact col_comp_le (col_jmulti hJ L i) (hJ (L + i)) g

theorem entry_le_row (K : Kern) (f g : Link ℤ) :
    ENNReal.ofReal |K f g| ≤ ∑' g', ENNReal.ofReal |K f g'| :=
  ENNReal.le_tsum (f := fun g' => ENNReal.ofReal |K f g'|) g

/-- `J_{m,i+1} = J_m J_{m+1,i}`. -/
theorem jmulti_succ_left (hS : S ≠ ⊤) (hJ : ∀ ℓ f, ∑' g, ENNReal.ofReal |Jseq p ℓ f g| ≤ S)
    (L : ℕ) : ∀ i, Jmulti p L (i + 1) = (Jseq p L).comp (Jmulti p (L + 1) i)
  | 0 => by
      show Kern.idK.comp (Jseq p (L + 0)) = (Jseq p L).comp Kern.idK
      rw [idK_comp, Lib.Resolvent.comp_idK, add_zero]
  | i + 1 => by
      have ih := jmulti_succ_left hS hJ L i
      show (Jmulti p L (i + 1)).comp (Jseq p (L + (i + 1))) =
        (Jseq p L).comp ((Jmulti p (L + 1) i).comp (Jseq p (L + 1 + i)))
      rw [ih, show L + (i + 1) = L + 1 + i by omega]
      funext e g
      refine comp_assoc_of ?_
      have hfin : ∑' h, ∑' k, ENNReal.ofReal |Jseq p L e h| *
          (ENNReal.ofReal |Jmulti p (L + 1) i h k| * ENNReal.ofReal |Jseq p (L + 1 + i) k g|) ≤
          S * S ^ i * S := by
        calc _ ≤ ∑' h, ∑' k, ENNReal.ofReal |Jseq p L e h| *
              (ENNReal.ofReal |Jmulti p (L + 1) i h k| * S) :=
              ENNReal.tsum_le_tsum fun h => ENNReal.tsum_le_tsum fun k => by
                gcongr; exact (entry_le_row _ k g).trans (hJ _ k)
          _ = ∑' h, ENNReal.ofReal |Jseq p L e h| *
              ((∑' k, ENNReal.ofReal |Jmulti p (L + 1) i h k|) * S) := by
              refine tsum_congr fun h => ?_
              rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
          _ ≤ ∑' h, ENNReal.ofReal |Jseq p L e h| * (S ^ i * S) :=
              ENNReal.tsum_le_tsum fun h => by gcongr; exact row_jmulti hJ (L + 1) i h
          _ = (∑' h, ENNReal.ofReal |Jseq p L e h|) * (S ^ i * S) := ENNReal.tsum_mul_right
          _ ≤ S * (S ^ i * S) := by gcongr; exact hJ L e
          _ = S * S ^ i * S := by ring
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top hS (ENNReal.pow_ne_top hS)) hS) hfin

end Jmulti

/-! ## Kernels acting on fields -/

theorem act_comp_of {K K' : Kern} {Y : Field ℤ (Lie N)} {e : Link ℤ}
    (hfin : ∑' h, ∑' g, ENNReal.ofReal |K e h| * (ENNReal.ofReal |K' h g| * ‖Y g‖ₑ) ≠ ⊤) :
    (K.comp K').act Y e = K.act (K'.act Y) e := by
  have hs : Summable (Function.uncurry fun h g => K e h • K' h g • Y g) := by
    refine Summable.of_enorm (ne_top_of_le_ne_top hfin (le_of_eq ?_))
    rw [ENNReal.tsum_prod']
    refine tsum_congr fun h => tsum_congr fun g => ?_
    simp only [Function.uncurry_apply_pair, enorm_smul, Real.enorm_eq_ofReal_abs]
  have hinner : ∀ g, (∑' h, K e h * K' h g) • Y g = ∑' h, K e h • K' h g • Y g := by
    intro g
    by_cases hY : Y g = 0
    · simp [hY]
    · have h1 : (∑' h, ENNReal.ofReal |K e h * K' h g|) * ‖Y g‖ₑ ≠ ⊤ := by
        refine ne_top_of_le_ne_top hfin ?_
        rw [← ENNReal.tsum_mul_right]
        refine ENNReal.tsum_le_tsum fun h => ?_
        calc ENNReal.ofReal |K e h * K' h g| * ‖Y g‖ₑ =
            ENNReal.ofReal |K e h| * (ENNReal.ofReal |K' h g| * ‖Y g‖ₑ) := by
              rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg _), mul_assoc]
          _ ≤ _ := ENNReal.le_tsum (f := fun g' =>
              ENNReal.ofReal |K e h| * (ENNReal.ofReal |K' h g'| * ‖Y g'‖ₑ)) g
      have h2 : ∑' h, ENNReal.ofReal |K e h * K' h g| ≠ ⊤ := fun ht =>
        h1 (by rw [ht, ENNReal.top_mul (enorm_ne_zero.2 hY)])
      have hsg : Summable fun h => K e h * K' h g :=
        Summable.of_enorm (by simpa [Real.enorm_eq_ofReal_abs] using h2)
      rw [← hsg.tsum_smul_const]
      exact tsum_congr fun h => by rw [smul_smul]
  unfold Kern.act Kern.comp
  calc ∑' g, (∑' h, K e h * K' h g) • Y g = ∑' g, ∑' h, K e h • K' h g • Y g :=
        tsum_congr hinner
    _ = ∑' h, ∑' g, K e h • K' h g • Y g := hs.tsum_comm
    _ = ∑' h, K e h • ∑' g, K' h g • Y g := tsum_congr fun h => tsum_const_smul'' (K e h)

end YMFlow.M2.Proofs.ThirdGauge
