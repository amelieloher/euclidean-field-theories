module

public import YMFlow.M1.Proofs.Legendre.L2Plan
public import YMFlow.M1.Statements.Kernels
public import Mathlib.Analysis.Normed.Group.Tannery
public import YMFlow.Lib.Torus.Torus01
import YMFlow.Lib.Torus.Torus02

@[expose] public section

noncomputable section

open MeasureTheory Matrix
open scoped ComplexConjugate InnerProductSpace

namespace YMFlow.M1.Legendre

open YMFlow

/-- The last clause of Fact 2.1, for `ι = Dir`. -/
def ActClause (FT : FourierSeq ≃ₗᵢ[ℂ] FourierL2) : Prop :=
  ∀ (Kx : Pt ℤ → Pt ℤ → Matrix Dir Dir ℂ),
      (∀ v x x', Kx (x + v) (x' + v) = Kx x x') →
      (∃ C : ℝ, ∀ x, Summable (fun x' => ∑ i, ∑ j, ‖Kx x x' i j‖) ∧
        ∑' x', ∑ i, ∑ j, ‖Kx x x' i j‖ ≤ C) →
      ∀ a : Dir → FourierSeq, ∃ b : Dir → FourierSeq,
        (∀ i x, HasSum (fun x' => ∑ j, Kx x x' i j * a j x') (b i x)) ∧
        ∀ i, (FT (b i) : (Dir → ℝ) → ℂ) =ᵐ[fourierMeasure]
          fun k => ∑ j, (∑' z, Kx 0 z i j * ewave k z) * FT (a j) k

theorem act_summable {K : Kern} (hK : K.wnorm 0 ≠ ⊤) {A : Field ℤ ℝ} (hA : Memℓ2 A) (e : Link ℤ) :
    Summable fun f : Link ℤ => K e f * A f := by
  have hb : ∀ f, |A f| ≤ Real.sqrt (∑' f, A f ^ 2) := fun f =>
    Real.abs_le_sqrt (hA.le_tsum f (fun _ _ => sq_nonneg _))
  refine Summable.of_norm_bounded ((Lib.Torus.row_summable hK e).mul_left (Real.sqrt (∑' f, A f ^ 2))) fun f => ?_
  rw [Real.norm_eq_abs, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hb f) (abs_nonneg _)

theorem act_hasSum {K : Kern} (hK : K.wnorm 0 ≠ ⊤) {A : Field ℤ ℝ} (hA : Memℓ2 A) (x : Pt ℤ)
    (i : Dir) :
    HasSum (fun x' : Pt ℤ => ∑ j, ((K (x, i) (x', j) : ℝ) : ℂ) * (A (x', j) : ℂ))
      ((K.act A (x, i) : ℝ) : ℂ) := by
  have hs := act_summable hK hA (x, i)
  have h1 : HasSum (fun x' : Pt ℤ => ∑ j, K (x, i) (x', j) * A (x', j)) (K.act A (x, i)) := by
    have : K.act A (x, i) = ∑' f : Link ℤ, K (x, i) f * A f := by
      simp [Kern.act]
    rw [this]
    exact hs.hasSum.prod_fiberwise fun x' => hasSum_fintype _
  have h2 := (Complex.hasSum_ofReal.2 h1)
  simpa using h2

/-- The matrix kernel `Kx` of a scalar kernel acting on all components. -/
def Kx (K : Kern) (x x' : Pt ℤ) : Matrix Dir Dir ℂ := Matrix.of fun i j => ((K (x, i) (x', j) : ℝ) : ℂ)

theorem Kx_transInv {K : Kern} (hT : K.TransInv) (v x x' : Pt ℤ) :
    Kx K (x + v) (x' + v) = Kx K x x' := by
  ext i j
  exact congrArg (fun r : ℝ => (r : ℂ)) (hT v (x, i) (x', j))

theorem Kx_bound {K : Kern} (hK : K.wnorm 0 ≠ ⊤) (x : Pt ℤ) :
    Summable (fun x' => ∑ i, ∑ j, ‖Kx K x x' i j‖) ∧
      ∑' x', ∑ i, ∑ j, ‖Kx K x x' i j‖ ≤ 16 * (K.wnorm 0).toReal := by
  have hs : ∀ i j, Summable fun x' : Pt ℤ => ‖Kx K x x' i j‖ := fun i j => by
    have := (Lib.Torus.row_summable hK (x, i)).comp_injective (i := fun x' : Pt ℤ => ((x', j) : Link ℤ))
      fun a b h => (Prod.mk.inj h).1
    refine this.congr fun x' => ?_
    simp [Kx]
  have hs2 : ∀ i, Summable fun x' => ∑ j, ‖Kx K x x' i j‖ := fun i => summable_sum fun j _ => hs i j
  refine ⟨summable_sum fun i _ => hs2 i, ?_⟩
  rw [Summable.tsum_finsetSum fun i _ => hs2 i]
  have : ∀ i, ∑' x', ∑ j, ‖Kx K x x' i j‖ ≤ 4 * (K.wnorm 0).toReal := by
    intro i
    rw [Summable.tsum_finsetSum fun j _ => hs i j]
    have : ∀ j : Dir, ∑' x', ‖Kx K x x' i j‖ ≤ (K.wnorm 0).toReal := by
      intro j
      refine le_trans ?_ (Lib.Torus.row_sum_le hK (x, i))
      have := tsum_comp_le_tsum_of_inj (Lib.Torus.row_summable hK (x, i)) (fun _ => abs_nonneg _)
        (i := fun x' : Pt ℤ => ((x', j) : Link ℤ)) fun a b h => (Prod.mk.inj h).1
      refine le_trans (le_of_eq ?_) this
      simp [Kx, Function.comp_def]
    calc ∑ j : Dir, ∑' x', ‖Kx K x x' i j‖ ≤ ∑ j : Dir, (K.wnorm 0).toReal :=
          Finset.sum_le_sum fun j _ => this j
      _ = 4 * (K.wnorm 0).toReal := by simp
  calc ∑ i : Dir, ∑' x', ∑ j, ‖Kx K x x' i j‖ ≤ ∑ i : Dir, 4 * (K.wnorm 0).toReal :=
        Finset.sum_le_sum fun i _ => this i
    _ = 16 * (K.wnorm 0).toReal := by simp; ring

theorem act_repr {FT : FourierSeq ≃ₗᵢ[ℂ] FourierL2} (hAct : ActClause FT) {K : Kern}
    (hK : K.wnorm 0 ≠ ⊤) (hT : K.TransInv) {A : Field ℤ ℝ} (hA : Memℓ2 A) :
    ∃ hB : Memℓ2 (K.act A), ∀ i, (FT (seq (K.act A) hB i) : (Dir → ℝ) → ℂ) =ᵐ[fourierMeasure]
      fun k => ∑ j, K.symbolK k i j * FT (seq A hA j) k := by
  obtain ⟨b, hb, hFT⟩ := hAct (Kx K) (Kx_transInv hT)
    ⟨16 * (K.wnorm 0).toReal, fun x => Kx_bound hK x⟩ (fun j => seq A hA j)
  have hval : ∀ i x, (b i : Pt ℤ → ℂ) x = ((K.act A (x, i) : ℝ) : ℂ) := by
    intro i x
    refine (hb i x).unique ?_
    simpa [Kx, seq_apply] using act_hasSum hK hA x i
  have hB : Memℓ2 (K.act A) := by
    refine Lib.Torus.summable_link_of_fiber _ (fun _ => sq_nonneg _) fun i => ?_
    have := (memℓp_gen_iff (by norm_num)).1 (b i).2
    refine this.congr fun x => ?_
    simp [hval, Complex.norm_real]
  refine ⟨hB, fun i => ?_⟩
  have hseq : seq (K.act A) hB i = b i := Subtype.ext (funext fun x => (hval i x).symm)
  rw [hseq]
  refine (hFT i).trans (Filter.Eventually.of_forall fun k => ?_)
  simp only [Kx, Matrix.of_apply, Lib.Torus.symbolK_apply]

end YMFlow.M1.Legendre
