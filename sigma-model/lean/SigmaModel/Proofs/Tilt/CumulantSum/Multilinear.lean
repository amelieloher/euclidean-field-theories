module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import SigmaModel.Statements.Bg.Gauss2.Basic

/-!
# Multilinearity of joint cumulants

A general identity used for `TiltCumulantSum` (P2:L5255–5259): the joint cumulant of a family
of finite sums is the sum of the joint cumulants over all choices of one summand in every slot.
-/

public section

open MeasureTheory Finset

namespace SigmaModel.TiltCumulantSum

variable {Ω ι α 𝕜 : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] [RCLike 𝕜]

/-- The product of block moments of a family of finite sums is the sum, over all choices of
the summands, of the products of block moments. -/
theorem prod_parts_integral_sum (μ : Measure Ω) (F : ι → α → Ω → 𝕜) (I : ι → Finset α)
    (hF : ∀ (b : Finset ι) (g : b → α),
      Integrable (fun ω => ∏ i : b, F i.val (g i) ω) μ)
    (π : Finpartition (univ : Finset ι)) :
    ∏ b ∈ π.parts, ∫ ω, ∏ i ∈ b, ∑ x ∈ I i, F i x ω ∂μ =
      ∑ g ∈ Fintype.piFinset I, ∏ b ∈ π.parts, ∫ ω, ∏ i ∈ b, F i (g i) ω ∂μ := by
  have hblock (b : Finset ι) :
      ∫ ω, ∏ i ∈ b, ∑ x ∈ I i, F i x ω ∂μ =
        ∑ h ∈ Fintype.piFinset (fun i : b => I i.val),
          ∫ ω, ∏ i : b, F i.val (h i) ω ∂μ := by
    rw [← integral_finsetSum _ fun h _ => hF b h]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    change ∏ i ∈ b, ∑ x ∈ I i, F i x ω = _
    rw [← prod_coe_sort b]
    exact prod_univ_sum (fun i : b => I i.val) fun i x => F i.val x ω
  have hmoment (g : ι → α) (b : Finset ι) :
      ∫ ω, ∏ i ∈ b, F i (g i) ω ∂μ = ∫ ω, ∏ i : b, F i.val (g i.val) ω ∂μ :=
    integral_congr_ae (ae_of_all _ fun ω => (prod_coe_sort b fun i => F i (g i) ω).symm)
  simp only [hblock, hmoment]
  simp only [← prod_coe_sort π.parts]
  rw [prod_univ_sum]
  have hpart (i : ι) : π.part i ∈ π.parts := π.part_mem.2 (mem_univ i)
  have hmem (i : ι) : i ∈ π.part i := π.mem_part (mem_univ i)
  have hsame (H : (b : π.parts) → b.val → α) (b c : π.parts) (hbc : b = c) (i : ι)
      (hb : i ∈ b.val) (hc : i ∈ c.val) : H b ⟨i, hb⟩ = H c ⟨i, hc⟩ := by
    subst hbc
    rfl
  have hinv (H : (b : π.parts) → b.val → α) (b : π.parts) (i : b.val) :
      H ⟨π.part i.val, hpart i.val⟩ ⟨i.val, hmem i.val⟩ = H b i :=
    hsame H _ b (Subtype.ext (π.part_eq_of_mem b.property i.property)) _ _ _
  refine sum_bij' (fun H _ i => H ⟨π.part i, hpart i⟩ ⟨i, hmem i⟩)
    (fun g _ b i => g i.val) ?_ ?_ ?_ ?_ ?_
  · intro H hH
    rw [Fintype.mem_piFinset] at hH ⊢
    exact fun i => Fintype.mem_piFinset.1 (hH ⟨π.part i, hpart i⟩) ⟨i, hmem i⟩
  · intro g hg
    rw [Fintype.mem_piFinset] at hg ⊢
    exact fun b => Fintype.mem_piFinset.2 fun i => hg i.val
  · intro H _
    funext b i
    exact hinv H b i
  · intro g _
    rfl
  · intro H _
    refine prod_congr rfl fun b _ => integral_congr_ae (ae_of_all _ fun ω => ?_)
    refine prod_congr rfl fun i _ => ?_
    simp only [hinv H b i]

/-- Joint cumulants are multilinear over finite sums. -/
theorem jointCumulant_sum (μ : Measure Ω) (F : ι → α → Ω → 𝕜) (I : ι → Finset α)
    (hF : ∀ (b : Finset ι) (g : b → α),
      Integrable (fun ω => ∏ i : b, F i.val (g i) ω) μ) :
    Bg.jointCumulant μ (fun i ω => ∑ x ∈ I i, F i x ω) =
      ∑ g ∈ Fintype.piFinset I, Bg.jointCumulant μ (fun i => F i (g i)) := by
  unfold Bg.jointCumulant
  rw [sum_comm]
  refine sum_congr rfl fun π _ => ?_
  rw [prod_parts_integral_sum μ F I hF π, mul_sum]

end SigmaModel.TiltCumulantSum
