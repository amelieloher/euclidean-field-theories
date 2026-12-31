module

public import SigmaModel.Proofs.Step.LowExpansion.MatrixBlocks
public import SigmaModel.Proofs.Step.LowExpansion.SampleContext
public import SigmaModel.Proofs.Step.LowExpansion.UniformInputs
public import SigmaModel.Proofs.Step.LowExpansion.RotationScales

/-! Complete-window hypotheses for the two endpoint numerator comparisons (L2036–L2060). -/

public section

namespace SigmaModel.LowExpansionAux

open Classical

variable {n : ℕ} {X₀ : StepData} {K J : ℝ} {k : ℕ} {Y : Lattice} {B : Finset Lattice}
  (P : PlaneInputs n X₀ K) (hK : 1 ≤ K) (hX : X₀.IsLarge k J)
  (hJ : 1000*(K+2) ≤ J) (hk : 9 ≤ k)

local notation "X" => X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩
local notation "I" => X₀.shortIn n
local notation "R" => matrixBlocks X₀ Y

include hX in
theorem large_eps_pos : 0 < X₀.eps := by
  unfold StepData.eps
  exact inv_pos.mpr (Real.sqrt_pos.mpr (zero_lt_one.trans_le hX.normal.strength))

include hX in
theorem large_eps_le_one : X₀.eps ≤ 1 := by
  unfold StepData.eps
  exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hX.normal.strength)

include P hJ hX in
theorem setup_scale : 1000*((X₀.g.side:ℝ)+2) ≤ X₀.M :=
  (by linarith [P.sideUpper] : 1000*((X₀.g.side:ℝ)+2) ≤ J).trans hX.range.1

include P hJ hK hX in
theorem setup_wide : wide X₀.g Periods.plane X₀.M 21 {Y} ⊆ Periods.plane.ball X₀.M' Y := by
  apply wide21_inside_ball _ _ _ _ P.sideLower _ hX.ratioM.2
  exact_mod_cast (show (100:ℝ) ≤ X₀.M' by linarith [hX.range.2])

variable (Z : (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩).free B ∅ × Fin n → ℝ) (V : Config Lattice n)
  (hZ : Z ∈ (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩).calm B K)
  (hB : Periods.plane.ball X₀.M' Y ⊆ B)
  (hV : ∀ e ∈ Periods.plane.bondsIn (Periods.plane.ball X₀.M' Y),
    ‖Periods.plane.diff V e‖ < 4*X₀.u')

include P hK hX hJ hk hB hV in
theorem setup_context : SampleContext (X₀ := X₀) (B := B) (Y := Y) (V := V) Z := by
  have hscale := setup_scale P hX hJ
  have he := large_eps_pos hX
  refine ⟨P.grid,P.avg,hscale,?_,?_,hB,he.ne',?_,P.covariance B⟩
  · rw [plane_ker_eq]
    exact P.root
  · rw [plane_ker_eq]
    exact P.root'
  · intro z hz
    have hch := common_chord_read X₀ hX Y V hV z hz
    have hbig := hX.normal.big
    have hu' : X₀.u' ≤ 4*(X₀.eps*X₀.p) := by linarith [hX.ratioU.2.2,hX.window.2]
    have hM : (X₀.M':ℝ) ≤ X₀.big := by
      have hM₀ : (X₀.M':ℝ) ≤ X₀.M := by exact_mod_cast hX.ratioM.1
      unfold StepData.big
      linarith [hX.one_le_p]
    have hp : X₀.p ≤ X₀.big := by unfold StepData.big; linarith [Nat.cast_nonneg (α := ℝ) X₀.M]
    refine hch.trans ?_
    calc
      _ ≤ 32 * X₀.big^2 * X₀.eps := by
        calc
          _ ≤ 8*(4*(X₀.eps*X₀.p))*X₀.M' := by gcongr
          _ ≤ 8*(4*(X₀.eps*X₀.big))*X₀.big := by gcongr
          _ = _ := by ring
      _ ≤ J * X₀.big^k * X₀.eps :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (by linarith) (pow_le_pow_right₀ hbig (by omega))
            (pow_nonneg (zero_le_one.trans hbig) _) (by linarith)) he.le
      _ ≤ 1 := hX.small

include P hX hJ hZ hB hV in
theorem setup_short (o : Lattice) (ho : o ∈ R) (e : EdgeOf Lattice)
    (he : endWeight (X).g (X).T (X).T' e o ≠ 0) :
    ‖(X).T.diff ((X).calmState B V Z).q e‖ ≤ X₀.u/2 := by
  have hW : wide (X).g (X).T' (X).M 1 {o} ⊆ Periods.plane.ball X₀.M' Y :=
    (IntegralBase.wide_mono (X).g (X).T' (X).M (show (1:ℝ) ≤ 20 by norm_num)
      (Finset.Subset.refl _)).trans (Finset.mem_filter.mp ho).2
  have hgood : (X).IsGood ⟨B,∅,V,fun x => (X).parent V x⟩
      (wide (X).g (X).T' (X).M 1 {o}) := by
    intro f hf _
    apply hV f
    change f ∈ Periods.plane.bondsIn _ at hf
    simp only [Periods.bondsIn,Finset.mem_filter,Finset.mem_product,Finset.mem_univ,and_true]
      at hf ⊢
    exact ⟨hW hf.1,hW hf.2⟩
  have hM : 0 < X₀.M := by
    have hh := setup_scale P hX hJ
    exact_mod_cast (show (0:ℝ) < X₀.M by linarith [Nat.cast_nonneg (α := ℝ) X₀.g.side])
  have hh := P.margin hM (zero_le_one.trans hX.one_le_p) B V Z o (hW.trans hB) hgood hZ e he
  exact hh.le.trans (by
    change X₀.u/8 ≤ X₀.u/2
    linarith [hX.ratioU.1])

include hX hJ hK in
theorem setup_range : 400 ≤ X₀.M := by
  exact_mod_cast (show (400:ℝ) ≤ X₀.M by linarith [hX.range.1])

end SigmaModel.LowExpansionAux



