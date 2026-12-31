module

public import SigmaModel.Proofs.FieldLimit.LiftLocal.ArrayBounds
public import SigmaModel.Proofs.FieldLimit.Scale.Scale

/-! FieldLiftLocal, L7999–L8003: localized field mass and difference budgets. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.FieldLiftLocalAux

/-- Monotonicity of the weighted jet of the scalar profile. -/
theorem fieldJet_mono {i j : ℕ} (h : i ≤ j) (f : E2 → ℝ) :
    fieldJet i f ≤ fieldJet j f := by
  unfold fieldJet
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))

/-- The finite masses, their support, and the folded counting bounds. -/
theorem profile_bounds (ζ h : E2 → ℝ) (hζ : IsFieldCutoff ζ) (hh : IsAnchorWeight h) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℝ), 1 ≤ m → ∀ f : E2 → ℝ,
      ContDiff ℝ 4 f → fieldJet 4 f < (⊤ : ℝ≥0∞) →
      let w := fieldWeight m⁻¹ (fieldLocalize ζ h m f)
      (Function.support w).Finite ∧
        (∀ z, w z ≠ 0 → ∀ i, |(z i : ℝ)| ≤ 3*m^2) ∧
        ∀ (T : ℕ → ℕ) [∀ j, NeZero (T j)] (k : ℕ), 32*m^2 < T k →
          ∀ o : Lattice,
            let X := rectChain T T
            let W := X.fieldCoarseWeight k o w
            Real.sqrt (∑ x, W x^2) ≤ C * (fieldJet 4 f).toReal / m ∧
              Real.sqrt (∑ e : EdgeOf (X.Grp k), (W (e.1+(X.per k).step e.2)-W e.1)^2) ≤
                2*C * (fieldJet 4 f).toReal / m^2 ∧
              Real.sqrt (∑' z, w z^2) ≤ C * (fieldJet 4 f).toReal / m := by
  obtain ⟨C,hC,hw⟩ := FieldWeights.proof ζ h hζ hh
  obtain ⟨_,_,hloc⟩ := FieldLocalization.proof ζ h hζ hh 1
  refine ⟨C,hC,?_⟩
  intro m hm f hf hj w
  have hf' : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hj' := (fieldJet_mono (by decide : 1 ≤ 4) f).trans_lt hj
  obtain ⟨hfin,_,hbd⟩ := hw m hm f hf' hj'
  have hs := (hloc m hm f hf' hj').2.2.2.1
  have hcoord z hz i := FieldValueGamma.weight_coord hm hs (z := z) hz i
  refine ⟨hfin,hcoord,?_⟩
  intro T _ k hT o X W
  let M := C * (fieldJet 4 f).toReal
  have hm' : 0 < m := by linarith
  have hbound : ∑ i : Fin 2,
      ((∑' z, |w z|) + m * Real.sqrt (∑' z, w z^2) +
        m * (∑' z, |w (z+Bg.latticeStep i)-w z|) +
        m^2 * Real.sqrt (∑' z,(w (z+Bg.latticeStep i)-w z)^2)) ≤ M :=
    hbd.trans (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hj.ne
      (fieldJet_mono (by decide : 1 ≤ 4) f)) hC.le)
  have hnon (i : Fin 2) : 0 ≤ (∑' z, |w z|) + m * Real.sqrt (∑' z, w z^2) +
        m * (∑' z, |w (z+Bg.latticeStep i)-w z|) +
        m^2 * Real.sqrt (∑' z,(w (z+Bg.latticeStep i)-w z)^2) := by
    positivity
  have hterm (i : Fin 2) := (Finset.single_le_sum (fun j _ => hnon j)
    (Finset.mem_univ i)).trans hbound
  have hmass : 0 ≤ ∑' z, |w z| := by positivity
  have hdiff (i : Fin 2) : 0 ≤ ∑' z, |w (z+Bg.latticeStep i)-w z| := by positivity
  have hb₀ : Real.sqrt (∑' z, w z^2) ≤ M / m := by
    apply (le_div_iff₀ hm').mpr
    linarith [hterm 0, hmass,
      mul_nonneg hm'.le (hdiff 0),
      mul_nonneg (sq_nonneg m) (Real.sqrt_nonneg (∑' z,(w (z+Bg.latticeStep 0)-w z)^2))]
  have hb₁ (i : Fin 2) : Real.sqrt (∑' z,(w (z+Bg.latticeStep i)-w z)^2) ≤ M / m^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hm')).mpr
    linarith [hterm i, hmass,
      mul_nonneg hm'.le (Real.sqrt_nonneg (∑' z, w z^2)),
      mul_nonneg hm'.le (hdiff i)]
  obtain ⟨he,hed⟩ := folded_weights hm k hT o w hfin hcoord
  refine ⟨he ▸ hb₀, ?_, hb₀⟩
  have he' : (∑ e : EdgeOf (X.Grp k), (W (e.1+(X.per k).step e.2)-W e.1)^2) =
      ∑ i : Fin 2, ∑ x, (W (x+(X.per k).step i)-W x)^2 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  rw [he', Fin.sum_univ_two, hed 0, hed 1]
  have hA : 0 ≤ ∑' z, (w (z+Bg.latticeStep 0)-w z)^2 := by positivity
  have hB : 0 ≤ ∑' z, (w (z+Bg.latticeStep 1)-w z)^2 := by positivity
  have hsum : Real.sqrt ((∑' z, (w (z+Bg.latticeStep 0)-w z)^2) +
      ∑' z, (w (z+Bg.latticeStep 1)-w z)^2) ≤
      Real.sqrt (∑' z, (w (z+Bg.latticeStep 0)-w z)^2) +
        Real.sqrt (∑' z, (w (z+Bg.latticeStep 1)-w z)^2) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt hA, Real.sq_sqrt hB,
      mul_nonneg (Real.sqrt_nonneg (∑' z, (w (z+Bg.latticeStep 0)-w z)^2))
        (Real.sqrt_nonneg (∑' z, (w (z+Bg.latticeStep 1)-w z)^2))]
  refine hsum.trans ?_
  calc
    _ ≤ M/m^2 + M/m^2 := add_le_add (hb₁ 0) (hb₁ 1)
    _ = _ := by dsimp [M]; ring

end SigmaModel.FieldLiftLocalAux
