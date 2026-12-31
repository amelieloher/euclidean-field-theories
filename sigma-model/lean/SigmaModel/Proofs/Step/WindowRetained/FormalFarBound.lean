module

public import SigmaModel.Proofs.Step.WindowRetained.FormalOriginCumulants
public import SigmaModel.Proofs.Step.WindowRetained.FarWindowJets
public import SigmaModel.Proofs.Step.WindowRetained.ScaleAbsorb
public import SigmaModel.Proofs.Step.WindowRetained.FormalBounds
public import SigmaModel.Proofs.Step.LowExpansion.FormalSizes
public import SigmaModel.Proofs.Step.Contraction.JetSums

/-! The formal connected Wick terms at outer origins have exponentially
small jets, LowWindowRetainedBound, L2050–L2055. -/

public section

namespace SigmaModel.WindowRetained

open Classical Finset MeasureTheory WindowTail LowExpansionAux FormalContraction

theorem formal_far_bound (n : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (X₀ : StepData) (K J₀ : ℝ) (s : ℕ), 1 ≤ K → 8*K ≤ J₀ →
      9*connectedConstant n 3000 3000 K*K*K*C ≤ J₀ → 24003 ≤ s →
      X₀.IsLarge s J₀ → RetainedFormalData n K X₀ →
      X₀.u'*(1+2*(X₀.M':ℝ))^8 ≤ 1 →
      let X := X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩
      ∀ Y o B W, (X₀.M':ℝ)/2 < Periods.plane.dist Y o →
      (∀ (V : Config Lattice n) (p : ℕ × ℕ), p.1 ≤ 5 → p.2 ≤ 5 →
        formalPair X₀ Y B W o p V =
          X₀.eps^p.1*X₀.eps^p.2*
            (gramCov n (X₀.shortIn n).ops.cov
              (((X₀.shortIn n).term p.1 Y).inWindow (X.windowLegs W))
              (((X₀.shortIn n).term p.2 o).inWindow (X.windowLegs W))).eval
                (X₀.legs Y V 0)) →
      Periods.plane.SmoothLe 8 X₀.u' Y (Periods.plane.bondsIn (Periods.plane.ball X₀.M' Y))
        (formalCovSum (n := n) X₀ Y B W o) (36*X₀.eps^6) := by
  obtain ⟨C,hC,hfar⟩ := far_pair_jet n
  refine ⟨C,hC,?_⟩
  intro X₀ K J₀ s hK hJ hJ' hs hX hF hsmall X Y o B W ho he
  obtain ⟨q,c,B₀,N,hq,hc,hB,hN,hF⟩ := hF
  have hK₀ := zero_le_one.trans hK
  have H : TailBounds (X₀.shortIn n) 3000 q c K K :=
    ⟨hF.lawful,hF.coarse,hF.q_pos,hF.c_pos,hK₀,hK₀,
      kernel_bound_mono hF.cov hB hB,fun o j hj => norm_mono (hF.terms o j hj) hN,hF.degree⟩
  have hu := hX.ratioU.1.trans_le hX.ratioU.2.1
  have hrate : J₀⁻¹ ≤ K⁻¹/8 := by
    have h := inv_anti₀ (by positivity : 0 < 8*K) hJ
    rw [mul_inv] at h
    linarith
  let A := 9*connectedConstant n 3000 3000 K*K*K*C
  have hA : 0 ≤ A := by dsimp [A]; positivity [connectedConstant_nonneg n 3000 3000 hK₀]
  have habs := spatial_tail_absorb hX (by linarith) hA hJ'
    (a := 0) (b := 24000) (c := K⁻¹/8) (by omega) (by omega) hrate
  let S := ((range 6) ×ˢ range 6).filter (fun p => p.1+p.2 < 6)
  have hpair (p : ℕ × ℕ) (hp : p ∈ S) :
      Periods.plane.SmoothLe 8 X₀.u' Y (Periods.plane.bondsIn (Periods.plane.ball X₀.M' Y))
        (formalPair (n := n) X₀ Y B W o p) (X₀.eps^6) := by
    have hp' := mem_product.mp (mem_filter.mp hp).1
    have h₁ : p.1 ≤ 5 := by have := mem_range.mp hp'.1; omega
    have h₂ : p.2 ≤ 5 := by have := mem_range.mp hp'.2; omega
    have HH := hfar X₀ q c K K H hX.normal.strength hsmall hu.le Y o (X.windowLegs W) _ _ h₁ h₂
    have H' := smoothLe_mul_const HH (X₀.eps^p.1*X₀.eps^p.2)
    apply smoothLe_mono_real (Tools.smoothLe_congr_test hu H' (fun V _ => (he V p h₁ h₂).symm))
    obtain ⟨hg,hg₁,_,_⟩ := eps_properties X₀ hX.normal.strength
    rw [abs_of_nonneg (by positivity)]
    have hmin : K⁻¹ ≤ min q c := le_min hq hc
    have hdist : (X₀.M:ℝ)/4 ≤ Periods.plane.dist Y o := by linarith [hX.ratioM.2]
    have hdec : -(min q c/2)*Periods.plane.dist Y o ≤ -(K⁻¹/8)*X₀.M := by
      nlinarith only [mul_le_mul hmin hdist (by positivity : 0 ≤ (X₀.M:ℝ)/4)
        ((inv_nonneg.mpr hK₀).trans hmin)]
    calc
      _ ≤ 1*(9*(connectedConstant n 3000 3000 K*K*K*Real.exp (-(K⁻¹/8)*X₀.M))*
          (C*X₀.b^24000)) := by
        have hC₀ : 0 ≤ connectedConstant n 3000 3000 K :=
          connectedConstant_nonneg n 3000 3000 hK₀
        have hscalar : X₀.eps^p.1*X₀.eps^p.2 ≤ 1 := by
          calc
            _ ≤ 1*1 := mul_le_mul (pow_le_one₀ hg.le hg₁)
              (pow_le_one₀ hg.le hg₁) (pow_nonneg hg.le _) zero_le_one
            _ = _ := one_mul _
        exact mul_le_mul hscalar
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hdec) (by positivity))
              (by norm_num)) (by positivity [hX.normal.strength]))
          (by positivity [hX.normal.strength]) zero_le_one
      _ = A*X₀.big^0*X₀.b^24000*Real.exp (-(K⁻¹/8)*X₀.M) := by
        dsimp [A]; rw [pow_zero]; ring
      _ ≤ _ := habs
  have Hsum := smoothLe_sum_real S (formalPair X₀ Y B W o) (fun _ => X₀.eps^6) hpair
  apply smoothLe_mono_real Hsum
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show S.card ≤ 36 by decide))
    (pow_nonneg hX.normal.eps_pos.le _)

end SigmaModel.WindowRetained
