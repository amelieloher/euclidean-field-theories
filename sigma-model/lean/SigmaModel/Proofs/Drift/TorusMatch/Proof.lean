module

public import SigmaModel.Proofs.Drift.TorusMatch.FormalTensor
public import SigmaModel.Proofs.Drift.TorusMatch.OutputTensor
public import SigmaModel.Proofs.Drift.TorusMatch.TensorBound
public import SigmaModel.Proofs.Drift.TorusMatch.ExpBudget
import SigmaModel.Proofs.Bg.Lattice.Green.Fourier

/-!
# DriftFormalTorusMatch
L2214–2243 and L2296–2308. Spatial winding gives the scalar error;
the common-chart rotation and the coupling change identify its coefficients.
Finite polynomial interpolation then gives all required tensor entries.
-/

public section

namespace SigmaModel

open Classical DriftTorusMatch
open scoped ENNReal

theorem DriftFormalTorusMatch.proof : DriftFormalTorusMatch.Stmt := by
  intro d hd φ hφ L _ hL hdy 𝒞 h hh σ K hσ
  by_cases hv : 𝒞.IsValid
  · by_cases hg : (ordinaryGrid φ L).IsRegular 𝒞.A
    · obtain ⟨E,a,hE,ha,hcmp⟩ := action_coeff_match d φ L hL 𝒞 h hh σ K hσ hv hg
      obtain ⟨M,hM,habsorb⟩ := absorb_power_exp 2 ha
      refine ⟨tensorConstant*E*M,a/2,mul_pos (mul_pos tensorConstant_pos hE) hM,by positivity,?_⟩
      intro 𝒯 κ C₀ ε hn hg' hs' hreg hbox i T' hT hj s _ hs
      rw [hs'] at hj
      intro P I m hm j hj'
      have hdata : FormalPolynomialData I d :=
        tower_polynomial_data (s := s) hreg hn hg' hs' hbox i
      have hj₃ : j < 3 := by rcases hm with rfl | rfl | rfl <;> omega
      let q : Fin 3 := ⟨j,hj₃⟩
      let k : Fin 3 := ⟨m/2-1+j,by rcases hm with rfl | rfl | rfl <;> omega⟩
      let f : (Site s s → Amb d) → ℝ := formalActionCoeff I k
      let g : (Site s s → Amb d) → ℝ := coupledActionCoeff T' (𝒯.α i) (𝒯.ζ i) k
      let B := (Fintype.card (Site s s):ℝ)*E*Real.exp (-a*s)
      let c := (Fintype.card (Site s s):ℝ) *
        (if k = 1 then (𝒯.out i).d₂ else if k = 2 then (𝒯.out i).d₄ else 0)
      obtain ⟨hf,hF⟩ := formal_action_polynomial hdata k
      obtain ⟨hg,hG⟩ := coupled_action_polynomial (hbox (i+1)) hh hT hj hs (𝒯.α i) (𝒯.ζ i) k
      have hb (v : Site s s → Amb d) (hv : ‖v‖ ≤ 1/4) : |f v-g v-c| ≤ B := by
        have he := matched_action_coeff_eq_coupled (L := L) hreg hs i hh
          (hbox (i+1)) hT hj v k
        have hcmp' := hcmp 𝒯 κ C₀ ε hn hg' hs' hreg hbox i s hs k v hv
        rw [he] at hcmp'
        exact hcmp'
      have hB : 0 ≤ B := by dsimp [B]; positivity
      have hm₁ : 0 < m := by rcases hm with rfl | rfl | rfl <;> decide
      have hm₆ : m ≤ 6 := by rcases hm with rfl | rfl | rfl <;> decide
      have hvol : (Fintype.card (Site s s):ℝ) ≤ (1+(s:ℝ))^2 := by
        simp only [Site,Fintype.card_prod,ZMod.card,Nat.cast_mul]
        nlinarith
      have hdecay : tensorConstant*B ≤ tensorConstant*E*M*Real.exp (-(a/2)*s) := by
        calc
          _ = tensorConstant*E*((Fintype.card (Site s s):ℝ)*Real.exp (-a*s)) := by
            unfold B
            ring
          _ ≤ tensorConstant*E*((1+(s:ℝ))^2*Real.exp (-a*s)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hvol (Real.exp_nonneg _))
              (mul_nonneg tensorConstant_pos.le hE.le)
          _ ≤ tensorConstant*E*(M*Real.exp (-(a/2)*s)) :=
            mul_le_mul_of_nonneg_left (habsorb s (by positivity))
              (mul_nonneg tensorConstant_pos.le hE.le)
          _ = _ := by ring
      unfold driftTensorNorm
      refine iSup_le fun J => iSup_le fun w => iSup_le fun hw => ?_
      simp only [zero_mul,Real.exp_zero,one_mul]
      apply ENNReal.ofReal_le_ofReal
      have hbound := tensor_bound_of_values hf hg hF hG hB hb hm₁ hm₆
        (show q.val ≤ 2 by omega) J w hw
      have hleft := formal_action_derivative hdata hm q k hj' rfl J w
      have hright := coupled_action_derivative (hbox (i+1)) hh hT hj hs
        (𝒯.α i) (𝒯.ζ i) hm q k hj' rfl J w
      change (q.val.factorial:ℝ)*driftDerivative f J w = _ at hleft
      change (q.val.factorial:ℝ)*driftDerivative g J w = _ at hright
      rw [mul_sub,hleft,hright] at hbound
      exact hbound.trans hdecay
    · refine ⟨1,1,by norm_num,by norm_num,?_⟩
      intro 𝒯 κ C₀ ε hn hg' hs' hreg
      exfalso
      apply hg
      have he := (hreg.adapted 0).regular.grid
      rw [hg'] at he
      exact he
  · refine ⟨1,1,by norm_num,by norm_num,?_⟩
    intro 𝒯 κ C₀ ε hn hg' hs' hreg
    exact (hv (hreg.adapted 0).valid).elim

end SigmaModel
