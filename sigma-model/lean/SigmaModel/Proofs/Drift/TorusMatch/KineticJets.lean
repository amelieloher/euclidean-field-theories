module

public import SigmaModel.Proofs.Drift.TorusMatch.ScaledReadout
public import SigmaModel.Proofs.Drift.TorusMatch.EnergyPath
import all SigmaModel.Proofs.Drift.TorusMatch.ScaledReadout
import all SigmaModel.Proofs.Drift.TorusMatch.FrameOuter
import all SigmaModel.Proofs.Drift.TorusMatch.SampleCongr
import SigmaModel.Proofs.Drift.FiniteJoint.Ray
import SigmaModel.Proofs.Spin.Output.Precision
import SigmaModel.Proofs.Spin.Rough.Gram
import SigmaModel.Proofs.Step.Symmetry.Bounds
import SigmaModel.Proofs.Drift.Finite.PartitionJets

/-!
# The three even kinetic coefficients in the common chart, L2221–2224
and L2243
-/

public section

namespace SigmaModel.DriftTorusMatch

open Classical Filter LowExpansionAux LowExpansionAux.FormalInput
open DriftFiniteJoint DriftTorus
open scoped Topology Matrix

variable {d L s : ℕ} [NeZero L] [NeZero s]
variable {𝒞 : StepClass} {𝒯 : FormalTower} {κ : ℕ → Lattice → ℝ}
variable {C : ℕ → Lattice → Lattice → ℝ} {ε : ℕ → EdgeCoef}

/-- The coarse kinetic energy read in the common chart has the same
Taylor coefficients as the scaled finite Gram formula. -/
theorem kinetic_coeff_match (hreg : 𝒯.IsRegular 𝒞 κ C ε)
    (i : ℕ) (v : Site s s → Amb d) (k : Fin 3) :
    let P := Periods.square s s
    let I := 𝒯.input i (𝒯.poly i) (Periods.square (L*s) (L*s)) P
    let m := 2*k.val+2
    ∑ y, driftEvalFormalOuter (PowerSeries.coeff m (I.energyAt y)) v =
      driftFiniteCoeff k.val (fun t => kineticGram
        (foldKernel P.lift P.proj (convKer (κ (i+1)))) (scaledGram v t)) := by
  let P := Periods.square s s
  let I := 𝒯.input i (𝒯.poly i) (Periods.square (L*s) (L*s)) P
  let m := 2*k.val+2
  let ψ : Leg (Site (L*s) (L*s)) (Site s s) → Amb (d+1) :=
    legValue (commonPole d) (pad ∘ v) 0
  let K := foldKernel P.lift P.proj (convKer (κ (i+1)))
  have h := hreg.adapted i
  have hκ : IsForm 𝒞.F (κ (i+1)) := hreg.tower.next i ▸ h.regular.form'
  have hroot : (ε (i+1)).IsRoot (κ (i+1)) 𝒞.c₀ 𝒞.c 𝒞.B :=
    hreg.tower.next i ▸ h.regular.root'
  have hGram : kerMul (kerT I.rows') I.rows' = K := by
    have hg := SpinRough.folded_root_gram P hroot h.valid.c_pos.le
      (by linarith [h.valid.d_lt,h.valid.d_pos] : 0 ≤ 𝒞.c₀)
    dsimp only [I,FormalTower.input,formalInput,FormalInput.rows',StepOps.fold]
    rw [h.regular.step.2.2.2.2,hreg.c₀_eq]
    exact hg
  have he : inner ℝ (ψ Leg.pole) (ψ Leg.pole) = 1 := by
    rw [real_inner_self_eq_norm_sq]
    simp [ψ,legValue,commonPole_norm]
  have hTaylor (y : Site s s) := path_energy_taylor I ψ he (fun _ => pad_tangent_eq _) y
  have hm : m ≤ 7 := by dsimp [m]; omega
  have hsum : ∑ y, (PowerSeries.coeff m (I.energyAt y)).eval ψ =
      iteratedDeriv m (fun g : ℝ => ∑ y, pathEnergy I ψ y g) 0 / (m.factorial : ℝ) := by
    rw [iteratedDeriv_fun_sum (fun y _ => (hTaylor y).smooth.of_le (by exact_mod_cast hm)),
      Finset.sum_div]
    apply Finset.sum_congr rfl
    intro y _
    rw [div_eq_inv_mul]
    exact ((hTaylor y).coeff m hm).2
  let f (t : ℝ) := kineticGram K (scaledGram v t)
  have hsmall (x : Site s s) : ∀ᶠ g : ℝ in 𝓝 0, g^2*‖v x‖^2 ≤ 1/4 :=
    ((show ContinuousAt (fun g : ℝ => g^2*‖v x‖^2) 0 by fun_prop
      ).eventually_lt_const (by norm_num)).mono fun _ h => h.le
  have hpath : (fun g : ℝ => ∑ y, pathEnergy I ψ y g) =ᶠ[𝓝 0] fun g => g^2*f (g^2) := by
    filter_upwards [Filter.eventually_all.mpr hsmall] with g hg
    rw [sum_path_energy,hGram]
    have hread (x : Site s s) : pathOut ψ x g = driftChart (g • v x) := by
      rw [pathOut_read]
      exact chartSpin_pad _ _
    simp_rw [hread,scaledChord_chart _ _ g (hg _) (hg _)]
    have hmass (x : Site s s) : ∑ y, K x y = 0 := kinetic_row_zero hκ x
    unfold f kineticGram scaledGram
    have hrow (x : Site s s) :
        ∑ y, K x y*(1+g^2*DriftFinite.scaledChord (v x) (v y) (g^2)) =
          g^2*∑ y, K x y*DriftFinite.scaledChord (v x) (v y) (g^2) := by
      simp only [mul_add,mul_one,Finset.sum_add_distrib,hmass,zero_add]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      ring
    simp only [hrow,← Finset.mul_sum,mul_div_assoc]
  have hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f := by
    have hg (x y : Site s s) : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun t => scaledGram v t x y) :=
      DriftFinite.scaledChord_smooth.comp (show ContDiff ℝ (↑(⊤ : ℕ∞))
        (fun t : ℝ => ((v x,v y),t)) by fun_prop)
    exact (kineticGram_smooth K).comp (contDiff_pi.mpr fun x => contDiff_pi.mpr fun y => hg x y)
  rw [(hpath.iteratedDeriv m).eq_of_nhds] at hsum
  rw [radial_jet f hf k] at hsum
  exact hsum

end SigmaModel.DriftTorusMatch
