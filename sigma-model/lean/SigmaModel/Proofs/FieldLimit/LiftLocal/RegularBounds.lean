module

public import SigmaModel.Proofs.Mob.WeakPeriod.Bounds
public import SigmaModel.Proofs.Mob.WeakPeriod.Setup
public import SigmaModel.Proofs.FieldLimit.LiftLocal.ScaleData
public import SigmaModel.Proofs.Cost.FixedPrediction.ChordBounds

/-! FieldLiftLocal, L7999–L8002 and L8014–L8018: common observed-spin and
cell direction budgets. -/

public section

open MeasureTheory
open scoped ENNReal Matrix.Norms.L2Operator

namespace SigmaModel.FieldLiftLocalAux

/-- The three direction estimates and the trace estimate can share the same
error constant at the selected scale. -/
theorem cell_direction_bounds {n L R k : ℕ} [NeZero L] [NeZero R] (hn : 3 ≤ n)
    (β p : ℝ) (hβ : 0 < β) (hp : 1 ≤ p)
    (ρ : ℝ → ℝ) (c : ℝ) (S : ℕ → ℝ) (hSk : 1 ≤ S k)
    (a : Site R R) (Cdir Cmean Cgram Ctrace D : ℝ) (hD : Cdir+Cmean+Cgram+Ctrace ≤ D)
    (hcd : 0 ≤ Cdir) (hcm : 0 ≤ Cmean) (hcg : 0 ≤ Cgram) (hct : 0 ≤ Ctrace)
    (hy : ContDiff ℝ (⊤ : ℕ∞) (mobDirection (n := n) (L := L) ρ c S k))
    (hye : ∀ (g : Amb n ≃ₗᵢ[ℝ] Amb n) (q : Config (MobOffset (L^k)) n),
      mobDirection (L := L) ρ c S k (ambient (rotConfig g q)) =
        g (mobDirection (L := L) ρ c S k (ambient q)))
    (hd : eLpNorm (fun q => mobDirection (L := L) ρ c S k (ambient (mobCellSpins a q)) -
      meanDir q (square a (L^k))) (ENNReal.ofReal p) (torusLaw β R R n) ≤
        ENNReal.ofReal (Cdir*S k^(-(1:ℝ))))
    (hm : eLpNorm (fun q => meanDir q (square a (L^k)) - mobRightDir a (L^k) q)
      (ENNReal.ofReal p) (torusLaw β R R n) ≤ ENNReal.ofReal (Cmean/Real.sqrt (S k)))
    (hg : eLpNorm (fun q => mobGram (S k/β) (mobDirection (L := L) ρ c S k) (mobCellSpins a q) -
      mobProjection (mobRightDir a (L^k) q)) (ENNReal.ofReal p) (torusLaw β R R n) ≤
        ENNReal.ofReal (Cgram*mobEpsilon (S k)))
    (htr : TraceBound (n := n) β (S k) a (L^k)
      ((L : ℝ)^k*S k^(-(1:ℝ))) p (Ctrace*S k^(-(1/3 : ℝ)))) :
    MobCostDirectionBounds (n := n) (L := L) ρ c β S k a p (D*S k^(-(1/3 : ℝ))) ∧
    MobTraceEnvelope (n := n) β (S k) a (L^k) ((L : ℝ)^k*S k^(-(1:ℝ)))
      p (D*S k^(-(1/3 : ℝ))) := by
  have hε₀ : 0 ≤ mobEpsilon (S k) := Real.rpow_nonneg (by linarith) _
  have hinv : S k^(-(1:ℝ)) ≤ mobEpsilon (S k) :=
    Real.rpow_le_rpow_of_exponent_le hSk (by norm_num)
  have hsqrt := MobWeakPeriod.invSqrt_le_epsilon hSk
  have hd' := MobWeakPeriod.directionMoment hp (by positivity : 0 ≤ Cdir*S k^(-(1:ℝ)))
    (by positivity : 0 ≤ Cmean/Real.sqrt (S k)) _ _ _ hd hm
  have hdir : MobCostDirectionBounds (n := n) (L := L) ρ c β S k a p
      (D*S k^(-(1/3 : ℝ))) := by
    refine ⟨hy,hye,hd'.trans (ENNReal.ofReal_le_ofReal ?_),hg.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    · rw [div_eq_mul_one_div]
      calc
        _ ≤ Cdir*mobEpsilon (S k)+Cmean*mobEpsilon (S k) :=
          add_le_add (mul_le_mul_of_nonneg_left hinv hcd) (mul_le_mul_of_nonneg_left hsqrt hcm)
        _ = (Cdir+Cmean)*mobEpsilon (S k) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hε₀
    · exact mul_le_mul_of_nonneg_right (by linarith) hε₀
  have htrace := MobWeakPeriod.traceEnvelope hn (pow_pos (NeZero.pos L) k) hβ
    (mul_pos (pow_pos (by exact_mod_cast NeZero.pos L) _)
      (Real.rpow_pos_of_pos (by linarith) _)) a htr
  obtain ⟨E,hEm,hEext,hEn,hEa⟩ := htrace
  exact ⟨hdir,E,hEm,hEext,hEn.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (by linarith) hε₀)),hEa⟩

/-- At sufficiently large coarse periods the horizontal neighbor is distinct. -/
theorem coarse_neighbor_ne {T : ℕ → ℕ} [∀ i, NeZero (T i)] {k : ℕ} (hT : 2 ≤ T k)
    (x : (rectChain T T).Grp k) : x+((rectChain T T).per k).step 0 ≠ x := by
  intro he
  have h : (1 : ZMod (T k)) = 0 := by
    have h' := add_left_cancel (he.trans (add_zero x).symm)
    simpa [Periods.step,Periods.square,Bg.latticeStep,unitStep] using congrArg Prod.fst h'
  have h' := congrArg ZMod.val h
  let : Fact (1 < T k) := ⟨by omega⟩
  rw [ZMod.val_one, ZMod.val_zero] at h'
  omega

/-- The regular history carries positive transition strengths at all its levels. -/
theorem regular_history_steps {n L : ℕ} [NeZero L] (hn : 3 ≤ n) (hL : 2 ≤ L)
    {φ : ℝ → ℝ} {Ag : ℕ → ℝ} {K : StepRules} {A : ℝ}
    {σ : ℕ → ℕ → ℝ} (hK : LocRegularRules K φ L Ag A σ)
    {P D H M₀ β Pper : ℝ} (hH : 2 ≤ H) {s : StepScales n}
    {b B : ℕ → ℝ} {Y : ℕ → BulkPart ℝ n} {J k : ℕ}
    {T : ℕ → ℕ} [∀ i, NeZero (T i)]
    (hist : LiftRegularHistory (L := L) K H P D A M₀ β Pper s b B Y T T J k) :
    ∀ i < J, (K.grid i).IsRegular Ag ∧ 0 < b i := by
  intro i hi
  refine ⟨by rw [hK.2.1]; exact hK.1, zero_lt_one.trans_le ?_⟩
  have hs := hist.1
  exact Tools.one_le_strength (by simpa only [congrArg StepScales.L hs.1] using
      (Tools.stiffGamma_nonneg hn (show 1 ≤ L by omega)))
    (by simpa only [congrArg StepScales.H hs.1] using hH)
    (hs.2.2.2 i (hi.le.trans hist.2.1.le)).1

end SigmaModel.FieldLiftLocalAux
