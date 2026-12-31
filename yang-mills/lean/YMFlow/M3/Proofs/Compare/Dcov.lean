module

public import YMFlow.M3.Proofs.Compare.Cov
public import YMFlow.Lib.Resolvent.RJ2
public import YMFlow.Lib.SUChart.SUChart12
public import YMFlow.Lib.Taylor.Taylor23

/-!
# l.compare: covariance of `𝒟`, `𝒟_f`, `𝒟∘` and `𝒟∘⁺`

`𝒟` commutes with the magnetic translations (`𝒟 = (𝒟*)*`), `𝒟_f` is its flux scaling (`commMagnetic_fine`), `𝒟∘` is `𝒟_f`
with the columns of `bℤ⁴` set to zero (a set invariant under the coarse translations), and `𝒟∘⁺` is the fine block of
`𝒩₊` (x.joint (8)).
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Compare

open YMFlow YMFlow.M3 YMFlow.Lib.Ward

variable {N : ℕ} {b : ℕ}

theorem cm_D (X : Lie N) : (Dker0 X).CommMagnetic X linkSites ptSites ∧ (Dker0 X).CommColourX X := by
  have hM := YMFlow.Lib.Resolvent.commMagnetic_adj sok_pt.pos sok_link.pos (YMFlow.Lib.SUChart.commMagnetic_adj X)
    (YMFlow.Lib.SUChart.commColourX_adj X)
  have hC := YMFlow.Lib.Resolvent.commColourX_adj (YMFlow.Lib.SUChart.commColourX_adj X)
  rw [YMFlow.Lib.SUChart.adj_adj_Compositions] at hM hC
  exact ⟨hM, hC⟩

theorem cm_Df (hb : 1 ≤ b) (X : Lie N) :
    (Dker0 (fineX b X)).CommMagnetic X (fineLinkSites b) (finePtSites b) ∧ (Dker0 (fineX b X)).CommColourX X := by
  rw [YMFlow.Lib.Gaussian.Dker0_fineX]
  exact ⟨YMFlow.Lib.Resolvent.commMagnetic_fine hb (YMFlow.Lib.Resolvent.isFine_link b)
    (YMFlow.Lib.Resolvent.isFine_pt b) (cm_D X).1, YMFlow.Lib.Resolvent.commColourX_fluxScale (cm_D X).2 b⟩

open scoped Classical in
/-- Setting the columns of `bℤ⁴` to zero keeps the commutation with the magnetic translations. -/
theorem cm_mask {S : Type} {dS : SiteData S} {X : Lie N} {F : TKer N S (Pt ℤ)}
    (hF : F.CommMagnetic X dS (finePtSites b)) :
    TKer.CommMagnetic X dS (finePtSites b) (fun n s x => if InCoarseZ b x then 0 else F n s x) := by
  intro u _ n s x α β
  have hx := Lib.LatticeSym.inCoarseZ_shift b x u
  by_cases h : InCoarseZ b x
  · have h' : InCoarseZ b ((finePtSites b).shift u x) := hx.2 h
    simp only [TKer.eval, h', h, if_true, smul_zero, Finset.sum_const_zero, mul_zero, zero_mul,
      Matrix.zero_apply]
    exact YMFlow.Lib.Taylor.taylorCoeff_zero_fun n
  · have h' : ¬ InCoarseZ b ((finePtSites b).shift u x) := fun h'' => h (hx.1 h'')
    simp only [TKer.eval, h', h, if_false]
    exact hF u trivial n s x α β

theorem cm_fineD (hb : 1 ≤ b) (X : Lie N) :
    (fineD b X).CommMagnetic X (fineLinkSites b) (finePtSites b) ∧ (fineD b X).CommColourX X := by
  classical
  refine ⟨cm_mask (cm_Df hb X).1, fun n e x => ?_⟩
  simp only [fineD]
  split_ifs
  · simp
  · exact (cm_Df hb X).2 n e x

end YMFlow.M3.Proofs.Compare
