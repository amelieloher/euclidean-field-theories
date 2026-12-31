module

public import SigmaModel.Proofs.Drift.TorusMatch.FoldInvariant
public import SigmaModel.Proofs.Drift.TorusMatch.PolynomialCut
public import SigmaModel.Proofs.Drift.TorusMatch.UniformKernels
import all SigmaModel.Proofs.Drift.TorusMatch.Truncation
import SigmaModel.Proofs.Step.FormalBounds.Assembly
import SigmaModel.Proofs.Step.FormalBounds.Parts
import SigmaModel.Proofs.Obs.Energy.PrecisionKernel
import SigmaModel.Proofs.Step.FormalContraction.ScaleBounds

/-!
# Uniform coefficient approximation by finite stencils, L1962–L1963 and L2238

The same cut plane kernels and polynomial displacement families approximate
the connected formal coefficients on the plane and on compatible quotients.
-/

public section

namespace SigmaModel.DriftTorusMatch

open ObsTorus FormalContraction

private theorem bound_mono_ops {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    {g : StepGrid} {T : Periods X} {U : Periods Y} {O : StepOps X Y} {r B D : ℝ}
    (h : O.SmallOn g T U r B) (hBD : B ≤ D) :
    O.SmallOn g T U r D :=
  ⟨ObsEnergy.kernel_mono h.cov hBD hBD, ObsEnergy.kernel_mono h.pred hBD hBD,
    ObsEnergy.kernel_mono h.avg hBD hBD, ObsEnergy.kernel_mono h.root hBD hBD,
    ObsEnergy.kernel_mono h.root' hBD hBD, ObsEnergy.kernel_mono h.isoM hBD hBD,
    ObsEnergy.kernel_mono h.isoN hBD hBD⟩

/-- Uniform per-origin approximation of the two formal Wick cumulants.
The cut is made before periodization, which retains the labelled lifts. -/
theorem uniform_formal_cut (𝒞 : StepClass) (hValid : 𝒞.IsValid)
    (g : StepGrid) (hgrid : g.IsRegular 𝒞.A) (n : ℕ)
    (sym : Finset (Bool × Bool × Bool)) (hsym : sym.Nonempty)
    (h N : ℝ) (hh : 0 < h) (hN : 0 ≤ N) (σ : ℕ × ℕ → ℝ)
    (hσ : ∀ p ∈ polyOrders, 2*h ≤ σ p) :
    ∃ q E c : ℝ, 0 < q ∧ 0 < E ∧ 0 < c ∧
      ∀ (O : StepOps Lattice Lattice) (κ : Lattice → ℝ)
        (C : Lattice → Lattice → ℝ) (ε ε' : EdgeCoef),
        O.IsRegularStep g 𝒞.A 𝒞.F 𝒞.c₀ 𝒞.c 𝒞.B κ C ε ε' →
      ∀ (p : PolyCoef), InBox σ (fun _ => N) p →
      ∀ (X Y : Type) [AddCommGroup X] [AddCommGroup Y] (T : Periods X) (U : Periods Y),
        T.IsCoarse g U → ∀ R : ℝ, 0 ≤ R → ∀ y : Y,
        let I := formalInput n 𝒞.c₀ sym g O p T U
        let J := formalInput n 𝒞.c₀ sym g
          (cutOps g Periods.plane Periods.plane O R) (cutPoly p R) T U
        (I.second y - J.second y).NormLe (anchorWeight g T U q y)
          (E * Real.exp (-c*R)) ∧
        (I.fourth y - J.fourth y).NormLe (anchorWeight g T U q y)
          (E * Real.exp (-c*R)) ∧
        (∀ j ≤ 5, (I.lowCoef j y - J.lowCoef j y).NormLe (anchorWeight g T U q y)
          (E * Real.exp (-c*R))) ∧
        (∀ j ≤ 5, (I.term j y - J.term j y).NormLe (anchorWeight g T U q y)
          (E * Real.exp (-c*R))) := by
  obtain ⟨r,B,hr,hB,hsmall⟩ := uniform_smallOn 𝒞 hValid g hgrid
  let D := max B N
  let c := min (r/2) h
  let M := B + (1+3*polyWeight h (1,0)^2)*N
  have hc : 0 < c := lt_min (by positivity) hh
  have hM : 0 < M := by dsimp [M]; positivity
  obtain ⟨q,K,hq,hK,hcoeff⟩ := FormalBounds.proof n g.side 𝒞.c₀ (r/2) D
    (fun _ => h) (by positivity) (fun _ => hh)
  refine ⟨q,K*M,c,hq,mul_pos hK hM,hc,?_⟩
  intro O κ C ε ε' hO p hp X Y _ _ T U hTU R hR y
  let O' := cutOps g Periods.plane Periods.plane O R
  let p' := cutPoly p R
  let δ := M * Real.exp (-c*R)
  have hδ : 0 ≤ δ := by dsimp only [δ]; positivity
  have hb := hsmall O κ C ε ε' hO
  have hInv := regular_foldInvariant hValid hO T U hTU
  have hInv' := cutOps_invariant hgrid.lawful T U hTU hInv R
  have ht := fold_smallOn hgrid.lawful T U hTU hInv hr.le hb
  have ht' := fold_smallOn hgrid.lawful T U hTU hInv' hr.le (cutOps_small hb R)
  have htD := bound_mono_ops (smallOn_rate ht (show r/2 ≤ r by linarith)) (le_max_left B N)
  have htD' := bound_mono_ops (smallOn_rate ht' (show r/2 ≤ r by linarith)) (le_max_left B N)
  have hd₁ : Real.exp (-(r/2)*R)*B ≤ δ := by
    have he := Real.exp_le_exp.mpr (show -(r/2)*R ≤ -c*R by
      nlinarith only [mul_le_mul_of_nonneg_right (min_le_left (r/2) h) hR])
    have hbM : B ≤ M := le_add_of_nonneg_right (by positivity)
    exact (mul_le_mul he hbM hB.le (Real.exp_nonneg _)).trans_eq (mul_comm _ _)
  have hdiff := bound_mono_ops (folded_cut_tail hgrid.lawful T U hTU hInv hr.le hb R) hd₁
  obtain ⟨hp₀,hp',hpd⟩ := cutPoly_box hh.le hσ hp R
  have hpD : InBox (fun _ => h) (fun _ => D) p :=
    box_mono hp₀ (fun _ _ => le_max_right B N)
  have hpD' : InBox (fun _ => h) (fun _ => D) p' :=
    box_mono hp' (fun _ _ => le_max_right B N)
  have hd₂ : (1+3*polyWeight h (1,0)^2)*Real.exp (-h*R)*N ≤ δ := by
    have he := Real.exp_le_exp.mpr (show -h*R ≤ -c*R by
      nlinarith only [mul_le_mul_of_nonneg_right (min_le_right (r/2) h) hR])
    have hNM : (1+3*polyWeight h (1,0)^2)*N ≤ M := by
      dsimp [M]
      linarith
    calc
      _ = Real.exp (-h*R)*((1+3*polyWeight h (1,0)^2)*N) := by ring
      _ ≤ Real.exp (-c*R)*M := mul_le_mul he hNM (by positivity) (Real.exp_nonneg _)
      _ = δ := mul_comm _ _
  have hpDiff : InBox (fun _ => h) (fun _ => δ) (p-p') :=
    box_mono hpd (fun _ _ => hd₂)
  have hres := (hcoeff g sym hgrid.lawful rfl hsym X Y T U hTU
    (O.fold T U) p htD hpD).2.2 (O'.fold T U) p' δ hδ htD' hpD' hdiff hpDiff y
  dsimp only
  rw [show K*M*Real.exp (-c*R) = K*δ by dsimp [δ]; ring]
  refine ⟨hres.2.2.1,hres.2.2.2.1,hres.2.1,?_⟩
  intro j hj
  have hh' := hres.1 (j+2) (by omega)
  rw [map_sub] at hh'
  exact hh'

end SigmaModel.DriftTorusMatch
