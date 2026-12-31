module

public import SigmaModel.Proofs.Step.Taylor.EnergyAtomJets
public import SigmaModel.Proofs.Step.Taylor.EnergyCoeffBounds

/-! Energy remainder and omitted graphs of ModelTaylor (L2081–L2086). -/

public section

namespace SigmaModel.ModelTaylorAux

open Classical Tools ObsFold

/-- The energy restoration error is sixth order plus an exponentially small graph tail.
The quartic part has its own fourth-order budget. -/
theorem energy_error_jets :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {n : ℕ} (R : Restoration ℝ n) (X : StepData)
      (Y : Lattice) (V : Config Lattice n) (u B c K : ℝ),
      0 ≤ B → B ≤ 1 → 0 ≤ c → 0 ≤ K → 96 ≤ (R.M : ℝ) → 0 < X.eps →
      R.sym = X.sym → X.sym.Nonempty → R.M = X.M' →
      0 ≤ X.S.c₀ → X.S.c₀ = R.geom.c₀ → R.geom.c₀ ≤ 1 →
      (∀ e f, X.O.root' e f = rootEntry R e f) →
      KernelLe (fun e f => Periods.plane.dist e.1 f.1) c (rootEntry R) K K →
      (∀ γ ∈ X.sym, ∀ j,
        Gram.IsMoved (symMap γ) ((X.formalIn n).energyCoef j) ((X.formalIn n).energyCoef j)) →
      (∀ x, JetAt 8 u (fun v => (clipped X Y v x : Amb n) - (v Y : Amb n)) V B) →
      (∀ x, JetAt 8 u (fun v => tang (v Y : Amb n) (clipped X Y v x)) V B) →
      let I := X.formalIn n
      JetAt 8 u (fun v =>
        X.eps ^ 2 * (I.energyCoef 2).eval (originLegs X Y v) +
        X.eps ^ 4 * (I.energyCoef 4).eval (originLegs X Y v) -
        R.energyRaw.gather Periods.plane R.M Y (Periods.plane.ball R.M Y)
          (Periods.plane.bondsIn (Periods.plane.ball R.M Y)) v) V
        (C * (2 * (1 + K ^ 2)) * B ^ 6 +
          C * (2 * K ^ 2 * Real.exp (-c * ((R.M : ℝ) / 32))) * B ^ 2) ∧
      JetAt 8 u (fun v => X.eps ^ 4 * (I.energyCoef 4).eval (originLegs X Y v)) V
        (C * (2 * (1 + K ^ 2)) * B ^ 4) := by
  obtain ⟨C, hC, hatom⟩ := energy_atom_jets
  refine ⟨C, hC, ?_⟩
  intro n R X Y V u B c K hB hB₁ hc hK hM hg hs hsym hMR hc₀ hce hc₁ hroot
    hkernel hSym hrel htan
  let I := X.formalIn n
  let F := R.star Y ×ˢ (readEdges X Y ×ˢ readEdges X Y)
  let a (l : EdgeOf Lattice × EdgeOf Lattice × EdgeOf Lattice) :=
    |energyPairCoeff R Y l.1 l.2.1 l.2.2|
  let W (l : EdgeOf Lattice × EdgeOf Lattice × EdgeOf Lattice) (v : Config Lattice n) :=
    R.squareAvg Y l.1 l.2.1 l.2.2 (clipped X Y v)
  let kept (l : EdgeOf Lattice × EdgeOf Lattice × EdgeOf Lattice) :=
    R.squareGraph Y l.2.1 l.2.2 ⊆ Periods.plane.bondsIn (Periods.plane.ball R.M Y)
  have hsum : ∑ l ∈ F, a l ≤ 2 * (1 + K ^ 2) := by
    simpa only [F, a, Finset.sum_product] using
      energyCoeff_sum_le R Y hc hK (hce ▸ hc₀) hc₁ hkernel (readEdges X Y)
  have htail : ∑ l ∈ F, (if kept l then 0 else a l) ≤
      2 * K ^ 2 * Real.exp (-c * ((R.M : ℝ) / 32)) := by
    simpa only [F, a, kept, Finset.sum_product] using
      energyCoeff_tail_le R Y hc hK hkernel (readEdges X Y) R.M hM
  have hA : AbsBound X.O.root' := by
    have ha := AbsBound.of_weighted hc (fun e f => Tools.dist_nonneg _ _ _) hkernel
    rw [show X.O.root' = rootEntry R by ext e f; exact hroot e f]
    exact ha
  have hEq (v : Config Lattice n) := energy_match R X Y v hg hs hsym hc₀ hce hroot hA hSym
  have hGather (v : Config Lattice n) := gathered_energy_finite R X hs hMR Y v
  have hAtom (l : EdgeOf Lattice × EdgeOf Lattice × EdgeOf Lattice) :=
    hatom R X Y V u B hB hB₁ hrel htan l
  have hRem (l : EdgeOf Lattice × EdgeOf Lattice × EdgeOf Lattice) :
      JetAt 8 u (fun v => tangentAtom R X Y l v + normalAtom R X Y l v - W l v)
        V (C * a l * B ^ 6) := by
    convert jetAt_smul (hAtom l).2.2 (-1) using 1
    · funext v
      simp only [W, neg_one_smul]
      ring
    · simp [a]
  have hRsum := jetAt_sum F (fun l v => tangentAtom R X Y l v + normalAtom R X Y l v - W l v)
    (fun l => C * a l * B ^ 6) (fun l _ => hRem l)
  have hTsum := jetAt_sum F (fun l v => if kept l then 0 else W l v)
    (fun l => C * (if kept l then 0 else a l) * B ^ 2) (fun l _ => by
      by_cases hl : kept l
      · simpa [hl] using (jetAt_const (G := Lattice) (r := 8) (u := u) (V := V) (0 : ℝ))
      · simpa [hl, W, a] using (hAtom l).1)
  have hNsum := jetAt_sum F (fun l => normalAtom R X Y l) (fun l => C * a l * B ^ 4)
    (fun l _ => (hAtom l).2.1)
  have hE : (fun v => X.eps ^ 2 * (I.energyCoef 2).eval (originLegs X Y v) +
      X.eps ^ 4 * (I.energyCoef 4).eval (originLegs X Y v) -
      R.energyRaw.gather Periods.plane R.M Y (Periods.plane.ball R.M Y)
        (Periods.plane.bondsIn (Periods.plane.ball R.M Y)) v) =
      fun v => (∑ l ∈ F, (tangentAtom R X Y l v + normalAtom R X Y l v - W l v)) +
        ∑ l ∈ F, if kept l then 0 else W l v := by
    funext v
    rw [(hEq v).1, (hEq v).2, hGather v]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hh : (∑ l ∈ F, W l v) = (∑ l ∈ F, if kept l then W l v else 0) +
        ∑ l ∈ F, if kept l then 0 else W l v := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ => by split_ifs <;> simp
    change _ - _ = _
    linarith
  refine ⟨?_, ?_⟩
  · rw [hE]
    apply jetAt_mono (jetAt_add hRsum hTsum)
    simp only [← Finset.sum_mul, ← Finset.mul_sum]
    exact add_le_add (by gcongr) (by gcongr)
  · have hN : (fun v => X.eps ^ 4 * (I.energyCoef 4).eval (originLegs X Y v)) =
        fun v => ∑ l ∈ F, normalAtom R X Y l v := funext fun v => (hEq v).2
    rw [hN]
    apply jetAt_mono hNsum
    simp only [← Finset.sum_mul, ← Finset.mul_sum]
    gcongr

end SigmaModel.ModelTaylorAux
