module

public import SigmaModel.Proofs.Spin.Contraction.RawPrediction
public import SigmaModel.Proofs.Spin.Contraction.Continuation
public import SigmaModel.Proofs.Bg.Sphere.Calculus.SpinExtension
public import SigmaModel.Defs.Spin.Divergence

/-!
# Constructing the fixed-centre continuation

L3343 and L3422–L3426. Extend the raw prediction in the graph chart,
subtract the harmonic row, then use an output cutoff with endpoints
seven halves and four.
-/

public section

namespace SigmaModel.SpinContraction

open scoped Matrix Topology

/-- The realized predictor extends smoothly near the whole lifted spin product. -/
theorem predictOn_continuation {L r n l : ℕ} [NeZero L] (D : SpinAuxiliary L r n)
    {K : StepRules} {i : ℕ} {A : ℕ → ℝ} {F : FormClass} {c C : ℝ}
    {κ : Lattice → ℝ} {O : StepOps Lattice Lattice} {C₀ : Lattice → Lattice → ℝ}
    {ε ε' : EdgeCoef} {d : ℕ} {A₀ : ℝ}
    (hD : D.IsRealization K i A F c C κ O C₀ ε ε' d A₀)
    (hn : 2 ≤ n) (hb : 0 < D.b) (e : Sph n)
    (hσ : 0 < D.σ) (hnoise : |spinNoise D.b| * (2 * D.σ ^ 20) < 1)
    (o : Lattice) {S S' : Finset Lattice} (Y : S')
    (f : (S → Amb n) → Tensor n l) (hf : SpinCOne f) :
    ∃ Q : (S' → Amb n) → Tensor n l, SpinCOne Q ∧
      ∀ V : Config S' n, Q (Bg.ambientConfig V) = D.predictOn (K.grid i) o Y f V := by
  classical
  obtain ⟨U, hU, hUa⟩ := realized_action_continuation D hD
  obtain ⟨W, hW, hWs, hWmem⟩ := hf
  obtain ⟨f₀, hf₀, hEq⟩ := Bg.SpinExtension.proof n 1 W f hW hWmem hWs
  let X := spinAux L r
  let g := K.grid i
  let atInput : S → X.Grp 0 := fun x => (X.per 0).proj (x.1 - g.mat *ᵥ g.index o)
  let pull (u : X.Grp 0 → Amb n) : S → Amb n := fun x => u (atInput x)
  have hpull : ContDiff ℝ 1 pull := contDiff_pi.mpr fun x => contDiff_apply ℝ _ (atInput x)
  have hreg : g.IsRegular A := hD.1.grid
  obtain ⟨Q, hQ, hread⟩ := raw_prediction_continuation D g hn hreg hb e hσ hnoise
    U hU hUa (f₀ ∘ pull) (hf₀.comp hpull)
  let atOutput (y : X.Grp 1) : S' :=
    let x := g.index o + (X.per 1).lift y
    if hx : x ∈ S' then ⟨x, hx⟩ else Y
  let outputPull (v : S' → Amb n) : X.Grp 1 → Amb n := fun y => v (atOutput y)
  have hOut : ContDiff ℝ 1 outputPull :=
    contDiff_pi.mpr fun y => contDiff_apply ℝ _ (atOutput y)
  refine ⟨Q ∘ outputPull, ⟨outputPull ⁻¹' nonzeroOutput,
    nonzeroOutput_open.preimage hOut.continuous, hQ.comp hOut.contDiffOn (fun _ h => h),
    fun V => ?_⟩, fun V => ?_⟩
  · change outputPull (Bg.ambientConfig V) ∈ nonzeroOutput
    unfold nonzeroOutput
    intro y
    change ((V (atOutput y) : Sph n) : Amb n) ≠ 0
    apply norm_ne_zero_iff.mp
    simp
  · let V' : Config (X.Grp 1) n := fun y => V (atOutput y)
    change Q (Bg.ambientConfig V') = _
    rw [hread V']
    have hfEq :
        (fun q : Config (X.Grp 0) n => (f₀ ∘ pull) (Bg.ambientConfig q)) =
          fun q => f (fun x => q (atInput x)) := by
      funext q
      exact (hEq (fun x => q (atInput x))).eq_of_nhds
    rw [hfEq]
    unfold SpinAuxiliary.predictOn
    dsimp only [g, X, atInput, V']
    congr 1
    funext y
    dsimp only [atOutput, g, X]
    split <;> simp_all

end SigmaModel.SpinContraction
