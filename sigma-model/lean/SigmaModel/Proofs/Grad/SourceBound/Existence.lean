module

public import SigmaModel.Statements.Grad.ResponseParts
public import SigmaModel.Proofs.Grad.SourceBound.Potential
public import SigmaModel.Proofs.Euclid.Inverse.Exists
public import SigmaModel.Proofs.Bg.Gauss2.Homotopy.Jets

/-!
# GradResponseExists
P2:L3082–3093 and P2:L2507–2509. The signed response is obtained from the first
Witten inverse on the regular Euclidean law.
-/

public section

namespace SigmaModel

open MeasureTheory Compact Stiff Grad
open scoped NNReal ENNReal

private theorem GradResponseExists.at_field {g : Grid} {d : ℕ}
    {D : ConditionalData g d} {V : Config g.Y (d+1)} {E : Frame d g.X}
    (h : GradSourceBound.Base D V E) {w : g.Y → Amb (d+1)}
    {γ : ℝ} (hb : 0 < D.b) (hW : EuclidPotential (D.W V E) γ) :
    ∃ u : EuclidCoords g.X d → EuclidCoords g.X d, Measurable u ∧ IsResponse D V E w u := by
  let f : EuclidCoords g.X d → EuclidTensor g.X d 1 :=
    fun z A => -euclidGrad (dotPotential D V E w) z (A 0)
  have hpot : Bg.HasPolynomialJets (dotPotential D V E w) :=
    h.variation_jets (gradVariation D V E w)
  have hf (A : EuclidIndex g.X d 1) :
      MemLp (fun z => f z A) 2 (euclidLaw D.b (D.W V E)) :=
    (EuclidGibbs.polynomial_memLp hb hW (Bg.Homotopy.jets_coordDeriv hpot (A 0)) 2).neg
  obtain ⟨u, du, hu, _, hs⟩ :=
    EuclidInverseExists.proof d 1 γ D.b (D.W V E) Nat.one_pos hb hW f hf
  refine ⟨fun z c => u z (fun _ => c), Measurable.of_eval fun c => ?_, du, ?_⟩
  · exact (measurable_pi_apply _).comp hu.measurable
  · have hA (A : EuclidIndex g.X d 1) : (fun _ : Fin 1 => A 0) = A :=
      funext fun i => congrArg A (Subsingleton.elim 0 i)
    simpa only [hA] using hs

theorem GradResponseExists.proof : GradResponseExists.Stmt := by
  intro d L hd _ trunc M M' p a B γ csp _ _ _ _
  refine ⟨1 / 2, by norm_num, fun τ hτ hτ₀ => ⟨1, le_rfl, ?_⟩⟩
  intro g D _ hDt _ hb V _ E hI w _
  obtain ⟨_, _, hφ, hreg, _, _, _, _, hq, _, hE, hP, hW, _⟩ := hI
  have hn (x : g.X) : g.predict D.φ D.incoming.K V x ≠ 0 := by
    apply norm_ne_zero_iff.mp
    linarith only [hP x]
  have hbase : GradSourceBound.Base D V E :=
    ⟨hd, hDt ▸ hτ, by linarith only [hDt,hτ₀], hφ, hE, hn, hq, hreg.1, hW.2.1.1⟩
  exact GradResponseExists.at_field hbase (by linarith only [hb]) hW

end SigmaModel
