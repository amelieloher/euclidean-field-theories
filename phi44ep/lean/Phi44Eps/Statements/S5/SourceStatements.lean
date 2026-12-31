module

public import Phi44Eps.Defs.S5.Volume
public import Mathlib.MeasureTheory.Measure.Tilted

/-!
# How the laws depend on the source

Paper `paper/phi44eps.tex`, lines 1058–1060, 201, 929, 950: unnumbered facts about `E_{R,h}`, which later sections use on `ℤ³` under the reference "Section 5.5" (lines 2820–2824, 3001, 3135, 3530,
3544, 3987, 5586, 5652). The laws exist by `ArbitraryFieldLattice.Stmt`, and Lemmas 5.5 and 5.6 on `ℤ³` are there.

* `SpinFlip.Stmt`: `φ ↦ -φ` changes the source into its negative; at zero source the law is symmetric.
* `SourceWeight.Stmt`: a change of the source by a function of finite support is a weight. With the background statement `JointCumulantDerivative.Stmt` (part P1a) all derivatives in the source are
  cumulants at that source.
* `SourceInfluence.Stmt`: the influence of the source on the mean of a Lipschitz function.
* `SourceContinuous.Stmt`: continuity of the law in the source.
-/

@[expose] public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps

/-- **Symmetry** (unnumbered fact, used for example at line 2820, "`m_R(0) = 0`"): the image of the law in the field `h` under `φ ↦ -φ` is the law in the field `-h`, for finite ferromagnets, and the free state
at zero field is symmetric. So its moments and cumulants of odd order vanish. -/
def SpinFlip.Stmt : Prop :=
  (∀ (X : Type) [Fintype X] (g : ℝ≥0∞) (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ), IsFerroParam g b → J.IsSymm →
    (ferroLaw g b J h).map (fun φ => -φ) = ferroLaw g b J (-h)) ∧
  ∀ (g : ℝ≥0∞) (b : ℝ) (J : Site → ℝ), IsFerroParam g b → IsInteractionKernel J → (freeState g b J 0).map (fun φ => -φ) = freeState g b J 0

/-- **A change of the source is a weight** (unnumbered fact, line 1058: "`E_{R,h}` is the free state with the weight `e^{⟨h,φ⟩}`", and line 2822: "The derivatives of `F` at `t` are cumulants at the source
`h + ∑ t_i q_i`"). For every source `h` for which the paper defines `E_{R,h}`, and every `q` with finite support, `E_{R,h+q}` is the law `E_{R,h}` with the weight `e^{⟨q,φ⟩}`, normalised. For finite
ferromagnets this holds for all `h` and `q`. -/
def SourceWeight.Stmt : Prop :=
  (∀ (X : Type) [Fintype X] (g : ℝ≥0∞) (b : ℝ) (J : Matrix X X ℝ) (h q : X → ℝ), IsFerroParam g b → J.IsSymm →
    ferroLaw g b J (h + q) = (ferroLaw g b J h).tilted (linearSum univ q)) ∧
  ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 5), ∀ (g : ℝ≥0∞) (lam : ℝ) (R : ℝ≥0∞) (h q : Field), IsFerroParam g (-lam) → 0 < R → AdmissibleSource ε g lam R h → (Function.support q).Finite →
    CutLawTopExists ε g lam R h ∧ CutLawTopExists ε g lam R (h + q) ∧ cutLawTop ε g lam R (h + q) = (cutLawTop ε g lam R h).tilted (fieldPairing q)

/-- **The influence of the source** (unnumbered fact, line 1060). Paper: "By parts (ii) and (iii) of Lemma 5.5 and by (e.ferro.decay), the field at a site `z` changes the mean of a Lipschitz function of finitely
many spins by at most `C|h(z)|e^{-c|z|}`."

Form. The bound that these two parts give, before the decay is inserted: if `|F(φ) - F(φ')| ≤ ⟨ℓ, |φ - φ'|⟩`, then `|E_h[F] - E_{h'}[F]| ≤ ⟨ℓ, G(0)|h - h'|⟩`. With `F(φ) = φ(x)` and `h' = 0` it is
`|m(h)| ≤ G(0)|h|` (line 2820). On `ℤ³` the sum over `z` is in `ℝ≥0∞` (it is finite if `χ_R < ∞`, `R < ∞`, by Lemma 5.7(ii)). The first part covers finite sets and tori. -/
def SourceInfluence.Stmt : Prop :=
  (∀ (X : Type) [Fintype X] (g : ℝ≥0∞) (b : ℝ) (J : Matrix X X ℝ) (h h' : X → ℝ), IsFerroParam g b → IsFerromagnetic J →
    ∀ (F : (X → ℝ) → ℝ) (l : X → ℝ), (∀ φ φ', |F φ - F φ'| ≤ ∑ x, l x * |φ x - φ' x|) →
      Integrable F (ferroLaw g b J h) ∧ Integrable F (ferroLaw g b J h') ∧
      |∫ φ, F φ ∂ferroLaw g b J h - ∫ φ, F φ ∂ferroLaw g b J h'| ≤ ∑ x, ∑ z, l x * pairMoment (ferroLaw g b J 0) x z * |h z - h' z|) ∧
  ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 5), ∀ (g : ℝ≥0∞) (lam : ℝ) (R : ℝ≥0∞) (h h' : Field), IsFerroParam g (-lam) → 0 < R →
    AdmissibleSource ε g lam R h → AdmissibleSource ε g lam R h' →
    ∀ (s : Finset Site) (F : Field → ℝ) (l : Field), (∀ φ φ', |F φ - F φ'| ≤ ∑ x ∈ s, l x * |φ x - φ' x|) →
      Integrable F (cutLawTop ε g lam R h) ∧ Integrable F (cutLawTop ε g lam R h') ∧
      ENNReal.ofReal |∫ φ, F φ ∂cutLawTop ε g lam R h - ∫ φ, F φ ∂cutLawTop ε g lam R h'| ≤
        ∑ x ∈ s, ∑' z : Site, ENNReal.ofReal (l x) * ENNReal.ofReal (pairMoment (cutLawTop ε g lam R 0) x z) * ENNReal.ofReal |h z - h' z|

/-- **Continuity in the source** (unnumbered fact, line 1060, in the form of lines 3001, 3135 and 3544: "this law is the limit of the laws with the sources `ψ_L h`"). Let `R < ∞` and `χ_R < ∞`. If the sources `h_i` have a
common bound `a(1+|x|)^p` and converge to `h` at every site, then `E_{R,h_i}` converges to `E_{R,h}` with all moments and exponential moments of finitely many spins. The sources `h 1_B` of the paper's definition are
an example. -/
def SourceContinuous.Stmt : Prop :=
  ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 5), ∀ (g : ℝ≥0∞) (lam : ℝ) (R : ℝ≥0∞), IsFerroParam g (-lam) → 0 < R → R < ⊤ → chiTop ε g lam R < ⊤ →
    ∀ (ι : Type) (l : Filter ι) (hs : ι → Field) (h : Field) (a : ℝ) (p : ℕ), (∀ᶠ i in l, HasGrowth a p (hs i)) → HasGrowth a p h → (∀ x, Tendsto (fun i => hs i x) l (𝓝 (h x))) →
      CutLawTopExists ε g lam R h ∧ ConvergesLocally (fun i => cutLawTop ε g lam R (hs i)) l (cutLawTop ε g lam R h)

end Phi44Eps
