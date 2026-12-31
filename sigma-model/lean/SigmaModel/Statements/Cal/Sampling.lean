module

public import SigmaModel.Defs.Cal.Sampling
public import SigmaModel.Statements.Prob.Sampling
public import SigmaModel.Statements.Bg.Laws.TotalVariation

/-!
# l.cal.sampling/fill, law, P2:L4585–4607
The lower normalizer bound is only for admissible piece boundaries.
The density of the spin output and its product posterior are separate identities.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel

open Compact Cal

noncomputable section

/-- Boundary bonds of a side are absent. On a face they are already sampled. -/
def Cal.boundaryAdmissible {a b n : ℕ} (K : ℕ)
    (v : Config (Cal.boundary a b) n) : Prop :=
  ∀ x y : Cal.boundary a b,
    (x.val.1.val + 1 = y.val.1.val ∧ x.val.2 = y.val.2) ∨
    (x.val.1 = y.val.1 ∧ x.val.2.val + 1 = y.val.2.val) →
    ‖(v x : Amb n) - (v y : Amb n)‖ ≤ 16 / (K : ℝ)

/-- The samplers are admissible at every seed (P2:L4567, "admissible values even on null
sets"): the piece weight is strictly positive, so the output lies in the set of positive weight
itself and not only in its closure. -/
def Cal.Samplers.PiecesValid {n : ℕ} (S : Samplers n) (K : ℕ) (a₂ : ℝ)
    (cut : PassProfile 1 2) (cK : ℝ) : Prop :=
  ∀ a b : ℕ, K ≤ a → a ≤ 2*K → (b = 0 ∨ K ≤ b ∧ b ≤ 2*K) →
    Measurable (S.sample a b) ∧
    ∀ v : Config (Cal.boundary a b) n, boundaryAdmissible K v →
      cK ≤ pieceZ K a₂ cut v ∧ pieceZ K a₂ cut v ≤ 1 ∧
      ((volume : Measure unitInterval).map fun u => S.sample a b (v,u)) =
        pieceLaw K a₂ cut v ∧
      ∀ u, (∀ x : Cal.boundary a b, S.sample a b (v,u) x.val = v x) ∧
        0 < pieceWeight K a₂ cut (S.sample a b (v,u))

/-- Piece filling also supplies Borel samplers on all seeds (P2:L4596–4604).
The threshold for K follows the face chord constant. -/
def CalSamplingPieces.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    ∃ aMin : ℝ, 8 < aMin ∧ ∀ a₂ ≥ aMin,
    ∃ K₀ : ℕ, 2 ≤ K₀ ∧ ∀ K ≥ K₀, ∀ cut : PassProfile 1 2,
    ∃ cK : ℝ, 0 < cK ∧ ∃ S : Samplers n, S.PiecesValid K a₂ cut cK

def Cal.outputAdmissible {R K n : ℕ} (a₂ : ℝ) (q : Config (Site R R) n) : Prop :=
  ∀ e : Bond R, chord q e ≤
    2 * (if (if e.2 = 0 then e.1.2.val else e.1.1.val) ∈ terminalAxis K R
      then 8 else a₂) / K

def Cal.spinOutputLaw {R n : ℕ} (K : ℕ) (W : Config (Site R R) n → ℝ)
    (a₂ : ℝ) (cut : PassProfile 1 2) [NeZero R] : Measure (Config (Site R R) n) :=
  normalize ((productUnif (Site R R) n).withDensity fun q =>
    ENNReal.ofReal (Real.exp (-W q) * ∏ e : Bond R, terminalPass K 8 a₂ cut q e))

/-- Geometric localization and the piece change of density (P2:L4586–4592,L4604).
All sampled fields, even at exceptional seeds, pass every terminal test strictly. -/
def CalSamplingLaw.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ K R : ℕ, 2 ≤ K → 3 ≤ R/K →
    ∀ [NeZero R] [NeZero (R/K)], ∀ (a₂ : ℝ) (cut : PassProfile 1 2),
    8 ≤ a₂ → ∀ (cK : ℝ), 0 < cK → ∀ S : Samplers n, S.PiecesValid K a₂ cut cK →
    ∀ (W : Config (Site R R) n → ℝ), Measurable W →
    (∃ B : ℝ, ∀ q, outputAdmissible (K := K) a₂ q → |W q| ≤ B) →
    Measurable (output S : Vertices R K n → _) ∧
    Measurable (energy (K := K) S W a₂ cut) ∧
    IsProbabilityMeasure (vertexLaw (K := K) S W a₂ cut) ∧
    (vertexLaw (K := K) S W a₂ cut).map (output S) = spinOutputLaw K W a₂ cut ∧
    (∀ ω : Vertices R K n, outputAdmissible (K := K) a₂ (output S ω) ∧
      (∀ e : Bond R, 0 < terminalPass K 8 a₂ cut (output S ω) e) ∧
      (∀ y i, cK ≤ pieceZ K a₂ cut (sideBoundary ω y i) ∧
        pieceZ K a₂ cut (sideBoundary ω y i) ≤ 1) ∧
      (∀ y, cK ≤ pieceZ K a₂ cut (faceBoundary S ω y) ∧
        pieceZ K a₂ cut (faceBoundary S ω y) ≤ 1)) ∧
    ∀ (D : Finset (Site (R/K) (R/K))) (ω ω' : Vertices R K n),
      (∀ y ∉ D, ω y = ω' y) →
      ∀ x ∉ incidentSet (R := R) (K := K) D, output S ω x = output S ω' x

/-- Given the output, the posterior vertex draws factor into local kernels.
The equality of measures expresses the disintegration (P2:L4604).
Locality is required on closed admissible spin outputs. -/
def CalSamplingPosterior.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ K R : ℕ, 2 ≤ K → 3 ≤ R/K →
    ∀ [NeZero R] [NeZero (R/K)], ∀ (a₂ : ℝ) (cut : PassProfile 1 2),
    8 ≤ a₂ → ∀ (cK : ℝ), 0 < cK → ∀ S : Samplers n, S.PiecesValid K a₂ cut cK →
    ∃ (κ : Kernel (Config (Site R R) n) (Vertices R K n))
      (κy : Site (R/K) (R/K) → Kernel (Config (Site R R) n) (Vertex n)),
      IsMarkovKernel κ ∧ (∀ y, IsMarkovKernel (κy y)) ∧
      (∀ q, κ q = Measure.pi fun y => κy y q) ∧
      (∀ y (q q' : Config (Site R R) n),
        outputAdmissible (K := K) a₂ q → outputAdmissible (K := K) a₂ q' →
        Set.EqOn q q' (incident (R := R) (K := K) y) → κy y q = κy y q') ∧
      ∀ (W : Config (Site R R) n → ℝ), Measurable W →
        (∃ B : ℝ, ∀ q, outputAdmissible (K := K) a₂ q → |W q| ≤ B) →
        (spinOutputLaw K W a₂ cut) ⊗ₘ κ =
          (vertexLaw (K := K) S W a₂ cut).map (fun ω => (output S ω, ω))

end
end SigmaModel
