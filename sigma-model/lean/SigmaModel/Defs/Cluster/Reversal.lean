module

public import SigmaModel.Defs.Cluster.Expansion

/-!
# Conditional spin tests
u.s1415.reversal, L6175–L6177. The exterior of the interior update is the grid.
-/

@[expose] public section

open MeasureTheory

namespace SigmaModel

noncomputable section

/-- The first spin coordinate used for the reversal. -/
def screenFirst {n : ℕ} (hn : 3 ≤ n) (q : Sph n) : ℝ :=
  (q : Amb n) ⟨0, by omega⟩

/-- The spin test for two given sites. -/
def screenSpinProduct {n : ℕ} {ι : Type*} (hn : 3 ≤ n) (x y : ι)
    (q : Config ι n) : ℝ :=
  screenFirst hn (q x) * screenFirst hn (q y)

/-- The conditional full configuration law with fixed transformed grid and labels. -/
def screenSpinFiber {n a b t w : ℕ} [NeZero t] [NeZero w] (hn : 3 ≤ n)
    (β : ℝ) (o : Site t w) (S : ℕ) (η : Config (Site t w) n)
    (σ : Config (screenGrid o S Finset.univ) n) (g : ScreenLabels (Site a b)) :
    Measure (Config (Site t w) n) :=
  let G := screenGrid o S Finset.univ
  Bg.condUpdate β (Finset.univ \ G) (glue G (screenRotate hn o S G g false σ) η)

/-- The posterior spin law at a transformed grid and a selected set with
positive mass. Its fibers are the Gibbs interiors with the rotated grid fixed. -/
def screenSpinPosterior {n a b t w : ℕ} [NeZero a] [NeZero b] [NeZero t] [NeZero w]
    (hn : 3 ≤ n) (β : ℝ) (o : Site t w) (S : ℕ) (η : Config (Site t w) n)
    (e : Site a b ≃ Fin (Fintype.card (Site a b)))
    (σ : Config (screenGrid o S Finset.univ) n) (J : Finset (Site a b)) :
    Measure (Config (Site t w) n) :=
  let W := screenIncrement e (screenLogWeight hn β o S η σ)
  ∑ g, ENNReal.ofReal (screenPosterior W J g) • screenSpinFiber hn β o S η σ g

end

end SigmaModel
