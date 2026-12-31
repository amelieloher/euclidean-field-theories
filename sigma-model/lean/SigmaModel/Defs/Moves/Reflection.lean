module

public import SigmaModel.Defs.Compact.Energy

/-!
# u.cpt.reflected-energy, u.cpt.boundary-energy (P2:L1188–1239)

Reflected copies of a coordinate square, with the return half kept off the cut.
The signed sum subtracts the one-coordinate terms and constants.
-/

@[expose] public section

open scoped BigOperators
namespace SigmaModel.Compact

noncomputable section

/-- Prefer the right return when its edges stay off the cut. On sides at
least 100m the left return is available whenever the right one is unavailable. -/
def returnRight {R : ℕ} (a : ZMod R) (m : ℕ) : Bool :=
  decide ((a + (m : ZMod R)).val + m < R)

def held {R : ℕ} (a : ZMod R) (m : ℕ) : ZMod R :=
  if returnRight a m then a else a + (m : ZMod R)

def doubleStart {R : ℕ} (a : ZMod R) (m : ℕ) (shifted : Bool) : ZMod R :=
  if shifted then (3 * m : ℕ) else if returnRight a m then a else a - (m : ZMod R)

/-- The two halves are traversed in opposite orders, with a common exterior value. -/
def reflectedAxis {R : ℕ} (a : ZMod R) (m : ℕ) (shifted : Bool) (x : ZMod R) :
    ZMod R :=
  let k := (x - doubleStart a m shifted).val
  if 2 * m < k then held a m
  else
    let j := min k (2 * m - k)
    a + ((if returnRight a m then j else m - j : ℕ) : ZMod R)

def reflectionTerm {R n : ℕ} (G : Config (Site R R) n → ℝ)
    (q : Config (Site R R) n) (a : Site R R) (m : ℕ) (t : ℝ) (S : Finset (Fin 2)) :
    ℝ :=
  let p₁ := reflectedAxis a.1 m (decide (0 ∈ S))
  let p₂ := reflectedAxis a.2 m (decide (1 ∈ S))
  let h₁ := held a.1 m
  let h₂ := held a.2 m
  let const := G (fun _ => q (h₁,h₂))
  (G (fun x => q (p₁ x.1, p₂ x.2)) - const) -
    t * (G (fun x => q (p₁ x.1, h₂)) - const) -
    t * (G (fun x => q (h₁, p₂ x.2)) - const)

def reflectedEnergy {R n : ℕ} (G : Config (Site R R) n → ℝ)
    (q : Config (Site R R) n) (a : Site R R) (m : ℕ) (t : ℝ) : ℝ :=
  ∑ S : Finset (Fin 2), (- (1 / 2 : ℝ)) ^ S.card * reflectionTerm G q a m t S

/-- The square [0,m]² is based at a; the core has a margin on all four edges,
also if the square crosses the cut. -/
def squareCore {R : ℕ} (a : Site R R) (m s : ℕ) : Finset (Site R R) :=
  square (a + ((s : ZMod R), (s : ZMod R))) (m + 1 - 2 * s)

def centeredReflection {R n : ℕ} (G : Config (Site R R) n → ℝ)
    (q : Config (Site R R) n) (a : Site R R) (m : ℕ) : ℝ :=
  reflectedEnergy G q a m (1 - (2 * m + 1 : ℝ) / R)

end
end SigmaModel.Compact
