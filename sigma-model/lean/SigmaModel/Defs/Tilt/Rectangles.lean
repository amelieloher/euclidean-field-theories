module

public import SigmaModel.Defs.Tilt.Profile
public import SigmaModel.Statements.Prob.Adaptive

/-!
# x.tilt.mat, P2:L5303–5314,L5330–5334.
Tile a grid-zero square by b-squares and trim one or two collars.
The vertex rectangles are inverse images of the first trimmed squares
under the actual parent map of their spin-grid corners.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact SigmaModel.Stiff
open scoped ENNReal

namespace SigmaModel.Tilt

noncomputable section

def collar (b : ℕ) : ℕ := ⌈Real.sqrt b⌉₊

abbrev Tile (h b : ℕ) := Fin (h/b) × Fin (h/b)

def trimmed {R : ℕ} (o : Site R R) {h b : ℕ} (i : Tile h b) (t : ℕ) :
    Finset (Site R R) :=
  square (o + (((b*i.1.val+t*collar b : ℕ) : ZMod R),
    ((b*i.2.val+t*collar b : ℕ) : ZMod R)))
    (b-2*t*collar b)

def vertexRectangle {s : Schedule} (_hs : s.Valid) (k : Fin (s.J+1))
    {h b : ℕ} [NeZero (s.sideAt true k / s.mesh)]
    (o : s.LevelSite true (Fin.last s.J)) (i : Tile h b) :
    Finset (Site (s.sideAt true k/s.mesh) (s.sideAt true k/s.mesh)) :=
  Finset.univ.filter fun z =>
    Cal.ancestor s true k (Fin.last s.J) (Cal.spinSite (s.sideAt true k) s.mesh z) ∈
      trimmed o i 1

def vertexTest {s : Schedule} {hs : s.Valid} {D : Chain s hs}
    (E : Cal.Reference D true) (k : Fin (s.J+1)) (j : ℕ) (hj : j ≤ s.J)
    (A : Finset (Site 0 0)) (u : A × Fin s.n → ℝ)
    (x : s.LevelSite true (Fin.last s.J)) (ω : Cal.VArray s true k) : ℝ :=
  test s.L j A (fun ω => E.Y k (Cal.levelAt s j hj)
    (Cal.output (K := s.mesh) E.samplers ω)) u x ω

def vertexWeight {s : Schedule} {hs : s.Valid} {D : Chain s hs}
    (E : Cal.Reference D true) (r : Cal.Rules) (k : Fin (s.J+1))
    [NeZero (s.sideAt true k/s.mesh)] (ω : Cal.VArray s true k) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-Cal.energy (K := s.mesh) E.samplers
    (E.W r.t k) r.a₂ r.cut ω))

def vertexGiven {s : Schedule} {hs : s.Valid} {D : Chain s hs}
    (E : Cal.Reference D true) (r : Cal.Rules) (k : Fin (s.J+1))
    [NeZero (s.sideAt true k/s.mesh)]
    (F : Finset (Site (s.sideAt true k/s.mesh) (s.sideAt true k/s.mesh)))
    (ω : Cal.VArray s true k) : Measure (Cal.VArray s true k) :=
  probPrescribedLaw (fun _ => (sphUnif s.n).prod
    (Measure.pi fun _ : Fin 3 => (volume : Measure unitInterval)))
    (vertexWeight E r k) F ω

def localTest {s : Schedule} {hs : s.Valid} {D : Chain s hs}
    (E : Cal.Reference D true) (r : Cal.Rules) (k : Fin (s.J+1))
    [NeZero (s.sideAt true k/s.mesh)]
    (F : Finset (Site (s.sideAt true k/s.mesh) (s.sideAt true k/s.mesh)))
    (Y : Cal.VArray s true k → ℝ) (ω : Cal.VArray s true k) : ℝ :=
  ∫ ω', Y ω' ∂vertexGiven E r k F ω

end
end SigmaModel.Tilt
