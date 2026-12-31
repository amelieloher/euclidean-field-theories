module

public import SigmaModel.Defs.Cal.Reference
public import SigmaModel.Defs.Grad.Metric

/-!
# x.tilt.amplification, P2:L5429–5430,L5465–5468
Forward indices i, i+1 correspond to the paper's reversed indices l+1,l.
The reciprocal is read only when the block mean has norm at least 1/2.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact

namespace SigmaModel.Tilt

noncomputable section

def gain {n : ℕ} (g : Grid) (φ : ℝ → ℝ) (v : Config g.X n) (y : g.Y) : ℝ :=
  ‖g.mean φ v y‖⁻¹

def edgeCost {R n : ℕ} [NeZero R] (v : Config (Site R R) n) (y : Site R R) : ℝ :=
  ∑ z, (1 + (siteDist y z : ℝ)) ^ (-5 : ℝ) *
    Grad.edgeVariation (fun x => (v x : Amb n)) z ^ 2

def runGain {s : Schedule} {hs : s.Valid} (φ : ℝ → ℝ) (i : Fin s.J)
    (y : (s.grid hs true i).Y) (r : Cal.Run s true) : ℝ :=
  gain (s.grid hs true i) φ (r.v i.castSucc) y

def pathGain {s : Schedule} {hs : s.Valid} (φ : ℝ → ℝ)
    (I : Finset (Fin s.J)) (y : ∀ i : Fin (s.J+1), s.LevelSite true i)
    (r : Cal.Run s true) : ℝ :=
  ∏ i ∈ I, runGain (hs := hs) φ i (y i.succ) r

theorem measurable_gain {n : ℕ} (g : Grid) (φ : ℝ → ℝ) (y : g.Y) :
    Measurable (fun v : Config g.X n => gain g φ v y) := by
  unfold gain Grid.mean
  fun_prop

end
end SigmaModel.Tilt
