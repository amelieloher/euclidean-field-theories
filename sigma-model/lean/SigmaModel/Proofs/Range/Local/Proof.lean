module

public import SigmaModel.Statements.Range.Local
public import SigmaModel.Proofs.Range.Local.LocalWave
public import SigmaModel.Proofs.Range.Local.TwoForm

/-!
# Local approximation (Proposition p.range.local, P2:L6492–L6542)

`exists_local_form` gives the local form `Y`, its divergence and the exterior gradients of its
components, with the estimate. `exists_range_limit` gives `T = dY` and the limit of smooth forms.
-/

public section

open MeasureTheory

namespace SigmaModel

open RangeLocal

theorem RangeLocalApproximation.proof : RangeLocalApproximation.Stmt := by
  obtain ⟨C, c, hC, hc, hmain⟩ := exists_local_form
  refine ⟨C, c, hC, hc, ?_⟩
  intro n t w hn ht hw β hβ μ _ hμ P hP A I N b hb hA hN g v hg hgβ hv hgv F hF _ hsp u
  obtain ⟨X, hX, hXadj, φ, h, Y, a, da, hφ, hadj, hh, hY, ha, hda, hest⟩ :=
    hmain n t w hn ht hw β hβ μ hμ P hP A I N b hb hA hN g v hg hgβ hv hgv F hF hsp
  obtain ⟨T, hT, hnorm⟩ := exists_range_limit hn hμ (bondsInside_neighbours hN) hφ hadj hh hY ha hda
  have hmask := WaveLayer.partial_supported _ _ hφ
  refine ⟨X, hX, hXadj, Y, T, h, hT, WaveLayer.partial_adjoint_full _ _ _ hmask hadj, ?_, ⟨a, hY, ha⟩, ?_⟩
  · have h1 := WaveLayer.siteMask_ae (I : Set (Site t w)) Y
    rw [show WaveLayer.siteMask (I : Set (Site t w)) Y = Y from hmask] at h1
    filter_upwards [h1] with z hz hzI
    simpa [hzI] using hz
  · exact (add_le_add_right hnorm _).trans hest

end SigmaModel
