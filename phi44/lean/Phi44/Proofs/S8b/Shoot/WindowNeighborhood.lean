module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Phi44.Proofs.S8b.Shoot.Neighborhood

/-! Continuity extends the strict numerical window bounds from the
retained closed interval to an open neighborhood, as in line 2322. -/

namespace Phi44.Proofs

open Set Filter
open scoped Topology

/-- All strict numerical window conditions extend together to an
open interval containing the retained mass interval. -/
public theorem shooting_window_neighborhood {α β g K a A : ℝ} {S : Set ℝ} {ν r gm : ℝ → ℝ}
    (hαβ : α ≤ β) (hS : IsOpen S) (hSS : S ⊆ Ioo (-1 : ℝ) 1) (hI : Icc α β ⊆ S)
    (hν : ContinuousOn ν S) (hr : ContinuousOn r S) (hg : ContinuousOn gm S)
    (h : ∀ l ∈ Icc α β, 0 < gm l ∧ gm l < 2 * g ∧ |ν l - 1| < 1 / 4 ∧
      |r l| < K * gm l ^ 2 + a ∧ a < A * gm l) :
    ∃ lo hi, lo < α ∧ β < hi ∧ -1 ≤ lo ∧ hi ≤ 1 ∧ Ioo lo hi ⊆ S ∧
      ∀ l ∈ Ioo lo hi, 0 < gm l ∧ gm l < 2 * g ∧ |ν l - 1| < 1 / 4 ∧
        |r l| < K * gm l ^ 2 + a ∧ a < A * gm l := by
  let U := {l | l ∈ S ∧ 0 < gm l ∧ gm l < 2 * g ∧ |ν l - 1| < 1 / 4 ∧
      |r l| < K * gm l ^ 2 + a ∧ a < A * gm l}
  have hU : IsOpen U := isOpen_iff_mem_nhds.mpr fun l hl => by
    obtain ⟨hlS, hgl, hgu, hνl, hrl, hal⟩ := hl
    have hνc := (hν l hlS).continuousAt (hS.mem_nhds hlS)
    have hrc := (hr l hlS).continuousAt (hS.mem_nhds hlS)
    have hgc := (hg l hlS).continuousAt (hS.mem_nhds hlS)
    have hw := ((hgc.pow 2).const_mul K).add (show ContinuousAt (fun _ : ℝ => a) l from continuousAt_const)
    have ha := hgc.const_mul A
    filter_upwards [hS.mem_nhds hlS,
      hgc.tendsto.eventually (Ioo_mem_nhds hgl hgu),
      (hνc.sub (show ContinuousAt (fun _ : ℝ => 1) l from continuousAt_const)).abs.tendsto.eventually (Iio_mem_nhds hνl),
      (hw.sub hrc.abs).tendsto.eventually (Ioi_mem_nhds (sub_pos.mpr hrl)),
      ha.tendsto.eventually (Ioi_mem_nhds hal)]
      with s hs hgs hνs hrs has
    exact ⟨hs, hgs.1, hgs.2, hνs, sub_pos.mp (show 0 < K * gm s ^ 2 + a - |r s| from hrs), has⟩
  obtain ⟨lo, hi, hlo, hhi, hT⟩ :=
    shooting_open_neighborhood hαβ hU fun l hl => ⟨hI hl, h l hl⟩
  have hS' : Ioo lo hi ⊆ S := fun l hl => (hT hl).1
  obtain ⟨hl, hh⟩ := (Ioo_subset_Ioo_iff (hlo.trans_le (hαβ.trans hhi.le))).mp (hS'.trans hSS)
  exact ⟨lo, hi, hlo, hhi, hl, hh, hS', fun l hl => (hT hl).2⟩

end Phi44.Proofs
