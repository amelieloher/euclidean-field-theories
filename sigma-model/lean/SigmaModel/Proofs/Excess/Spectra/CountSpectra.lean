module

public import SigmaModel.Statements.Excess.Spectral
public import SigmaModel.Proofs.Model.Trace.RowTrace
public import SigmaModel.Proofs.Bg.Oper.Jentzsch.Top
public import SigmaModel.Proofs.Bg.Oper.Jentzsch.Tail

/-! Availability of row spectra, `CountSpectra` (L7115–L7119, L6560–L6570).
The row trace supplies the spectral basis, and Jentzsch supplies its simple top mode. -/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel

private theorem spectrum_nonempty (n : ℕ) (hn : 3 ≤ n) (β : ℝ) (hβ : 0 < β)
    (w : ℕ) (hw : 3 ≤ w) : Nonempty (CountSpectrum n β w) := by
  classical
  have : NeZero w := ⟨by omega⟩
  have := isProbabilityMeasure_sphUnif (n := n) (by omega)
  let ν := productUnif (Fin w) n
  have : IsProbabilityMeasure ν := by
    unfold ν productUnif
    infer_instance
  obtain ⟨⟨K, hK, -⟩, hrow⟩ := RowTrace.proof n hn β hβ w hw
  obtain ⟨hpos, hcompact, ⟨ι, e, ev, he⟩, htrace⟩ := hrow K hK
  have hsum := (htrace ι e ev he).1
  let k (q : Config (Fin w) n × Config (Fin w) n) := (rowTransferKernel β q).re
  have hk : Continuous k := by
    simp only [k, rowTransferKernel, Complex.ofReal_re]
    fun_prop
  have hkpos (q : Config (Fin w) n × Config (Fin w) n) : 0 < k q := by
    simp only [k, rowTransferKernel, Complex.ofReal_re]
    exact Real.exp_pos _
  have hrep : Bg.RepresentsKernel ν ν (fun q => (k q : ℂ)) K := by
    have h : (fun q => (k q : ℂ)) = rowTransferKernel β := by
      funext q
      simp only [k, rowTransferKernel, Complex.ofReal_re]
    rw [h]
    exact hK
  obtain ⟨hnorm, _, v, -, -, hv, hAv, hsimple⟩ :=
    Bg.Jentzsch.proof (Config (Fin w) n) ν (IsProbabilityMeasure.ne_zero ν)
      k hk hkpos K hcompact hpos hrep
  obtain ⟨j, hj, -⟩ :=
    Bg.JentzschTail.proof _ K v hnorm hv hAv hsimple ι e ev he hsum
  refine ⟨⟨K, hK, ι, e, ev, he, hsum, j, hnorm, hj.1, fun i hi => ?_⟩⟩
  obtain ⟨c, hc⟩ := hsimple (e i) (by simpa only [hi] using (he i).2)
  obtain ⟨d, hd⟩ := hsimple (e j) (by simpa only [hj.1] using (he j).2)
  have hc0 : c ≠ 0 := by
    intro h
    have hn := e.orthonormal.norm_eq_one i
    simp [hc, h] at hn
  have hji : e j = (d / c) • e i := by
    rw [hc, hd, smul_smul, div_mul_cancel₀ _ hc0]
  by_contra hij
  have hzero := e.orthonormal.inner_eq_zero hij
  rw [hji, inner_smul_right, inner_self_eq_norm_sq_to_K, e.orthonormal.norm_eq_one i] at hzero
  have hd0 : d / c = 0 := by simpa using hzero
  have hn := e.orthonormal.norm_eq_one j
  simp [hji, hd0] at hn

theorem CountSpectra.proof : CountSpectra.Stmt := by
  intro n hn
  exact ⟨fun β hβ w hw => Classical.choice (spectrum_nonempty n hn β hβ w hw)⟩

end SigmaModel
