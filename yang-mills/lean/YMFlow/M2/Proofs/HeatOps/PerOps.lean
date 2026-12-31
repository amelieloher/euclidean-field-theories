module

public import YMFlow.M2.Proofs.HeatOps.PerSym
public import YMFlow.M2.Proofs.HeatOps.PerJoin
public import YMFlow.M2.Proofs.HeatOps.PerSubst

/-!
# x.heatops: the periodisation identities (`HeatOps.PerOps`)
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.HeatOps

open YMFlow YMFlow.M2

theorem perOps_clause (N : ℕ) : HeatOps.PerOps N := by
  intro b Lc Lf c₀ C₀ r Γ J ΓT JT hD hr
  obtain ⟨hL, hc, hΓ, hJ, hper, hΓT, hJT⟩ := hD
  refine ⟨fun d F hF hn => ⟨perMK_sym hL hr hF hn,
      perMK_subst hL hr hc hJ (fun v e e' => (hper v e e').2) hJT hF hn⟩,
    fun p p' d h F G hd hF hG hnF hnG =>
      perMK_join hL hr hc hΓ (fun v e e' => (hper v e e').1) hΓT h hd hF hG hnF hnG,
    fun d F hd hF hn s => perMK_trace hL hr hc hΓ hΓT hd hF hn s⟩

end YMFlow.M2.Proofs.HeatOps
