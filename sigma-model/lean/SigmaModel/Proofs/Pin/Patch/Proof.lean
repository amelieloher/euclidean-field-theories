module

public import SigmaModel.Proofs.Pin.Patch.Assemble
public import SigmaModel.Proofs.Pin.Patch.UncutSmooth
public import SigmaModel.Proofs.Pin.UncutLocal.Proof

/-! PinPatchTensor, l.pin.local/bounds, L4391 and L4517–L4526.
The explicit two-site cutoff gives the smooth horizontal alternating array, with
the specified source range and joint spin dependence. -/

public section

namespace SigmaModel

open Filter LiftFlatScore LiftUncutSmoothProof PinPatch

theorem PinPatchTensor.proof : PinPatchTensor.Stmt := by
  classical
  intro n L _ hn hL φ A F σpoly Bpoly d c C hB hc hcC J J' Cjet
  obtain ⟨b₁,hb₁,hlocal⟩ := PinUncutLocal.proof n L hn hL φ A F σpoly Bpoly d c C
    hB hc hcC J J' Cjet
  obtain ⟨b₂,hb₂,hchart⟩ := chart_threshold n
  have ht : ∀ᶠ b : ℝ in atTop, 16 ≤ Real.log b ∧ (L : ℝ) ≤ Real.log b := by
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (16 : ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop (L : ℝ)] with b h₁ h₂
    exact ⟨h₁,h₂⟩
  obtain ⟨b₃,hb₃⟩ := eventually_atTop.mp ht
  refine ⟨max (max b₁ b₂) b₃, hb₁.trans_le ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro D hb hJ hupper hl hspec X i hperiod hnext _
  have hb₁' : b₁ ≤ D.strength := ((le_max_left _ _).trans (le_max_left _ _)).trans hb
  have hb₂' : b₂ ≤ D.strength := ((le_max_right _ _).trans (le_max_left _ _)).trans hb
  obtain ⟨hs,hside⟩ := hb₃ D.strength ((le_max_right _ _).trans hb)
  have hbpos : 0 < D.strength := (Real.exp_pos _).trans (hb₁.trans_le hb₁')
  have hready : ChartReady D := ⟨hbpos, by linarith, (hchart _ hb₂').2⟩
  let H : AnalyticData D :=
    ⟨hn,hready,φ,A,F,σpoly,Bpoly,d,Cjet,c,C,hc,hcC,hl,hupper,hspec⟩
  have hscale : Real.log D.strength ^ 45 ≤ Real.sqrt D.strength := by
    have h := noise_radius_small H
    have hg := Real.sqrt_pos.mpr hbpos
    change (Real.sqrt D.strength)⁻¹ * (2 * Real.log D.strength ^ 60) < 1/2 at h
    have hh := (inv_mul_lt_iff₀ hg).mp h
    have hle : Real.log D.strength ^ 60 ≤ Real.sqrt D.strength := by linarith
    exact (pow_le_pow_right₀ hready.hs (by decide)).trans hle
  let Hpath : LiftEdge.Patch D X i :=
    ⟨φ,hl.1,hperiod,by exact_mod_cast NeZero.pos L,hs,hnext,hscale⟩
  let Hg : PinPatch.Geometry D X i :=
    ⟨Hpath.lawful,hperiod.1,Hpath.auxCoarse,hs,by rwa [Hpath.side_eq]⟩
  have hu := hlocal D hb₁' hJ hupper hl hspec
  let Hu : UncutLocal D J' :=
    ⟨fun S => (hu S).1, fun S x y => ((hu S).2 x y).1, fun S x y => ((hu S).2 x y).2⟩
  exact coefficients J' Hg Hpath hside hn Hu (fun e S x y p hp =>
    uncut_tensor_germ H e J' S x y p hp)

end SigmaModel
