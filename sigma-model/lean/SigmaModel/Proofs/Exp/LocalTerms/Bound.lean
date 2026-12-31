module

public import SigmaModel.Proofs.Exp.LocalTerms.LocalEstimate
public import SigmaModel.Proofs.Exp.LocalTerms.Inputs

/-! # The uniform bound at a single regular step (L1594–L1596). -/

public section

namespace SigmaModel.ExpLocalTerms

open ObsLoads SquareNormal

def localCoefficient (D : ℕ) (K C J Kc : ℝ) : ℝ :=
  17 * (8 * D + 9) * (1 + 2 * (2 ^ 8 * (9 : ℝ) ^ 16)) * K ^ 2 +
    4 * D * J * (2 ^ 8 * (9 : ℝ) ^ 16) * (C * (3 * Kc + 2)) ^ 2

noncomputable def localSiteCoefficient (t : ℝ) (D : ℕ) (K C J Kc : ℝ) : ℝ :=
  Real.exp (t * (meshCost 206 + 206 + 1 : ℕ)) * 413 ^ 2 * localCoefficient D K C J Kc

theorem local_bound {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')
    {m r D : ℕ} {K C J t : ℝ}
    (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T') (hr : r ≤ 8)
    (hK : 16 ≤ K) (hC : 1 ≤ C) (hJ : 1 ≤ J) (ht : 0 ≤ t)
    (hKgeom : 10 * (X.g.side + 1 : ℝ) ≤ K)
    (hKc : 1 ≤ X.Kc) (hscale : X.toStepData.IsLarge 2 K)
    (hKjac : 16 * ((9 : ℝ) ^ 8 * (2 ^ 8 * (9 : ℝ) ^ 16 *
      (C * (3 * X.Kc + 2)) ^ 2)) ≤ K)
    (hD : X.g.block.card ≤ D)
    (hrelative : ∀ (G : Type) (V : Config G n) (x : G) (a : Amb n) (u B : ℝ),
      0 ≤ u → u ≤ 1 → u ≤ B → ‖(V x : Amb n) - a‖ ≤ B →
      JetAt 8 u (fun v => (v x : Amb n) - a) V (C * B))
    (hlog : ∀ (V : Config G' n) (f : Config G' n → ℝ) (u b : ℝ),
      0 < b → 9 ^ 8 * b ≤ 1 / 2 → JetAt 8 u (fun v => f v - 1) V b →
      JetAt 8 u (fun v => Real.log (f v)) V (J * b))
    (hInput : LocalInputs X m K) :
    X.KindLe r .loc t (localSiteCoefficient t D K C J X.Kc *
      X.big ^ (2 * m + 6) * X.eps ^ 2) := by
  let A := localCoefficient D K C J X.Kc
  have hA : 0 ≤ A := by dsimp [A, localCoefficient]; positivity
  have hbig := hscale.normal.big
  have hK' : 1 ≤ K := by linarith
  have hM' : 1 ≤ X.M' := by exact_mod_cast (show (1 : ℝ) ≤ X.M' from hK'.trans hscale.range.2)
  have hMM' : X.M ≤ 2 * X.M' := by exact_mod_cast hscale.ratioM.2
  have hM'M : X.M' ≤ X.M := hscale.ratioM.1
  have hp : 1 ≤ X.p := hscale.one_le_p
  have hb : (X.M : ℝ) ≤ X.big := by unfold StepData.big; linarith
  have hN : 0 ≤ A * X.big ^ (2 * m + 4) * X.eps ^ 2 := by positivity
  have hLocal (s : StepState n G G') (o : G') (hB : X.supp (.term .loc o ∅ 0) ⊆ s.B)
      (hGood : X.IsGood s (X.supp (.term .loc o ∅ 0)))
      (hSmall : X.IsSmall s (wide X.g X.T' X.M 10 {o})) :
      JetAt 8 X.u' (fun V => X.locExp {s with V := V} o) s.V
        (A * X.big ^ (2 * m + 4) * X.eps ^ 2) := by
    have h := local_jet_estimate X hg hc hK hC hJ hKgeom hKc hscale hKjac hrelative hlog
      hInput.square hInput.residual hInput.other s o hB hGood hSmall
    apply jet_mono h
    dsimp [A, localCoefficient]
    gcongr
  obtain ⟨w, hw, hsite⟩ := local_site_bound X hg hM' hMM' hr hN ht hLocal
  refine ⟨w, hw, fun y Y hY => (hsite y Y hY).trans ?_⟩
  have hM : (2 * (206 * X.M') + 1 : ℕ) ≤ 413 * X.M := by omega
  calc
    _ ≤ Real.exp (t * (meshCost 206 + 206 + 1 : ℕ)) *
        (413 * X.big) ^ 2 * (A * X.big ^ (2 * m + 4) * X.eps ^ 2) := by
      gcongr
      exact (Nat.cast_le.mpr hM).trans (by push_cast; gcongr)
    _ = _ := by
      dsimp [localSiteCoefficient, A]
      rw [show 2 * m + 6 = (2 * m + 4) + 2 by omega, pow_add]
      ring

end SigmaModel.ExpLocalTerms
