module

public import SigmaModel.Proofs.Exp.BondTerms.DefectLocal

/-!
# Jets of the bond and plaquette defects (L1354, L1407–L1410)
For BondTermsSmall and TermsSmall.
-/

public section

namespace SigmaModel.BondTerms

open ObsTorus ObsTorus.PeriodQuotient

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
  (X : StepOn 𝕜 n G G') (B : Finset G')

@[expose] noncomputable def defectBudget (c b : ℝ) : ℝ :=
  b * (2 * b + 2 * (1 + √X.S.c₀ + b)) *
    Real.exp (-c * ((cutRange X.M : ℝ) / X.g.side - 2))

theorem defect_value {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {c b d : ℝ} {ε : EdgeCoef} (hg : X.g.IsLawful) (hc : 0 ≤ c) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hO : X.O.IsBounded X.g c b) (hex : X.O.IsExact unitStep unitStep X.S.c₀)
    (hR : X.O.root' = edgeKer ε) (hInv : X.O.IsCovariant X.g)
    (hM : 10 * (X.g.side : ℝ) ≤ X.M) (v : G' → E) (hv : ∀ x, ‖v x‖ ≤ d)
    (h : DefectRow X B) (o : G') (ha : HasAnchor X B h o)
    (hB : wide X.g X.T' X.M 1 {o} ⊆ B) : ‖defect X B v h‖ ≤ defectBudget X c b * d := by
  have hroot := (root_cut_rows (s := cutRange X.M) hg hc hO).2.1
  have hN := (defect_cut_rows (s := cutRange X.M) hg hc hO).2.1
  rw [defect_plane X B hR hInv hroot hN hd v hv h (liftDefect X B h)
    (((coarseSites X.T').rows.sum (coarseSites X.T')).proj_lift _)
    (defect_support X B hg hM h o ha hB)]
  exact plane_defect_le hg hc hb hd hO hex (fun x => hv (X.T'.proj x)) _

theorem defect_jet {c b : ℝ} {ε : EdgeCoef} (hg : X.g.IsLawful) (hc : 0 ≤ c) (hb : 0 ≤ b)
    (hO : X.O.IsBounded X.g c b) (hex : X.O.IsExact unitStep unitStep X.S.c₀)
    (hR : X.O.root' = edgeKer ε) (hInv : X.O.IsCovariant X.g)
    (hM : 10 * (X.g.side : ℝ) ≤ X.M) (hu : 0 < X.u') (hu' : 8 * X.u' ≤ 1)
    (q : Config G n) (V : Config G' n) (h : DefectRow X B) (o : G') (ha : HasAnchor X B h o)
    (hB : wide X.g X.T' X.M 1 {o} ⊆ B) :
    JetAt 8 X.u' (fun W => (X.quad B q W).N h) V (8000000 * (defectBudget X c b) ^ 2) := by
  let F (W : Config G' n) := defect X B (fun Y => (W Y : Amb n)) h
  have he : (fun W => (X.quad B q W).N h) =
      fun W => inner ℝ (F W) (F W) / 2 := by
    funext W
    rw [EnergyData.N, ← defect_eq, real_inner_self_eq_norm_sq]
  rw [he]
  apply Jet8.readout
  · intro m A
    have hs := defect_smooth X B (fun Y => (rotation_smooth A V Y).contDiffAt) h
    exact (ContDiffAt.inner ℝ hs hs).div_const _
  · intro m hm A hA
    let v (Y : G') (z : Fin m → ℝ) : Amb n := rotateSpins A z V Y
    have hs (Y : G') : ContDiffAt ℝ (⊤ : ℕ∞) (v Y) 0 :=
      (rotation_smooth A V Y).contDiffAt
    have hj (Y : G') (j : ℕ) (hj : j ≤ 8) : ‖iteratedFDeriv ℝ j (v Y) 0‖ ≤ 2 := by
      have hmt : (m : ℝ) * X.u' ≤ 8 * X.u' := by gcongr; exact_mod_cast hm
      have hrot := rotation_near A V Y (0 : Amb n) (by positivity : 0 < 8 * X.u')
        hu' hmt hu.le (fun k v => hA k Y v)
      have hv := hrot.2 j hj
      simpa using hv.trans (by simp; linarith)
    have hF : Jet8 (fun z => F (rotateSpins A z V)) (2 * defectBudget X c b) := by
      refine ⟨defect_smooth X B hs h, fun j h' => ?_⟩
      change ‖iteratedFDeriv ℝ j (fun z => defect X B (fun Y => v Y z) h) 0‖ ≤ _
      rw [defect_deriv X B j hs h]
      exact (defect_value X B hg hc hb (by norm_num : (0 : ℝ) ≤ 2) hO hex hR hInv hM
        _ (fun Y => hj Y j h') h o ha hB).trans_eq (mul_comm _ _)
    have hj := (hF.inner hF).smul (1 / 2)
    convert hj using 1
    · funext z
      simp [div_eq_mul_inv, smul_eq_mul, mul_comm]
    · rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      ring

end SigmaModel.BondTerms
