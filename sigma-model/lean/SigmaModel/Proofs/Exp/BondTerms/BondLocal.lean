module

public import SigmaModel.Proofs.Exp.BondTerms.MeanRemainder

/-!
# Local jets of U and Z at an unassigned bond (L1352–L1355, L1407–L1416)
For BondTermsSmall.
-/

public section

namespace SigmaModel.BondTerms

open scoped Matrix

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (X : StepOn 𝕜 n G G') (s : StepState n G G') (f : X.T'.bondsIn s.B)

theorem u_smooth {m : ℕ} (A : Fin m → G' → Skew n) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun z => (X.quad s.B s.q (rotateSpins A z s.V)).U f) 0 := by
  simp only [u_eq_sum]
  have hv (Y : G') : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun z => (rotateSpins A z s.V Y : Amb n)) 0 := (rotation_smooth A s.V Y).contDiffAt
  have hq (x : G) : ContDiffAt ℝ (⊤ : ℕ∞) (fun _ : Fin m → ℝ => (s.q x : Amb n)) 0 :=
    contDiffAt_const
  exact ContDiffAt.sum fun i _ => (ContDiffAt.inner ℝ
    (coarseD_smooth X s.B hv (i, f)) (uResidual_smooth X s.B hq hv (i, f))).add
      (meanRemainder_smooth X s f A i)

theorem bond_local {R t c b : ℝ} {A₀ : ℕ → ℝ} {ε ε' : EdgeCoef}
    (hg : X.g.IsRegular A₀) (hc : X.T.IsCoarse X.g X.T') (hM : 1000 * (X.g.side : ℝ) ≤ X.M)
    {a : Lattice} {o : G'} (ha : X.T'.proj a = o)
    (hf : NearBase X a 0 (X.g.mat *ᵥ (liftBond X s f).1))
    (hfar : ¬ X.Near s.m 5 (X.g.coarsePlace (liftBond X s f)))
    (hB : wide X.g X.T' X.M 1 {o} ⊆ s.B)
    (hGood : X.IsGood s (wide X.g X.T' X.M 1 {o}))
    (hSmall : X.IsSmall s (wide X.g X.T' X.M 1 {o}))
    (hRoot : X.O.root = edgeKer ε) (hRoot' : X.O.root' = edgeKer ε')
    (hex : X.O.IsExact unitStep unitStep X.S.c₀) (hCov : X.O.IsCovariant X.g)
    (havg : X.O.avg = X.g.avg) (hbound : X.O.IsBounded X.g c b)
    (hcut : OtherCutBounds X.O X.cutO R t)
    (hR : 0 ≤ R) (ht : 0 ≤ t) (hc' : 0 ≤ c) (hb : 0 ≤ b)
    (hc₀ : X.S.c₀ ≤ 1) (hK : 0 ≤ X.Kc) (hu : 0 < X.u') (hu' : X.u' ≤ 2 * X.u)
    (hu8 : 8 * X.u' ≤ 1) (hKu : 3 * X.Kc * X.u ≤ 1 / 2) :
    JetAt 8 X.u' (fun V => (X.quad s.B s.q V).U f) s.V
      (uTailBudget X.S.c₀ R * t + meanBudget R X.Kc * (1 + X.M) ^ 2 * X.u ^ 4) ∧
    JetAt 8 X.u' (fun V => (X.quad s.B s.q V).Z f) s.V (zBudget X.S.c₀ R * t) := by
  have hrow := root'_fold_rows X hRoot' hex.root'_symm hcut.root'.cut
  have hmt := m_fold_cols X hg.lawful hc hRoot' hex hCov hcut.M.cut hcut.Mt.cut
  constructor
  · apply Jet8.readout
    · intro m A
      exact u_smooth X s f A
    · intro m hm A hA
      have hlinear i := linear_fields X s f hg hc hM ha hf hB hRoot hRoot' hex hCov havg hbound
        hcut hR ht hc' hb hu hu8 hm A hA i
      have hmean i := meanRemainder_jet8 X s f hg hc hM ha hf hfar hB hGood hSmall
        hRoot' hex hCov hc₀ hrow hmt hR hK hu hu' hu8 hKu hm A hA i
      have hterm i := ((hlinear i).1.inner (hlinear i).2.2).add (hmean i)
      have hs := Jet8.sum (S := Finset.univ) (fun i _ => hterm i)
      convert hs using 1
      · funext z
        rw [u_eq_sum]
      · simp [uTailBudget]
        ring
  · apply Jet8.readout
    · intro m A
      exact z_smooth X s f A
    · intro m hm A hA
      have hlinear i := linear_fields X s f hg hc hM ha hf hB hRoot hRoot' hex hCov havg hbound
        hcut hR ht hc' hb hu hu8 hm A hA i
      have hterm i := (hlinear i).1.inner (hlinear i).2.1
      have hs := (Jet8.sum (S := Finset.univ) (fun i _ => hterm i)).smul (1 / 2)
      convert hs using 1
      · funext z
        rw [z_eq]
        simp [div_eq_mul_inv, smul_eq_mul, mul_comm]
      · simp [zBudget]
        ring

end SigmaModel.BondTerms
