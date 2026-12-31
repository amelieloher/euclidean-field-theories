module

public import SigmaModel.Proofs.Exp.BondTerms.BondTransport
public import SigmaModel.Proofs.Exp.BondTerms.FarGeometry

/-!
# Jets of the linear residuals and of Z (L1407–L1411)
For BondTermsSmall.
-/

public section

namespace SigmaModel.BondTerms

open scoped Matrix

@[expose] noncomputable def coarseBudget (c₀ R : ℝ) : ℝ := 4 * (1 + √c₀ + R)

@[expose] noncomputable def zLinearBudget (c₀ R : ℝ) : ℝ :=
  2 * (2 * R + 2 * R ^ 2 * (2 * R + 4 * (1 + √c₀ + R)))

@[expose] noncomputable def uLinearBudget (c₀ R : ℝ) : ℝ :=
  2 * (R * (2 * R + 2 * (1 + √c₀ + R)) + 2 * R)

@[expose] noncomputable def zBudget (c₀ R : ℝ) : ℝ :=
  4000000 * coarseBudget c₀ R * zLinearBudget c₀ R

@[expose] noncomputable def uTailBudget (c₀ R : ℝ) : ℝ :=
  8000000 * coarseBudget c₀ R * uLinearBudget c₀ R

theorem rotation_jet_bound {I : Type} {n m : ℕ} (A : Fin m → I → Skew n)
    (V : Config I n) {u : ℝ} (hu : 0 < u) (hu' : 8 * u ≤ 1) (hm : m ≤ 8)
    (hA : ∀ j x v, ‖Matrix.toEuclideanLin (A j x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ u * ‖v‖)
    (Y : I) : Jet8 (fun z => (rotateSpins A z V Y : Amb n)) 2 := by
  have hm' : (m : ℝ) ≤ 8 := by exact_mod_cast hm
  have hmt := mul_le_mul_of_nonneg_right hm' hu.le
  have h := rotation_near A V Y (0 : Amb n) (by positivity : 0 < 8 * u)
    hu' hmt hu.le (fun j v => hA j Y v)
  have hle : 8 * u + ‖(V Y : Amb n) - 0‖ ≤ 2 := by simp; linarith
  simpa using h.mono hle

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (X : StepOn 𝕜 n G G') (s : StepState n G G') (f : X.T'.bondsIn s.B)

theorem linear_fields {R t c b : ℝ} {A₀ : ℕ → ℝ} {ε ε' : EdgeCoef}
    (hg : X.g.IsRegular A₀) (hc : X.T.IsCoarse X.g X.T') (hM : 1000 * (X.g.side : ℝ) ≤ X.M)
    {a : Lattice} {o : G'} (ha : X.T'.proj a = o)
    (hf : NearBase X a 0 (X.g.mat *ᵥ (liftBond X s f).1))
    (hB : wide X.g X.T' X.M 1 {o} ⊆ s.B)
    (hRoot : X.O.root = edgeKer ε) (hRoot' : X.O.root' = edgeKer ε')
    (hex : X.O.IsExact unitStep unitStep X.S.c₀) (hO : X.O.IsCovariant X.g)
    (havg : X.O.avg = X.g.avg) (hbound : X.O.IsBounded X.g c b)
    (hcut : OtherCutBounds X.O X.cutO R t)
    (hR : 0 ≤ R) (ht : 0 ≤ t) (hc' : 0 ≤ c) (hb : 0 ≤ b)
    (hu : 0 < X.u') (hu' : 8 * X.u' ≤ 1)
    {m : ℕ} (hm : m ≤ 8) (A : Fin m → G' → Skew n)
    (hA : ∀ j x v, ‖Matrix.toEuclideanLin (A j x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ X.u' * ‖v‖)
    (i : Fin 2) :
    let v := fun z Y => (rotateSpins A z s.V Y : Amb n)
    Jet8 (fun z => coarseD X s.B (v z) (i, f)) (coarseBudget X.S.c₀ R) ∧
      Jet8 (fun z => zResidual X s.B (v z) (i, f)) (zLinearBudget X.S.c₀ R * t) ∧
      Jet8 (fun z => uResidual X s.B (fun x => (s.q x : Amb n)) (v z) (i, f))
        (uLinearBudget X.S.c₀ R * t) := by
  intro v
  let w (Y : G') (z : Fin m → ℝ) := v z Y
  let q (x : G) (_ : Fin m → ℝ) : Amb n := s.q x
  have hw (Y : G') := rotation_jet_bound A s.V hu hu' hm hA Y
  have hws (Y : G') : ContDiffAt ℝ (⊤ : ℕ∞) (w Y) 0 := (hw Y).1
  have hqs (x : G) : ContDiffAt ℝ (⊤ : ℕ∞) (q x) 0 := contDiffAt_const
  have hq (x : G) : Jet8 (q x) 2 := (Jet8.const _).mono (by simp)
  let r : RowOf Lattice := (i, liftBond X s f)
  have hr : (r.1, projEdge X r.2) = rowVal X s.B (i, f) := by
    simp [r, rowVal, liftBond_proj]
  have hn : NearBase X a 0 (cBase X.g r) := hf
  refine ⟨⟨coarseD_smooth X s.B hws _, fun j hj => ?_⟩,
    ⟨zResidual_smooth X s.B hws _, fun j hj => ?_⟩,
    ⟨uResidual_smooth X s.B hqs hws _, fun j hj => ?_⟩⟩
  · change ‖iteratedFDeriv ℝ j (fun z => coarseD X s.B (fun Y => w Y z) (i, f)) 0‖ ≤ _
    rw [coarseD_deriv X s.B j hws]
    rw [coarse_near_plane X s.B hg.lawful hM ha hB hRoot' hcut.root'.cut
      (by norm_num : (0 : ℝ) ≤ 2) _ (fun Y => (hw Y).2 j hj) r _ hr hn (by omega)]
    exact (planeD_le hcut.root'.cut hR (by norm_num : (0 : ℝ) ≤ 2)
      (fun Y => (hw (X.T'.proj Y)).2 j hj) r).trans_eq (by unfold coarseBudget; ring)
  · change ‖iteratedFDeriv ℝ j (fun z => zResidual X s.B (fun Y => w Y z) (i, f)) 0‖ ≤ _
    rw [zResidual_deriv X s.B j hws]
    rw [zResidual_plane X s.B hg.lawful hc hM ha hB hRoot' hex hO hcut
      (by norm_num : (0 : ℝ) ≤ 2) _ (fun Y => (hw Y).2 j hj) r _ hr hn]
    have hM := abs_isoM hg.lawful hc' hbound
    have hN := ObsFold.AbsBound.of_weighted hc' (fun _ _ => ObsTorus.euclNorm_nonneg _) hbound.isoN
    exact (planeZ_le hcut hex hM hN hR ht (by norm_num : (0 : ℝ) ≤ 2)
      (fun Y => (hw (X.T'.proj Y)).2 j hj) r).trans_eq (by unfold zLinearBudget; ring)
  · change ‖iteratedFDeriv ℝ j (fun z => uResidual X s.B (fun x => q x z)
      (fun Y => w Y z) (i, f)) 0‖ ≤ _
    rw [uResidual_deriv X s.B j hqs hws]
    rw [uResidual_plane X s.B hg.lawful hc hM ha hB hRoot hRoot' hex hO havg hcut
      (by norm_num : (0 : ℝ) ≤ 2) _ _ (fun x => (hq x).2 j hj)
      (fun Y => (hw Y).2 j hj) r _ hr hn]
    have hU := planeU_le (s := cutRange X.M) hcut hg hc' hb hbound hex havg hR ht
      (by norm_num : (0 : ℝ) ≤ 2) (fun x => (hq (X.T.proj x)).2 j hj)
      (fun Y => (hw (X.T'.proj Y)).2 j hj) r
    exact hU.trans_eq (by unfold uLinearBudget; ring)

theorem z_smooth {m : ℕ} (A : Fin m → G' → Skew n) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun z => (X.quad s.B s.q (rotateSpins A z s.V)).Z f) 0 := by
  simp only [z_eq]
  have hv (Y : G') : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun z => (rotateSpins A z s.V Y : Amb n)) 0 := (rotation_smooth A s.V Y).contDiffAt
  apply ContDiffAt.div_const
  exact ContDiffAt.sum fun i _ => ContDiffAt.inner ℝ
    (coarseD_smooth X s.B hv (i, f)) (zResidual_smooth X s.B hv (i, f))

end SigmaModel.BondTerms
