module

public import SigmaModel.Proofs.Exp.FarResidual.AffineJet
public import SigmaModel.Proofs.Exp.FarResidual.ResidualEstimate
import SigmaModel.Proofs.Exp.FarResidual.WindowDefect
import SigmaModel.Proofs.Exp.CentreMean.Proof
public import SigmaModel.Proofs.Exp.CentreMean.Kernels
import SigmaModel.Proofs.Exp.FarResidual.Smooth

/-!
# The quantitative residual comparison at one regular step (L1378–L1395)
-/

public section

namespace SigmaModel.FarResidual

open LiftFlatProof ExpCentreMean
open scoped Matrix

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (X : StepOn 𝕜 n G G') (s : StepState n G G')

private theorem point_of_rotation' {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {B : ℝ} (h : RotationBound f B) :
    PointJets 8 0 B f :=
  ⟨h.1.contDiffAt.of_le (by simp), fun j hj => by simpa using h.2 j hj⟩

private theorem rad_predictor {m : ℕ} (A : Fin m → G' → Skew n) (o : G')
    {B P : ℝ} (hB : 0 ≤ B)
    (hP : ∀ y, ∑ Y ∈ readSet X o, |X.ker.pred y Y| ≤ P) (x : G)
    (hRad : ∀ Y, PointJets 8 0 B (fun z =>
      inner ℝ (X.parent (rotateSpins A z s.V) x : Amb n)
        (relativeField X o (rotateSpins A z s.V) Y))) :
    PointJets 8 0 ((1 + P) * B) (fun z =>
      inner ℝ (X.parent (rotateSpins A z s.V) x : Amb n)
        (predictorChange X o (relativeField X o (rotateSpins A z s.V)) x)) := by
  have hsum := point_weighted (readSet X o) (X.ker.pred x) _ hB
    (fun Y _ _ => hRad Y) (hP x)
  have h := (hRad (X.T.blockOf X.g X.T' x)).sub hsum
  have he : (fun z => inner ℝ (X.parent (rotateSpins A z s.V) x : Amb n)
      (relativeField X o (rotateSpins A z s.V) (X.T.blockOf X.g X.T' x)) -
      ∑ Y ∈ readSet X o, X.ker.pred x Y •
        inner ℝ (X.parent (rotateSpins A z s.V) x : Amb n)
          (relativeField X o (rotateSpins A z s.V) Y)) =
      fun z => inner ℝ (X.parent (rotateSpins A z s.V) x : Amb n)
        (predictorChange X o (relativeField X o (rotateSpins A z s.V)) x) := by
    funext z
    simp [predictorChange, parentField, inner_sub_right, inner_sum, inner_smul_right, smul_eq_mul]
  rw [he] at h
  exact h.weaken (by ring_nf; exact le_rfl)

@[expose] def sourceEnvelope (X : StepData) (H P ε : ℝ) : ℝ :=
  ε * (2 * (2 + 2 * H + P)) * (32 * (1 + (X.M : ℝ)) * X.u')

@[expose] def meanEnvelope (X : StepData) (H P K ε η : ℝ) : ℝ :=
  let b := (1 + P) * (32 * (1 + (X.M : ℝ)) * X.u')
  let d := 48 * (1 + (X.M : ℝ)) * X.u'
  let l := sourceEnvelope X H P ε
  (1 + 65536 * (2 : ℝ) ^ 2) *
      (K * (131072 * 2 * (H * (H * b + l)) * d) + (K * (H * l) + η * b)) +
    512 * ((1 + P) * (256 * d ^ 2))

@[expose] def residualEnvelope (X : StepData) (H P K ε η : ℝ) : ℝ :=
  H * meanEnvelope X H P K ε η + sourceEnvelope X H P ε

open Classical in
theorem pointwise_residual {Ag : ℕ → ℝ} (hg : X.g.IsRegular Ag)
    (hc : X.T.IsCoarse X.g X.T') (havg : X.O.avg = X.g.avg) (o : G')
    (hM : 1000 * ((X.g.side : ℝ) + 2) ≤ X.M)
    (hB : wide X.g X.T' X.M 1 {o} ⊆ s.B)
    (hgood : X.IsGood s (wide X.g X.T' X.M 1 {o}))
    (hfar : ¬ X.Near s.m 4 (X.g.blockPlace (X.T'.lift o)))
    (hc₀ : 0 ≤ X.S.c₀) (hc₀' : X.S.c₀ ≤ 1)
    (hw : 0 < X.u') (hsmall : 8 * X.u' ≤ 1)
    {H P K ε η : ℝ} (hH : 1 ≤ H) (hP : 0 ≤ P) (hK : 0 ≤ K)
    (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hfull : FullKernelFacts X.T X.T' (X.O.fold X.T X.T') X.S.c₀)
    (hr : CutBudget (X.O.fold X.T X.T').root X.ker.root H ε)
    (hr' : CutBudget (X.O.fold X.T X.T').root' X.ker.root' H ε)
    (hM' : CutBudget (X.O.fold X.T X.T').isoM X.ker.isoM H ε)
    (hpred : RowBudget X.ker.pred P) (hD : KernelBudgets X H)
    (hC : ∀ x, ∑ y ∈ X.free s.B s.m, |X.covK s.B s.m x y| ≤ K)
    (hdef : ∀ x, ∑ y ∈ X.free s.B s.m,
      |windowDefect X.prec X.T.dist (X.free s.B s.m) X.range 0 y x| ≤ η)
    (h : RowOf G ⊕ G') (hh : X.IsRowAt h o) :
    JetAt 8 X.u' (fun V => X.resid {s with V := V} h) s.V
      (residualEnvelope X.toStepData H P K ε η) := by
  classical
  refine ⟨fun m A => (residual_smooth A s hc hg h).contDiffAt.of_le (by simp), ?_⟩
  intro m hm A hA
  let S := X.free s.B s.m
  let R := X.rows s.B s.m
  let b₀ := 32 * (1 + (X.M : ℝ)) * X.u'
  let b := (1 + P) * b₀
  let d := 48 * (1 + (X.M : ℝ)) * X.u'
  let l := sourceEnvelope X.toStepData H P ε
  let w (y : G) (z : Fin m → ℝ) :=
    predictorChange X o (relativeField X o (rotateSpins A z s.V)) y
  let p (y : G) (z : Fin m → ℝ) := X.parent (rotateSpins A z s.V) y
  let F (r : RowOf G ⊕ G') (z : Fin m → ℝ) := X.affine {s with V := rotateSpins A z s.V} r
  have hloc := local_stencil X hg.lawful hc havg s o hB hfar hh hM
  have hloc_h : X.T.placeDist (X.g.blockPlace (X.T'.lift o)) (row_location X h) ≤ X.M / 10 :=
    (row_location_at X hg.lawful hc hh).trans (by linarith [Nat.cast_nonneg (α := ℝ) X.g.side])
  have hPsum (y : G) : ∑ Y ∈ readSet X o, |X.ker.pred y Y| ≤ P :=
    ((hpred y).1.sum_le_tsum _ (fun _ _ => abs_nonneg _)).trans (hpred y).2
  have hv (Y : G') : PointJets 8 0 b₀ (fun z => relativeField X o (rotateSpins A z s.V) Y) :=
    relative_jets X s A o hg.lawful hc hM hgood hfar hw hsmall hm hA Y
  have hwj (y : G) : PointJets 8 0 b (w y) :=
    predictorChange_jets X o _ (by dsimp [b₀]; positivity) hv y (hPsum y)
  have hFj (r : RowOf G ⊕ G') (hrow : r ∈ R)
      (hnear : X.T.placeDist (X.g.blockPlace (X.T'.lift o)) (row_location X r) ≤ X.M / 10) :
      PointJets 8 0 l (fun z => F r z - ∑ x ∈ S, X.rowK r x • w x z) :=
    affine_source_jet X s hg hc havg o hM hB hfar hc₀ hc₀' (B := b₀) hH hε
      (by dsimp [b₀]; positivity) hP hfull hr hr' hM' hpred hnear hrow A hv
  have hp (y : G) : PointJets 8 0 2 (fun z => (p y z : Amb n)) :=
    point_of_rotation' (rotatedSpin_bound A s.V _ hw hsmall hm (fun j => hA j _))
  have hmean (x : G) (hx : x ∈ S) (hDne : X.rowK h x ≠ 0) :
      PointJets 8 0 (meanEnvelope X.toStepData H P K ε η)
        (fun z => X.mu {s with V := rotateSpins A z s.V} x + w x z) := by
    have hxnear : X.T.placeDist (X.g.blockPlace (X.T'.lift o)) (X.T.sitePlace x) ≤ X.M / 10 :=
      (place_triangle X.T _ (row_location X h) _).trans
        (by linarith [row_location_at X hg.lawful hc hh, rowK_place_bound X hg.lawful hc havg hDne,
          cutRange_le X, Nat.cast_nonneg (α := ℝ) X.g.side])
    have hynear (y : G) (hy : X.covK s.B s.m x y ≠ 0) :
        X.T.placeDist (X.g.blockPlace (X.T'.lift o)) (X.T.sitePlace y) ≤ X.M / 5 :=
      (place_triangle X.T _ (X.T.sitePlace x) _).trans
        (by linarith [site_place_le_dist X x y, cov_place_bound X s hy, range_le X])
    have hdj (y : S) (hy : X.covK s.B s.m x y ≠ 0) :
        PointJets 8 0 d (fun z => (p y z : Amb n) - p x z) := by
      have h₁ := local_parent_chord X s hg.lawful hc o hgood hfar hM hw.le (hynear y hy)
      have h₂ := local_parent_chord X s hg.lawful hc o hgood hfar hM hw.le
        (hxnear.trans (by linarith [Nat.cast_nonneg (α := ℝ) X.M]))
      have hnorm := norm_sub_le_norm_sub_add_norm_sub (X.parent s.V y : Amb n)
        (s.V o : Amb n) (X.parent s.V x : Amb n)
      rw [norm_sub_rev (s.V o : Amb n) (X.parent s.V x : Amb n)] at hnorm
      have hh' := point_of_rotation' (rotatedSpin_diff A s.V
        (X.T.blockOf X.g X.T' y) (X.T.blockOf X.g X.T' x) hw hsmall hm hA)
      simp only [StepOn.parent] at hnorm h₁ h₂
      exact hh'.weaken (by
        dsimp [d]
        linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) X.M) hw.le])
    let i : S := ⟨x,hx⟩
    have hdef' : ∑ y : S, |(X.matC s.B s.m * ((X.matD s.B s.m)ᵀ * X.matD s.B s.m) -
        (1 : Matrix S S ℝ)) i y| ≤ η := by
      have he (y : S) :
          (X.matC s.B s.m * ((X.matD s.B s.m)ᵀ * X.matD s.B s.m) -
            (1 : Matrix S S ℝ)) i y =
            windowDefect X.prec X.T.dist S X.range 0 y x :=
        restricted_defect X s i y fun z hz r hr => by
          by_contra hne
          exact hr ((hloc.2.2 x hDne z hz r hne).1)
      simp only [he]
      rw [sum_subtype_abs S (fun y => windowDefect X.prec X.T.dist S X.range 0 y x)]
      exact hdef x
    have hcmp := finite_mean_comparison (X.matD s.B s.m) (X.matC s.B s.m)
      (fun y z => p y z) (fun r z => F r z) (fun y z => w y z) i
      (A := 2) (H := H) (K := K) (B := b) (ε := l) (δ := d) (η := η)
      (by norm_num) (zero_le_one.trans hH) hK (by dsimp [b,b₀]; positivity)
      (by dsimp [l,sourceEnvelope]; positivity) (by dsimp [d]; positivity) hη
      (fun y => hp y) hdj (fun y => hwj y)
      (fun r => by simpa only [StepOn.matD, sum_subtype_abs] using hD.row r S)
      (fun y => by
        change ∑ r : R, |X.rowK r y| ≤ H
        rw [sum_subtype_abs R (fun r => X.rowK r y)]
        exact hD.col y R)
      (by simpa only [StepOn.matC, sum_subtype_abs] using hC x) hdef'
      (fun y hy r hr => by
        have hj := hFj r r.property (hloc.2.2 x hDne y hy r hr).2.1
        convert hj using 1
        funext z
        congr 1
        exact (Finset.sum_subtype S (fun _ => Iff.rfl)
          (fun j => X.rowK r j • w j z)).symm)
    have hrad := rad_predictor X s A o (B := 256 * d ^ 2)
      (by positivity) hPsum x
      (relative_radial_jets X s A o hg.lawful hc hM hgood hfar hw hsmall hm hA
        (hxnear.trans (by linarith [Nat.cast_nonneg (α := ℝ) X.M])))
    have hnormal := point_smul hrad (hp x)
    have h := hcmp.add hnormal
    have he : (fun z => tangentMean (X.matD s.B s.m) (X.matC s.B s.m)
        (fun y => p y z) (fun r => F r z) i + tang (p x z : Amb n) (w x z) +
        inner ℝ (p x z : Amb n) (w x z) • (p x z : Amb n)) =
        fun z => X.mu {s with V := rotateSpins A z s.V} x + w x z := by
      funext z
      have hx' : x ∈ X.free s.B s.m := hx
      simp only [StepOn.mu, hx', dite_true, p, F, tang]
      abel
    rw [he] at h
    exact h.weaken (by unfold meanEnvelope; dsimp [b,b₀,d,l]; ring_nf; exact le_rfl)
  have hhF := hFj h hloc.1 hloc_h
  have hhF' : PointJets 8 0 l (fun z => (∑ x ∈ S, X.rowK h x • (-w x z)) + F h z) := by
    convert hhF using 1
    funext z
    simp only [smul_neg, Finset.sum_neg_distrib]
    abel
  have hj := residual_bound_of_mean X s A (B := H) (ε := meanEnvelope X.toStepData H P K ε η)
    (δ := l) (by unfold meanEnvelope; dsimp [sourceEnvelope]; positivity)
    (hD.row h S) (fun x z => -w x z)
    (fun x hx hne => by simpa only [sub_neg_eq_add] using hmean x hx hne) hhF'
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans ?_
  · simp [Pi.norm_single]
  · exact hj.bound m hm

end SigmaModel.FarResidual
