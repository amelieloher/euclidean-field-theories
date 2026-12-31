module

public import SigmaModel.Proofs.Exp.SquareTangent.Local
public import SigmaModel.Proofs.Exp.SquareTangent.RowBounds
import SigmaModel.Proofs.Obs.Energy.BlockSites
import SigmaModel.Proofs.Obs.TorusStep.Distance
import SigmaModel.Proofs.Lift.FlatScore.BlockMean

/-!
# Tangential row estimates, L1363–L1374

The cubic error is the graph-chart remainder in the fixed reference frame, together with
the normalization error of an observation. The affine vector has linear size.
-/

public section

namespace SigmaModel.ExpSquareTangent

open ObsJets
open scoped Topology

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')

theorem roots_in_region (s : StepState n G G') (o : G') (h : RowOf G ⊕ G')
    (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (ho : X.IsRowAt h o) (hB : wide X.g X.T' X.M 1 {o} ⊆ s.B)
    (hM : 1000 * ((X.g.side : ℝ) + 1) ≤ X.M) :
    ∀ i e, h = .inl (i, e) → ∀ f, X.ker.root e f ≠ 0 → f ∈ X.edges s.B := by
  intro i e he f hf
  subst h
  rcases ho with ho | ho
  · exact root_edge_mem X hg hc (Or.inl rfl) ho hB hM hf
  · exact root_edge_mem X hg hc (Or.inr rfl) ho hB hM hf

theorem normalization_bound {A : ℕ → ℝ} (hg : X.g.IsRegular A)
    (hc : X.T.IsCoarse X.g X.T') (s : StepState n G G') (o : G') (h : RowOf G ⊕ G')
    (hh : h ∈ (Finset.univ ×ˢ X.edges s.B).disjSum s.B) (ho : X.IsRowAt h o)
    (hu : 0 ≤ X.u) (hk : 0 ≤ X.Kc) (hcut : 3 * X.Kc * X.u ≤ 1 / 2)
    (hsmall : X.IsSmall s (wide X.g X.T' X.M 1 {o}))
    (hfixed : ∀ x ∈ X.fixed s.B s.m, X.T.blockOf X.g X.T' x ∈ wide X.g X.T' X.M 1 {o} →
      X.turnSq s.V s.q x < (X.Kc * X.u) ^ 2) :
    ‖tang (s.V o : Amb n) (normalizationRest X s.q h)‖ ≤ (3 * X.Kc * X.u) ^ 3 := by
  classical
  cases h with
  | inl r => simp [normalizationRest, SigmaModel.tang]; positivity
  | inr Y =>
    have hY : Y ∈ s.B := Finset.inr_mem_disjSum.mp hh
    have hy : Y = o := ho
    subst o
    have hmem : Y ∈ wide X.g X.T' X.M 1 {Y} := by
      apply mem_wide_of_base_dist hg.lawful hc
      exact (ObsTorus.dist_le X.T (z := 0) (by simp)).trans (by simp [euclNorm])
    apply normalizationCorrection X.g.block X.g.weight
      (fun k => s.q (X.T.siteOf X.g X.T' Y k)) (s.V Y) (by positivity) hcut
      (fun k _ => ObsEnergy.grid_weight_nonneg hg k)
    · have hs := ObsEnergy.grid_weight_sum hg
      rwa [Finset.sum_coe_sort] at hs
    · intro k hk'
      have hp := LiftFlatScore.blockOf_siteOf hg.lawful X.T X.T' hc Y hk'
      have hm := (sites_iff X hg.lawful hc s.B _).mpr (hp.symm ▸ hY)
      have h := site_chord X s Y hu hk hsmall hfixed hm (hp.symm ▸ hmem)
      simpa only [StepOn.parent, hp] using h

/-- Constants multiplying the cubic remainder and the linear coordinate sum. -/
@[expose] def cubicConstant (Kc C : ℝ) : ℝ :=
  32768 * (16 + 3 * Kc) ^ 2 * 48 * C + (3 * Kc) ^ 3

@[expose] def coordinateConstant (Kc C : ℝ) : ℝ := C * 262145 * (16 + 3 * Kc)

theorem error_bound {A : ℕ → ℝ} (hg : X.g.IsRegular A)
    (hc : X.T.IsCoarse X.g X.T') (havg : X.O.avg = X.g.avg)
    (s : StepState n G G') (o : G') (h : RowOf G ⊕ G') (C : ℝ) (_hC : 0 ≤ C)
    (hh : h ∈ X.rows s.B s.m) (ho : X.IsRowAt h o)
    (hB : wide X.g X.T' X.M 1 {o} ⊆ s.B)
    (hgood : X.IsGood s (wide X.g X.T' X.M 1 {o}))
    (hsmall : X.IsSmall s (wide X.g X.T' X.M 1 {o}))
    (hfixed : ∀ x ∈ X.fixed s.B s.m, X.T.blockOf X.g X.T' x ∈ wide X.g X.T' X.M 1 {o} →
      X.turnSq s.V s.q x < (X.Kc * X.u) ^ 2)
    (hu : 0 < X.u) (hu' : 0 ≤ X.u') (hratio : X.u' ≤ 2 * X.u)
    (hw : 16 * X.u ≤ 1) (hk : 0 < X.Kc) (hcut : 3 * X.Kc * X.u ≤ 1 / 2)
    (hM : 1000 * ((X.g.side : ℝ) + 1) ≤ X.M) (hbig : 1 + (X.M : ℝ) ≤ X.big)
    (hsum : ∑ x ∈ X.sites s.B, |X.rowK h x| ≤ C) :
    JetAt 8 X.u' (fun V => tang (s.V o : Amb n)
      (X.phys s.B s.q V h - X.affineAt {s with V := V} (X.coord V s.q) h))
      s.V (cubicConstant X.Kc C * X.big * X.u ^ 3) := by
  classical
  let a := (16 + 3 * X.Kc) * X.u
  let b := 48 * X.big * X.u
  let e := s.V o
  have hbig₁ : 1 ≤ X.big := by linarith [Nat.cast_nonneg (α := ℝ) X.M]
  have hsup {x : G} (hx : X.rowK h x ≠ 0) :=
    row_support X s hg.lawful hc havg hh ho hgood hM hu' hx
  have hsite (x : G) (hx : x ∈ X.sites s.B) :
      PullbackBound X.u' s.V (fun V => X.rowK h x • tang (e : Amb n)
        ((s.q x : Amb n) - X.parent V x - X.coord V s.q x))
        (|X.rowK h x| * (32768 * a ^ 2 * b)) := by
    by_cases hz : X.rowK h x = 0
    · simpa [hz] using PullbackBound.const X.u' s.V (0 : Amb n)
    · have hq := site_chord X s o hu.le hk.le hsmall hfixed hx (hsup hz).1
      have h₁ : 16 * X.u + ‖(s.V (X.T.blockOf X.g X.T' x) : Amb n) - s.q x‖ ≤ a := by
        rw [norm_sub_rev]
        dsimp [a] at ⊢
        change ‖(s.q x : Amb n) - (s.V (X.T.blockOf X.g X.T' x) : Amb n)‖ ≤ _ at hq
        linarith
      have h₂ : 16 * X.u + ‖(s.V (X.T.blockOf X.g X.T' x) : Amb n) - e‖ ≤ b := by
        have hp := (hsup hz).2
        change ‖(s.V (X.T.blockOf X.g X.T' x) : Amb n) - e‖ ≤ _ at hp
        dsimp [b]
        calc
          _ ≤ 16 * X.u + 16 * (1 + X.M) * X.u' := by linarith
          _ ≤ 16 * X.u + 16 * X.big * (2 * X.u) := by
            gcongr
          _ = 16 * X.u + 32 * X.big * X.u := by ring
          _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hbig₁ hu.le]
      exact (siteRemainder (V := s.V) (X.T.blockOf X.g X.T' x) (s.q x) e
        (by positivity : 0 < 16 * X.u) hw (by linarith) hu' h₁ h₂).smul _
  have hj := PullbackBound.sum (X.sites s.B) hsite
  have hj' := hj.mono (show (∑ x ∈ X.sites s.B, |X.rowK h x| * (32768 * a ^ 2 * b)) ≤
      C * (32768 * a ^ 2 * b) by
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hsum (by dsimp [b]; positivity))
  have hh' : h ∈ (Finset.univ ×ˢ X.edges s.B).disjSum s.B := (Finset.mem_filter.mp hh).1
  have hnorm := normalization_bound X hg hc s o h hh' ho hu.le hk.le hcut hsmall hfixed
  have hn := (PullbackBound.const X.u' s.V (tang (e : Amb n)
    (normalizationRest X s.q h))).mono hnorm
  have hjet := (hj'.add hn).toJetAt
  have hbound : C * (32768 * a ^ 2 * b) + (3 * X.Kc * X.u) ^ 3 ≤
      cubicConstant X.Kc C * X.big * X.u ^ 3 := by
    dsimp [a, b, cubicConstant]
    nlinarith only [mul_le_mul_of_nonneg_right hbig₁
      (show 0 ≤ (3 * X.Kc * X.u) ^ 3 by positivity)]
  have hf := jetMono hjet hbound
  have hroot := roots_in_region X s o h hg.lawful hc ho hB hM
  have heq : (fun V => tang (e : Amb n) (X.phys s.B s.q V h - uncutAffine X s h V)) =
      fun V => (∑ x ∈ X.sites s.B, X.rowK h x • tang (e : Amb n)
        ((s.q x : Amb n) - X.parent V x - X.coord V s.q x)) +
          tang (e : Amb n) (normalizationRest X s.q h) :=
    funext fun V => uncut_error X hg hc havg s h hh' hroot e V
  rw [← heq] at hf
  apply jetCongr hf
  intro m As
  filter_upwards [affine_eventually X s h hu hk
    (fun x hx hz => hfixed x hx (hsup hz).1) m As] with z hz
  rw [hz]

theorem affine_coordinate_bound {A : ℕ → ℝ} (hg : X.g.IsRegular A)
    (hc : X.T.IsCoarse X.g X.T') (havg : X.O.avg = X.g.avg)
    (s : StepState n G G') (o : G') (h : RowOf G ⊕ G') (C : ℝ)
    (hh : h ∈ X.rows s.B s.m) (ho : X.IsRowAt h o)
    (hgood : X.IsGood s (wide X.g X.T' X.M 1 {o}))
    (hsmall : X.IsSmall s (wide X.g X.T' X.M 1 {o}))
    (hfixed : ∀ x ∈ X.fixed s.B s.m, X.T.blockOf X.g X.T' x ∈ wide X.g X.T' X.M 1 {o} →
      X.turnSq s.V s.q x < (X.Kc * X.u) ^ 2)
    (hu : 0 < X.u) (hu' : 0 ≤ X.u') (hratio : X.u' ≤ 2 * X.u)
    (hw : 16 * X.u ≤ 1) (hk : 0 < X.Kc)
    (hM : 1000 * ((X.g.side : ℝ) + 1) ≤ X.M)
    (hsum : ∑ x ∈ X.sites s.B, |X.rowK h x| ≤ C) (D : ℝ)
    (haff : JetAt 8 X.u' (fun V => X.affine {s with V := V} h) s.V D) :
    JetAt 8 X.u' (fun V => tang (s.V o : Amb n)
      (X.affineAt {s with V := V} (X.coord V s.q) h))
      s.V (coordinateConstant X.Kc C * X.u + D) := by
  classical
  let a := (16 + 3 * X.Kc) * X.u
  have hsite (x : G) (hx : x ∈ X.free s.B s.m) :
      PullbackBound X.u' s.V (fun V => X.rowK h x • X.coord V s.q x)
        (|X.rowK h x| * (262145 * a)) := by
    by_cases hz : X.rowK h x = 0
    · simpa [hz] using PullbackBound.const X.u' s.V (0 : Amb n)
    · have hsup := (row_support X s hg.lawful hc havg hh ho hgood hM hu' hz).1
      have hq := site_chord X s o hu.le hk.le hsmall hfixed (Finset.mem_filter.mp hx).1 hsup
      have ha : 16 * X.u + ‖(s.V (X.T.blockOf X.g X.T' x) : Amb n) - s.q x‖ ≤ a := by
        rw [norm_sub_rev]
        change ‖(s.q x : Amb n) - (s.V (X.T.blockOf X.g X.T' x) : Amb n)‖ ≤ _ at hq
        dsimp [a]
        linarith
      exact (siteCoord (V := s.V) (X.T.blockOf X.g X.T' x) (s.q x)
        (by positivity : 0 < 16 * X.u) hw (by linarith) hu' ha).smul _
  have hs' : ∑ x ∈ X.free s.B s.m, |X.rowK h x| ≤ C :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => abs_nonneg _)).trans hsum
  have hjet := (PullbackBound.sum (X.free s.B s.m) hsite).toJetAt
  have hjet' := jetMono hjet (show
      ∑ x ∈ X.free s.B s.m, |X.rowK h x| * (262145 * a) ≤ coordinateConstant X.Kc C * X.u by
    rw [← Finset.sum_mul]
    unfold coordinateConstant
    dsimp [a]
    nlinarith only [mul_le_mul_of_nonneg_right hs' (show 0 ≤ 262145 *
      ((16 + 3 * X.Kc) * X.u) by positivity)])
  exact jetTang (jetAdd hjet' haff) (s.V o)

end SigmaModel.ExpSquareTangent
