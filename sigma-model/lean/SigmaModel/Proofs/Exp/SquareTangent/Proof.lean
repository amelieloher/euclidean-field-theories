module

public import SigmaModel.Proofs.Exp.SquareTangent.Estimates
public import SigmaModel.Statements.Exp.Scales
public import SigmaModel.Proofs.Exp.CentreRows.Proof
import SigmaModel.Statements.Exp.Assembly

/-!
# SquareErrorTangent (L1342–L1345, L1363–L1374)

Combine the local graph-chart estimates with the regular scale bounds and the affine
row estimate of CentreRows.
-/

public section

namespace SigmaModel

open ExpSquareTangent

private theorem regular_small_u (X : StepData) (S : ℝ) (hS : 1 ≤ S)
    (h : X.IsLarge 2 S) : S * X.u ≤ 2 := by
  have hp : X.p ≤ X.big := by unfold StepData.big; linarith [Nat.cast_nonneg (α := ℝ) X.M]
  have hb : X.big ≤ X.big ^ 2 := by nlinarith [h.normal.big]
  have he : 0 ≤ X.eps := by unfold StepData.eps; positivity
  have hs : 0 ≤ S := by linarith
  calc
    _ ≤ S * (2 * (X.eps * X.p)) := mul_le_mul_of_nonneg_left h.window.2 hs
    _ = 2 * (S * X.p * X.eps) := by ring
    _ ≤ 2 * (S * X.big ^ 2 * X.eps) := by
      gcongr
      exact hp.trans hb
    _ ≤ _ := by linarith [h.small]

theorem SquareErrorTangent.proof_of (hS : LargeStep.Stmt) : SquareErrorTangent.Stmt := by
  intro n Cl hn hCl
  obtain ⟨m, L₀, P₀, hRows⟩ := CentreRows.proof n Cl hn hCl
  obtain ⟨P₁, hS⟩ := hS n 2 Cl hn
  refine ⟨max m 1, max L₀ 2, max P₀ P₁, fun L hL σ a => ?_⟩
  obtain ⟨W₀, hW₀, hRows⟩ := hRows L ((le_max_left _ _).trans hL) σ a
  refine ⟨W₀, hW₀, fun W hW => ?_⟩
  obtain ⟨K₀, hK₀, hRows⟩ := hRows W hW
  refine ⟨K₀, hK₀, fun Kc hKc => ?_⟩
  obtain ⟨K, hK, hRows⟩ := hRows Kc hKc
  let C := 2 * max 1 Cl.B
  let E := cubicConstant Kc C
  let F := coordinateConstant Kc C
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hkpos : 0 < Kc := by linarith
  have hE : 0 ≤ E := by unfold E cubicConstant; positivity
  have hF : 0 ≤ F := by unfold F coordinateConstant; positivity
  let N := E + 2 * (F + K) + 1
  have hN : 1 ≤ N := by dsimp [N]; linarith
  have hNK : K ≤ N := by dsimp [N]; linarith
  let S := max 32 (max (1000 * (5 * (L : ℝ) + 1)) (12 * Kc))
  have hS32 : (32 : ℝ) ≤ S := le_max_left _ _
  have hS₁ : 1 ≤ S := by linarith
  have hSL : 1000 * (5 * (L : ℝ) + 1) ≤ S := (le_max_left _ _).trans (le_max_right _ _)
  have hSK : 12 * Kc ≤ S := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨N, hN, fun P hP => ?_⟩
  obtain ⟨H₀, hRows⟩ := hRows P ((le_max_left _ _).trans hP)
  obtain ⟨H₁, hS⟩ := hS P ((le_max_right _ _).trans hP) L
    ((le_max_right _ _).trans hL) S hS₁
  refine ⟨max H₀ H₁, fun H hH k hk X₀ hdata => ?_⟩
  have hlarge := hS H ((le_max_right _ _).trans hH) σ a W Kc k hk X₀ hdata
  have hrow := hRows H ((le_max_left _ _).trans hH) k hk X₀ hdata
  intro 𝕜 _ G G' _ _ X r δ κ hX hregular
  subst X₀
  have hrow' := hrow 𝕜 G G' X r δ κ rfl (hregular.mono hNK)
  obtain ⟨ε, κ₀, cov, hgeom, hker, _⟩ := hdata.kernels
  have hg := hker.grid
  have havg := hker.step.2.2.1
  have hc : X.T.IsCoarse X.g X.T' := hregular.coarse
  have hside : (X.g.side : ℝ) ≤ 5 * (L : ℝ) := by
    rcases hdata.side with h | h <;> rw [h] <;> push_cast <;>
      linarith [Nat.cast_nonneg (α := ℝ) L]
  have hM : 1000 * ((X.g.side : ℝ) + 1) ≤ X.M := by
    linarith [hlarge.range.1]
  have hu := hlarge.ratioU.1
  have hu' : 0 ≤ X.u' := hu.le.trans hlarge.ratioU.2.1
  have hratio := hlarge.ratioU.2.2
  have hus := regular_small_u X.toStepData S hS₁ hlarge
  have hw : 16 * X.u ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right hS32 hu.le]
  have hu₁ : X.u ≤ 1 := by linarith
  have hcut : 3 * X.Kc * X.u ≤ 1 / 2 := by
    rw [hdata.scaleK]
    nlinarith [mul_le_mul_of_nonneg_right hSK hu.le]
  have hbig : 1 + (X.M : ℝ) ≤ X.big := by
    unfold StepData.big
    linarith [hlarge.one_le_p]
  have hbig₁ := hlarge.normal.big
  have hKc' : X.Kc = Kc := hdata.scaleK
  have hk' : 0 < X.Kc := by rw [hKc']; exact hkpos
  have hc0 : X.S.c₀ ≤ 1 := by
    rw [hgeom]
    exact hCl.c₀_lt.le
  intro s o
  refine ⟨hu.le, fun hB hgood hsmall hfixed h hh ho => ?_⟩
  have haff := ((hrow' s o).2 hB hgood h hh ho).1
  have hroot := roots_in_region X s o h hg.lawful hc ho hB hM
  classical
  have hh' : h ∈ (Finset.univ ×ˢ X.edges s.B).disjSum s.B := (Finset.mem_filter.mp hh).1
  have hsum : ∑ x ∈ X.sites s.B, |X.rowK h x| ≤ C :=
    row_abs_sum X hg hc havg hc0 hCl.c_pos.le hker.bounded hCl.B_pos.le
      s.B h hh' hroot (s.V o)
  have hdiff := error_bound X hg hc havg s o h C hC hh ho hB hgood hsmall hfixed
    hu hu' hratio hw hk' hcut hM hbig hsum
  have hD := affine_coordinate_bound X hg hc havg s o h C hh ho hgood hsmall hfixed
    hu hu' hratio hw hk' hM hsum _ haff
  rw [hKc'] at hdiff hD
  change JetAt 8 X.u' _ s.V (E * X.big * X.u ^ 3) at hdiff
  change JetAt 8 X.u' _ s.V (F * X.u + K * X.big ^ m * X.u) at hD
  have hpow : X.big ≤ X.big ^ max m 1 := by
    simpa only [pow_one] using pow_le_pow_right₀ hbig₁ (le_max_right m 1)
  refine ⟨jetMono hdiff (by
    have hEN : E ≤ N := by dsimp [N]; linarith
    gcongr), ?_⟩
  -- The direction scale is u', whereas the estimates are expressed in powers of u.
  have hs := jetAdd (jetAdd hdiff hD) hD
  have heq : ∀ V : Config G' n,
      tang (s.V o : Amb n) (X.phys s.B s.q V h -
        X.affineAt {s with V := V} (X.coord V s.q) h) +
        tang (s.V o : Amb n) (X.affineAt {s with V := V} (X.coord V s.q) h) +
        tang (s.V o : Amb n) (X.affineAt {s with V := V} (X.coord V s.q) h) =
      tang (s.V o : Amb n) (X.phys s.B s.q V h +
        X.affineAt {s with V := V} (X.coord V s.q) h) := by
    intro V
    have ht : ∀ x : Amb n, tang (s.V o : Amb n) x = ObsJets.tangentPart (s.V o) x :=
      fun x => by simp [ObsJets.tangentPart_apply, Bg.spinProj, SigmaModel.tang]
    simp only [ht, map_add, map_sub]
    abel
  have hs' := jetCongr (g := fun V => tang (s.V o : Amb n)
      (X.phys s.B s.q V h + X.affineAt {s with V := V} (X.coord V s.q) h))
    hs (fun j As => Filter.Eventually.of_forall fun z => heq (rotateSpins As z s.V))
  apply jetMono hs'
  have hpowm : X.big ^ m ≤ X.big ^ max m 1 := pow_le_pow_right₀ hbig₁ (le_max_left m 1)
  have hpow₁ : 1 ≤ X.big ^ max m 1 := one_le_pow₀ hbig₁
  have hu₃ : X.u ^ 3 ≤ X.u := by
    nlinarith [mul_le_mul_of_nonneg_right hu₁ hu.le, mul_le_mul_of_nonneg_right hu₁ (sq_nonneg X.u)]
  have hR' : E * X.big * X.u ^ 3 ≤ E * X.big ^ max m 1 * X.u := by gcongr
  have hD' : F * X.u + K * X.big ^ m * X.u ≤ (F + K) * X.big ^ max m 1 * X.u := by
    have h₁ : F * X.u ≤ F * X.big ^ max m 1 * X.u :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hF hpow₁) hu.le
    have h₂ : K * X.big ^ m * X.u ≤ K * X.big ^ max m 1 * X.u := by gcongr
    linarith
  dsimp [N]
  nlinarith only [hR', hD', show 0 ≤ X.big ^ max m 1 * X.u by positivity]

end SigmaModel

