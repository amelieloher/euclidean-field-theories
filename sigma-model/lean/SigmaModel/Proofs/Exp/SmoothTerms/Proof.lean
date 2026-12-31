module

public import SigmaModel.Proofs.Exp.SmoothTerms.Site
public import SigmaModel.Proofs.Exp.SmoothTerms.Scales

/-! SmoothTerms (L1648–L1652): the incoming smooth errors have site bound
linear in their amplitude, with a power of the scale independent of the block side. -/

public section

namespace SigmaModel

open Classical ExpSmoothTerms

namespace ExpSmoothTerms

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')

private theorem majorant_nonneg {r : ℕ} (hn : 3 ≤ n) (hu : 0 < X.u)
    (N : G → Finset G → Finset (EdgeOf G) → ℝ)
    (hj : ∀ x Q E, X.T.JetLe r X.u x E (X.F x Q E) (N x Q E)) :
    ∀ x Q E, 0 ≤ N x Q E := by
  let e : Sph n := ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp⟩
  let q : Config G n := fun _ => e
  intro x Q E
  have hq : X.T.Short X.u E q := by
    intro f hf
    simp [Periods.diff, q, hu.le]
  exact (norm_nonneg _).trans ((hj x Q E).norm_le_of_short hu q hq)

private theorem kind_bound {C r : ℕ} {δ : ℝ}
    (B : ProjectedBounds X C r δ) (hu : 0 < X.u)
    (N : G → Finset G → Finset (EdgeOf G) → ℝ)
    (hN : ∀ x Q E, 0 ≤ N x Q E)
    (hj : ∀ x Q E, X.T.JetLe r X.u x E (X.F x Q E) (N x Q E)) :
    X.KindBound r .smooth (envelope X N) := by
  have hn := envelope_nonneg X N hN
  refine ⟨hn, ?_, ?_, ?_⟩
  · intro o P hw
    have he : (inputs X o P).Nonempty := by
      by_contra! hf
      exact hw (by simp [envelope, hf])
    obtain ⟨k, hk⟩ := he
    exact support_connected X B.smooth B.lawful B.coarse hk
  · intro s o P _ _ _
    exact value_bound X N hu hN hj s o P
  · intro s o P _ _ _ _
    exact jet_bound X s o P (hn o P) (value_bound X N hu hN hj s o P)

end ExpSmoothTerms

theorem SmoothTerms.proof : SmoothTerms.Stmt := by
  intro n Cl t hn _ ht
  obtain ⟨c, hc, hproj⟩ := LoadProjection.proof 86
  let C : ℕ := ⌈c⌉₊
  have hcC : c ≤ (C : ℝ) := Nat.le_ceil _
  let L₀ : ℕ := max 2 ⌈t * (C : ℝ) / 16⌉₊
  refine ⟨2, L₀, 0, fun L hL σ a => ?_⟩
  let K := max 1 (Real.exp (t * C) * ((6 * (C : ℝ) + 1)^2 * (20 * (L : ℝ) + 1)^2) *
    loadSeries)
  have hK : 1 ≤ K := le_max_left _ _
  refine ⟨1, le_rfl, fun W _ => ⟨1, le_rfl, fun Kc _ => ⟨K, hK, fun P _ => ?_⟩⟩⟩
  have hL2 : 2 ≤ L := (le_max_left _ _).trans hL
  have hγ := ExpReferenceWindows.gamma_nonneg hn (by omega : 1 ≤ L)
  refine ⟨max (Real.exp 4) (stiffGamma n L), fun H hH k hk X₀ hX => ?_⟩
  intro 𝕜 _ G G' _ _ X r δ κ hdata hreg
  subst X₀
  obtain ⟨hm', hm, hmm⟩ := stepM_bounds hγ hk hH
  obtain ⟨hp, hu⟩ := stepP_stepU_pos (k := k) (P := P) hγ
    ((le_max_left _ _).trans hH)
  have hu' : 0 < X.u := hX.scaleU.1 ▸ hu
  have hp' : 0 < X.p := hX.scaleP ▸ hp
  have hg : X.g.IsLawful := by
    obtain ⟨ε, κ', D, _, hO, _⟩ := hX.kernels
    exact hO.grid.lawful
  have hside' : L ≤ X.g.side := by
    rcases hX.side with he | he <;> omega
  have hside : X.g.side ≤ 5 * L := by
    rcases hX.side with he | he <;> omega
  have htC : t * C ≤ 16 * X.g.side := by
    have hceil := (Nat.le_ceil (t * (C : ℝ) / 16)).trans
      (Nat.cast_le.mpr ((le_max_right _ _).trans hL))
    have hle : (L : ℝ) ≤ X.g.side := by exact_mod_cast hside'
    linarith
  have hM' : 1 ≤ X.M' := by simpa only [hX.scaleM.2] using hm'
  have hMM : X.M ≤ 2 * X.M' := by simpa only [hX.scaleM.1, hX.scaleM.2] using hmm
  have hmono : X.M' ≤ X.M := by simpa only [hX.scaleM.1, hX.scaleM.2] using hm
  have hM : 1 ≤ X.M := hM'.trans hmono
  have hbig : (X.M' : ℝ) ≤ X.big := by
    have hmReal : (X.M' : ℝ) ≤ X.M := by exact_mod_cast hmono
    unfold StepData.big
    linarith
  have B : ProjectedBounds X C r δ := by
    refine ⟨hg, hreg.coarse, hreg.smooth, hM', fun Q => ?_⟩
    refine (hproj X.g G G' X.T X.T' X.M X.M' Q
      (wide X.g X.T' X.M 20 (blocksOf X.g X.T X.T' Q))
      hg hreg.coarse hM hM' hMM (fun y hy => near_projected X hg hM' hMM hy)).trans ?_
    exact mul_le_mul_of_nonneg_right hcC (by positivity)
  obtain ⟨N, hj, hb⟩ := hreg.smooth.bound
  have hN := majorant_nonneg X hn hu' N hj
  refine ⟨envelope X N, kind_bound X B hu' N hN hj, ?_⟩
  have hsite := site_bound X B ht htC hside hreg.small.1 N hN hb
  intro y Y hy
  refine (hsite y Y hy).trans ?_
  have hKb : Real.exp (t * C) * ((6 * (C : ℝ) + 1)^2 * (20 * (L : ℝ) + 1)^2) *
      loadSeries ≤ K := le_max_right _ _
  calc
    _ = (Real.exp (t * C) * ((6 * (C : ℝ) + 1)^2 * (20 * (L : ℝ) + 1)^2) *
        loadSeries) * (X.M' : ℝ)^2 * δ := by ring
    _ ≤ K * X.big^2 * δ := by
      gcongr
      exact hreg.small.1

end SigmaModel
