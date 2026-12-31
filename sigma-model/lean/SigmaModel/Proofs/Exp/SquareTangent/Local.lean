module

public import SigmaModel.Proofs.Exp.SquareTangent.Rows
public import SigmaModel.Proofs.Exp.SquareTangent.Jets

/-!
# Local chart estimates for SquareErrorTangent (L1363–L1374)
-/

public section

namespace SigmaModel.ExpSquareTangent

open ObsJets
open scoped Topology

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')

/-- For the square error, the fixed-site cutoff is locally one on every nonzero readout. -/
theorem fixedCutoff_eventually (s : StepState n G G') (h : RowOf G ⊕ G')
    (hu : 0 < X.u) (hk : 0 < X.Kc)
    (hfix : ∀ x ∈ X.fixed s.B s.m, X.rowK h x ≠ 0 →
      X.turnSq s.V s.q x < (X.Kc * X.u) ^ 2)
    (m : ℕ) (A : Fin m → G' → Skew n) :
    ∀ᶠ z : Fin m → ℝ in nhds 0, ∀ x ∈ X.fixed s.B s.m,
      X.rowK h x * X.cutA (X.turnSq (rotateSpins A z s.V) s.q x) = X.rowK h x := by
  classical
  rw [Filter.eventually_all_finset]
  intro x hx
  by_cases hz : X.rowK h x = 0
  · exact Filter.Eventually.of_forall fun z => by simp [hz]
  have hcont : Continuous (fun z : Fin m → ℝ => X.turnSq (rotateSpins A z s.V) s.q x) :=
    (continuous_const.sub (spinRotation_smooth (V := s.V) A
      (X.T.blockOf X.g X.T' x)).continuous).norm.pow 2
  have hzero : X.turnSq (rotateSpins A 0 s.V) s.q x = X.turnSq s.V s.q x := by
    change ‖(s.q x : Amb n) - (rotateSpins A 0 s.V (X.T.blockOf X.g X.T' x) : Amb n)‖ ^ 2 = _
    rw [spinRotation_zero]
    rfl
  have hlt : ∀ᶠ z : Fin m → ℝ in nhds 0,
      X.turnSq (rotateSpins A z s.V) s.q x < (X.Kc * X.u) ^ 2 :=
    hcont.continuousAt.eventually_lt continuousAt_const (hzero ▸ hfix x hx hz)
  filter_upwards [hlt] with z hlt
  have hd : 0 < (2 * X.Kc * X.u) ^ 2 - (X.Kc * X.u) ^ 2 := by
    have h := mul_pos hk hu
    nlinarith [sq_pos_of_pos h]
  have hcut : X.cutA (X.turnSq (rotateSpins A z s.V) s.q x) = 1 := by
    unfold StepOn.cutA Bg.descendingCutoff
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hlt.le) hd.le), sub_zero]
  rw [hcut, mul_one]

/-- The full affine vector when all fixed-site cutoffs read one. -/
@[expose] noncomputable def uncutAffine (s : StepState n G G') (h : RowOf G ⊕ G')
    (V : Config G' n) : Amb n :=
  X.phys s.B (X.parent V) V h + regionRow X s.B h (X.coord V s.q)

theorem affine_eventually (s : StepState n G G') (h : RowOf G ⊕ G')
    (hu : 0 < X.u) (hk : 0 < X.Kc)
    (hfix : ∀ x ∈ X.fixed s.B s.m, X.rowK h x ≠ 0 →
      X.turnSq s.V s.q x < (X.Kc * X.u) ^ 2)
    (m : ℕ) (A : Fin m → G' → Skew n) :
    (fun z => uncutAffine X s h (rotateSpins A z s.V)) =ᶠ[nhds 0]
      (fun z => X.affineAt {s with V := rotateSpins A z s.V}
        (X.coord (rotateSpins A z s.V) s.q) h) := by
  classical
  filter_upwards [fixedCutoff_eventually X s h hu hk hfix m A] with z hz
  let V := rotateSpins A z s.V
  have hs : ∑ x ∈ X.fixed s.B s.m,
      (X.rowK h x * X.cutA (X.turnSq V s.q x)) • X.coord V s.q x =
      ∑ x ∈ X.fixed s.B s.m, X.rowK h x • X.coord V s.q x := by
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [hz x hx]
  have hpart := Finset.sum_filter_add_sum_filter_not (X.sites s.B)
    (fun x => X.Near s.m 3 (X.T.sitePlace x)) (fun x => X.rowK h x • X.coord V s.q x)
  change ∑ x ∈ X.fixed s.B s.m, X.rowK h x • X.coord V s.q x +
    ∑ x ∈ X.free s.B s.m, X.rowK h x • X.coord V s.q x = regionRow X s.B h (X.coord V s.q)
    at hpart
  change uncutAffine X s h V = X.affineAt {s with V := V} (X.coord V s.q) h
  unfold uncutAffine StepOn.affineAt StepOn.affine
  simp only at ⊢
  rw [hs, ← hpart]
  abel

theorem site_chord (s : StepState n G G') (o : G') (hu : 0 ≤ X.u) (hk : 0 ≤ X.Kc)
    (hsmall : X.IsSmall s (wide X.g X.T' X.M 1 {o}))
    (hfixed : ∀ x ∈ X.fixed s.B s.m, X.T.blockOf X.g X.T' x ∈ wide X.g X.T' X.M 1 {o} →
      X.turnSq s.V s.q x < (X.Kc * X.u) ^ 2)
    {x : G} (hx : x ∈ X.sites s.B)
    (hp : X.T.blockOf X.g X.T' x ∈ wide X.g X.T' X.M 1 {o}) :
    ‖(s.q x : Amb n) - X.parent s.V x‖ ≤ 3 * X.Kc * X.u := by
  classical
  by_cases hn : X.Near s.m 3 (X.T.sitePlace x)
  · have h := hfixed x (Finset.mem_filter.mpr ⟨hx, hn⟩) hp
    have h' := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hk hu)).mp h.le
    exact h'.trans (by nlinarith [mul_nonneg hk hu])
  · exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      (hsmall x (Finset.mem_filter.mpr ⟨hx, hn⟩) hp)

theorem uncut_error {A : ℕ → ℝ} (hg : X.g.IsRegular A) (hc : X.T.IsCoarse X.g X.T')
    (havg : X.O.avg = X.g.avg) (s : StepState n G G') (h : RowOf G ⊕ G')
    (hh : h ∈ (Finset.univ ×ˢ X.edges s.B).disjSum s.B)
    (hroot : ∀ i e, h = .inl (i, e) → ∀ f, X.ker.root e f ≠ 0 → f ∈ X.edges s.B)
    (e : Sph n) (V : Config G' n) :
    tang (e : Amb n) (X.phys s.B s.q V h - uncutAffine X s h V) =
      (∑ x ∈ X.sites s.B, X.rowK h x • tang (e : Amb n)
        ((s.q x : Amb n) - X.parent V x - X.coord V s.q x)) +
          tang (e : Amb n) (normalizationRest X s.q h) := by
  rw [uncutAffine, ← sub_sub, phys_difference X hg hc havg s.B s.q V h hh hroot]
  rw [add_sub_right_comm]
  have he : ∀ w : Amb n, tang (e : Amb n) w = tangentPart e w := fun w => by
    simp [tangentPart_apply, Bg.spinProj, SigmaModel.tang]
  simp only [he, map_add, map_sub, regionRow, map_sum, map_smul,
    ← Finset.sum_sub_distrib, ← smul_sub]

end SigmaModel.ExpSquareTangent
