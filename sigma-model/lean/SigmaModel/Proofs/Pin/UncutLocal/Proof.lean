module

public import SigmaModel.Proofs.Pin.UncutLocal.Alternating
public import SigmaModel.Proofs.Pin.UncutLocal.Translation
public import SigmaModel.Proofs.Pin.UncutLocal.Inverse
public import SigmaModel.Proofs.Pin.UncutLocal.Geometry
public import SigmaModel.Proofs.Pin.SourceModerate.Proof
public import SigmaModel.Proofs.Lift.Gaussian.Covariance

/-! PinUncutLocal, exact support, alternation and translated agreement of the uncut
pin tensor, L4517–L4522. -/

public section

namespace SigmaModel.PinUncutLocal

open LiftRange LiftUncut Bg

variable {n L : ℕ} [NeZero L] {D : LiftStepData n L} {J : ℕ}

local notation "s" => Real.log D.strength
local notation "r" => Real.log D.strength ^ 11
local notation "T" => auxFinePeriod D

structure Ready (D : LiftStepData n L) (J : ℕ) : Prop where
  localData : LocalData D
  radius : RadiusBudget D J
  jets : ∀ (e : Sph n) (V : Config (Coarse D) n), D.chart.IsCoherent e V →
    ∀ S i, HasPolynomialJets (fun z => D.pinChartSource V S z i)

namespace Ready

variable (h : Ready D J)

include h in
theorem diameter_zero (S : PinSource (Coarse D) n) (x y : LiftLabel (Fine D) n)
    (hd : s^13 < D.pinDiameter S x.1 y.1) (q : Config (Fine D) n)
    (e : Sph n) (V : Config (Coarse D) n) (hV : D.chart.IsCoherent e V) :
    D.pinUncutTensor J q V S x y = 0 := by
  by_cases hs : sourceSpan D S ≤ 2*r
  · have hS := source_patch h.localData r h.radius.column h.radius.r_nonneg S hs
    apply tensor_range h.localData hS J h.radius.cap_fits q V (h.jets e V hV S) x y
    by_contra! hh
    exact (not_lt_of_ge (h.radius.diameter_fits h.localData.geom S hs x.1 y.1 hh.1 hh.2)) hd
  · exact tensor_zero_of_source S
      (distant_source_zero h.localData r h.radius.column h.radius.r_nonneg S (lt_of_not_ge hs))
      J q V x y

include h in
theorem same_patch (S : PinSource (Coarse D) n) (x y : LiftLabel (Fine D) n)
    (q q' : Config (Fine D) n) (e e' : Sph n) (V V' : Config (Coarse D) n)
    (hV : D.chart.IsCoherent e V) (hV' : D.chart.IsCoherent e' V')
    (hq : ∀ u, (T).dist x.1 u ≤ s^13 → q u = q' u)
    (hW : ∀ Y, (liftAux L D.strength).liftParentDist D.grid 0 x.1 Y ≤ s^13 → V Y = V' Y) :
    D.pinUncutTensor J q V S x y = D.pinUncutTensor J q' V' S x y := by
  by_cases hs : sourceSpan D S ≤ 2*r
  · have hS := source_patch h.localData r h.radius.column h.radius.r_nonneg S hs
    have hf := h.jets e V hV S
    have hg := h.jets e' V' hV' S
    by_cases hx : 4*r < blockRadius D (sourceAnchor S) (D.chart.parent x.1)
    · rw [tensor_range h.localData hS J h.radius.cap_fits q V hf x y (Or.inl hx),
        tensor_range h.localData hS J h.radius.cap_fits q' V' hg x y (Or.inl hx)]
    · apply tensor_agree h.localData hS J h.radius.cap_fits q q' V V' hf hg _ _ x y
      · intro u hu
        apply hq
        exact h.radius.read_fine h.localData.geom (sourceAnchor S) x.1 u (le_of_not_gt hx) hu
      · intro Y hY
        apply hW
        exact h.radius.read_parent h.localData.geom (sourceAnchor S) Y x.1 (le_of_not_gt hx) hY
  · have hz := distant_source_zero h.localData r h.radius.column h.radius.r_nonneg S
      (lt_of_not_ge hs)
    rw [tensor_zero_of_source S hz J q V x y, tensor_zero_of_source S hz J q' V' x y]

end Ready

end SigmaModel.PinUncutLocal

namespace SigmaModel

open PinUncutLocal LiftRange LiftUncut Filter

theorem PinUncutLocal.proof : PinUncutLocal.Stmt := by
  classical
  intro n L _ hn hL φ A F σpoly Bpoly d c C hB hc hcC J J' Cjet
  by_cases hσ : ∀ p ∈ polyOrders, 0 < σpoly p.1 p.2
  · obtain ⟨_, hM⟩ := PinSourceModerate.proof n L hn hL φ A F σpoly Bpoly d c C hσ hB hc hcC 0
    obtain ⟨_, bM, _, hbM, hmoderate⟩ := hM J Cjet
    have ht : ∀ᶠ b : ℝ in atTop, bM ≤ b ∧ Real.exp 1 < b ∧ 1 ≤ b ∧ 4 ≤ Real.log b ∧
        (L : ℝ) ≤ Real.log b ∧ 4000 * ((J : ℝ) + 2) ≤ Real.log b ∧
        4000 * ((J' : ℝ) + 2) ≤ Real.log b ∧
        2 * spinNoise b * Real.log b ^ 60 < 1 / 2 := by
      filter_upwards [eventually_ge_atTop bM, eventually_gt_atTop (Real.exp 1),
        eventually_ge_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop (4 : ℝ),
        Real.tendsto_log_atTop.eventually_ge_atTop (L : ℝ),
        Real.tendsto_log_atTop.eventually_ge_atTop (4000 * ((J : ℝ) + 2)),
        Real.tendsto_log_atTop.eventually_ge_atTop (4000 * ((J' : ℝ) + 2)),
        LiftChartBounds.eventually_clip_small] with b h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
      exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩
    obtain ⟨b₀, hb₀⟩ := eventually_atTop.1 ht
    refine ⟨b₀, (hb₀ b₀ le_rfl).2.1, ?_⟩
    intro D hb hJ hupper hl hspec
    obtain ⟨hbM', _, hb₁, hs, hsL, hsJ, hsJ', hsmall⟩ := hb₀ D.strength hb
    have hlocal := hl
    obtain ⟨hgrid, hreg, hform, hcov, hcoef, _, hrem, _, _⟩ := hl
    have hcoarse := LiftGluingProof.aux_coarse D φ hgrid
    have hside : D.grid.side = L := by rw [hgrid]; rfl
    let geom : AuxGeometry D := ⟨hreg.lawful, hcoarse, hside, by linarith⟩
    have hpos (V : Config (Coarse D) n) : (cov D V).PosDef := by
      change (liftGaussianCov _ D.upper _).PosDef
      rw [hupper]
      exact (LiftGaussian.proof c C hc hcC (D.chart.precision V) _ (hspec V)).1
    let H : Ready D J' :=
      ⟨localData geom hn hreg hform hcoef hrem hb₁ hsmall hpos,
        radiusBudget hs (by rwa [hside]) (by rwa [hJ]) J' hsJ', ?_⟩
    · intro X s S
      refine ⟨fun _ q V _ => uncut_alternating D J' q V S, ?_⟩
      intro x y
      refine ⟨fun hd e q V hp => H.diameter_zero S x y hd q e V hp.1, ?_⟩
      intro Z e e' q q' V V' hp hp' a hq hV
      have htr := PinUncutLocal.uncut_translate D hreg hform hcov (by linarith) hcoarse
        Z q' V' S J' x y
      rw [← htr]
      symm
      apply H.same_patch S x y q (fun u => q' (u+a)) e e' V (fun Y => V' (Y+Z)) hp.1
      · intro Y
        exact hp'.1 (Y+Z)
      · intro u hu
        exact (hq u hu).symm
      · intro Y hY
        exact (hV Y hY).symm
    · intro e V hV S
      exact source_jets V S (by linarith) (fun i =>
        (hmoderate D hbM' hJ hupper hlocal hspec e V hV S i).1)
  · refine ⟨Real.exp 2, Real.exp_lt_exp.mpr (by norm_num), ?_⟩
    intro D _ _ _ hl
    exact False.elim (hσ (fun p hp => (hl.2.2.2.2.1 p hp).1))

end SigmaModel

