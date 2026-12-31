module

public import SigmaModel.Proofs.Stiff.WallLimit.Smooth
public import SigmaModel.Statements.Stiff.Inverse
public import SigmaModel.Proofs.Bg.Gauss.Param.ParamSmooth

/-!
# ConditionalWallLimit (P2:L2516–2517, proof P2:L2564)

`theorem ConditionalWallLimit.proof : ConditionalWallLimit.Stmt`. The approximating integrals
and their limit are one Gaussian integral in the tangent coordinates with different site
factors. All derivatives through order eight pass to the limit by domination, and the limit is
the regular integral after the change to product sphere measure. The Gaussian majorant comes
from the unbounded slope of the wall. The convexity hypothesis is used only through the
smoothness of the potential, which keeps the block means away from zero.
-/

public section

open MeasureTheory Set Filter SigmaModel.Compact SigmaModel.Stiff SigmaModel.CompactLocalCentres
  SigmaModel.LiftFlatScore
open scoped Topology Matrix

namespace SigmaModel.ConditionalWallLimit

noncomputable section

variable {d : ℕ} {g : Grid}

/-- The Gaussian weight in all coordinates is integrable. -/
theorem integrable_exp_neg_coordSq {X : Type} [Fintype X] :
    Integrable (fun z : EuclidCoords X d => Real.exp (-coordSq z)) := by
  have h := Integrable.fintype_prod (ι := X × Fin d) (μ := fun _ => (volume : Measure ℝ))
    (f := fun _ t => Real.exp (-t^2)) fun _ => by
      simpa using integrable_exp_neg_mul_sq (b := 1) one_pos
  refine h.congr (Eventually.of_forall fun z => ?_)
  change ∏ p : X × Fin d, Real.exp (-z p ^ 2) = Real.exp (-coordSq z)
  rw [← Real.exp_sum, Fintype.sum_prod_type, coordSq, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Real.norm_eq_abs, sq_abs]
  rfl

/-- The inverse square roots of the area densities as one exponential. -/
theorem prod_inv_sqrt {X : Type*} [Fintype X] (a : X → ℝ) (ha : ∀ x, 0 < a x) :
    ∏ x, (Real.sqrt (a x))⁻¹ = Real.exp (-(∑ x, Real.log (a x))/2) := by
  rw [← Finset.sum_neg_distrib, Finset.sum_div, Real.exp_sum]
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [neg_div, Real.exp_neg, ← Real.log_sqrt (ha x).le,
    Real.exp_log (Real.sqrt_pos.2 (ha x))]

/-- The normalized coarse field. -/
@[expose] def nrm {Y : Type*} (w : Y → Amb (d+1)) : Y → Amb (d+1) := fun y => hat (w y)

namespace Setup

variable (S : Setup g d)

theorem nrm_w0 : nrm S.w0 = S.w0 := funext fun Y => hat_coe (S.V Y)

theorem pred_eq_tanF (V' : Config g.Y (d+1)) (x : g.X) :
    S.D.pred V' x = S.tanF (fun Y => (V' Y : Amb (d+1))) x := by
  have h : S.preF (fun Y => (V' Y : Amb (d+1))) x =
      g.predict S.D.φ S.D.incoming.K V' x := by
    unfold preF Grid.predict
    simp only [hat_coe]
  rw [tanF, h]
  rfl

/-- The rotated frame as a family of isometries. -/
theorem exists_frame {w : g.Y → Amb (d+1)} {u : EuclidCoords g.X d} (h : S.Good w u) :
    ∃ e : g.X → Amb d →ₗᵢ[ℝ] Amb (d+1), (∀ x, ‖S.tanF w x‖ = 1) ∧
      (∀ x a, e x a = S.frm w x a) ∧ ∀ x a, inner ℝ (S.tanF w x) (e x a) = 0 := by
  have hT : ∀ x, ‖S.tanF w x‖ = 1 := fun x => by
    rw [tanF, hat, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (h.pre x))]
  choose e he htan using fun x => transport_frame (S.eiso x) (S.norm_pred x) (hT x)
    (h.anti x) (S.pred_tangent x)
  refine ⟨e, hT, fun x a => ?_, htan⟩
  rw [he, frm, S.E_eq]

theorem norm_spin {w : g.Y → Amb (d+1)} {u : EuclidCoords g.X d} (h : S.Good w u)
    (x : g.X) : ‖S.spin w u x‖ = 1 := by
  obtain ⟨e, hT, he, htan⟩ := S.exists_frame h
  have h1 : S.spin w u x = spinAt (S.tanF w x) (e x) (euclidSite u x) := by
    have h2 : S.frm w x = e x := funext fun a => (he x a).symm
    rw [spin, h2]
  rw [h1]
  exact norm_spinAt _ (hT x) (htan x) (h.ulin x).le

/-! ## The approximating integrand -/

theorem lhs_eq (F : Config g.X (d+1) → ℝ) (m : ℕ) (V' : Config g.Y (d+1))
    (hn : S.Near (fun Y => (V' Y : Amb (d+1)))) (z : EuclidCoords g.X d) :
    normalizedExtension F (S.D.q V' (S.D.localFrame S.V S.E V') z) *
        Real.exp (-S.D.b * S.D.family S.V S.E (some m) V' z) =
      S.integrand F (wallExp S.D.tests S.D.wallCut m) (fun Y => (V' Y : Amb (d+1))) z := by
  obtain ⟨w, hwd⟩ : ∃ w : g.Y → Amb (d+1), w = fun Y => (V' Y : Amb (d+1)) := ⟨_, rfl⟩
  rw [← hwd] at hn ⊢
  have hg : S.Good w (S.cut z) := hn _ (S.cut_mem z)
  have htan : ∀ x, S.D.pred V' x = S.tanF w x := fun x => by rw [hwd, S.pred_eq_tanF]
  have hE : S.D.localFrame S.V S.E V' = S.frm w := by
    funext x a
    rw [ConditionalData.localFrame, frm, htan]
  have hq : S.D.q V' (S.frm w) z = S.spin w (S.cut z) := by
    funext x
    rw [ConditionalData.q, spin, htan, S.site_cut]
  have hcc : ∀ x, S.D.centreCoord V' (S.frm w) x = S.cco w x := by
    intro x
    have h : S.cenF w x = (S.D.centres V' x : Amb (d+1)) := by
      rw [cenF, hwd]
      exact normalizedExtension_coe _ _
    rw [cco, h]
    rfl
  obtain ⟨q, hqc⟩ : ∃ q : Config g.X (d+1),
      (fun x => (q x : Amb (d+1))) = S.spin w (S.cut z) :=
    ⟨unitCfg _ (S.norm_spin hg), rfl⟩
  have hW : normalizedExtension (fun q => S.D.incoming.U q + g.Wzero S.D.φ q V')
      (S.spin w (S.cut z)) =
      normalizedExtension S.D.incoming.U (S.spin w (S.cut z)) + S.costf w (S.cut z) := by
    rw [← hqc, normalizedExtension_coe, normalizedExtension_coe]
    congr 1
    unfold Grid.Wzero Grid.noiseChord costf
    refine Finset.sum_congr rfl fun Y _ => ?_
    have h1 : hat (w Y) = (V' Y : Amb (d+1)) := by
      rw [hwd]
      exact hat_coe (V' Y)
    have h2 : g.mean S.D.φ q Y = S.meanF w (S.cut z) Y :=
      Finset.sum_congr rfl fun x _ => by rw [← hqc]
    rw [h1, h2]
  have hZ : normalizedExtension (fun q => S.D.Z (q, V')) (S.spin w (S.cut z)) =
      S.Zl (Sum.elim (S.spin w (S.cut z)) w) := by
    rw [← hqc, normalizedExtension_coe, hwd]
    exact (S.Zl_coe q V').symm
  have hZpos : 0 < S.Zl (Sum.elim (S.spin w (S.cut z)) w) :=
    S.Zl_pos hg.chartq (S.dom4 hg.dom)
  have hu : (fun x => cutCoord S.D.trunc S.D.tests.τ (euclidSite z x)) =
      fun x => euclidSite (S.cut z) x := funext fun x => (S.site_cut z x).symm
  have hlog : ∑ x, Real.log (1 - ‖cutCoord S.D.trunc S.D.tests.τ (euclidSite z x)‖^2) =
      ∑ x, Real.log (1 - ‖euclidSite (S.cut z) x‖^2) :=
    Finset.sum_congr rfl fun x _ => by rw [S.site_cut]
  have hq1 : S.D.quad (S.frm w) (euclidSite z) = S.quadf w z := rfl
  have hq2 : S.D.quad (S.frm w) (fun x => euclidSite (S.cut z) x) = S.quadf w (S.cut z) := rfl
  have hfam : S.D.family S.V S.E (some m) V' z =
      normalizedExtension S.D.incoming.U (S.spin w (S.cut z)) + S.costf w (S.cut z) +
        S.quadf w z - S.quadf w (S.cut z) +
        (∑ x, Real.log (1 - ‖euclidSite (S.cut z) x‖^2)) / (2 * S.D.b) +
        (-Real.log (S.Zl (Sum.elim (S.spin w (S.cut z)) w)) / S.D.b +
          ∑ x, (penExtension S.D.tests S.D.penCut (S.sx w z x) +
            wallApprox S.D.tests S.D.wallCut m (S.sx w z x) / S.D.b)) := by
    change S.D.W V' (S.D.localFrame S.V S.E V') z +
      S.D.J V' (S.D.localFrame S.V S.E V') m z = _
    rw [hE]
    unfold ConditionalData.W ConditionalData.J
    simp only [hq, hW, hZ, hq1, hlog, hcc]
    rw [hu, hq2]
    rfl
  rw [hfam, hE, hq]
  unfold integrand pre Pf wallExp
  rw [← Real.exp_sum]
  obtain ⟨L, hL⟩ : ∃ L, Real.log (S.Zl (Sum.elim (S.spin w (S.cut z)) w)) = L := ⟨_, rfl⟩
  have hZL : S.Zl (Sum.elim (S.spin w (S.cut z)) w) = Real.exp L := by
    rw [← hL, Real.exp_log hZpos]
  rw [hL, hZL]
  simp only [mul_assoc]
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 2
  rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_neg_distrib]
  have hb := S.b_pos.ne'
  field_simp
  ring

/-! ## The limit integrand -/

theorem integrand_wallLim (F : Config g.X (d+1) → ℝ) (V' : Config g.Y (d+1))
    (hn : S.Near (fun Y => (V' Y : Amb (d+1))))
    (e : g.X → Amb d →ₗᵢ[ℝ] Amb (d+1))
    (hT : ∀ x, ‖S.tanF (fun Y => (V' Y : Amb (d+1))) x‖ = 1)
    (he : ∀ x a, e x a = S.frm (fun Y => (V' Y : Amb (d+1))) x a)
    (htan : ∀ x a, inner ℝ (S.tanF (fun Y => (V' Y : Amb (d+1))) x) (e x a) = 0)
    (z : EuclidCoords g.X d) :
    S.integrand F (wallLim S.D.tests) (fun Y => (V' Y : Amb (d+1))) z =
      (univ.pi fun _ : g.X => Metric.ball (0 : Amb d) 1).indicator
        (fun s => normalizedExtension
            (fun q => F q * g.regularIntegrand S.D.φ S.D.tests S.D.b S.D.incoming.U
              S.D.centres S.D.Z q V')
            (fun x => spinAt (S.tanF (fun Y => (V' Y : Amb (d+1))) x) (e x) (s x)) *
          ∏ x, (Real.sqrt (1 - ‖s x‖^2))⁻¹) (fun x => euclidSite z x) := by
  obtain ⟨w, hwd⟩ : ∃ w : g.Y → Amb (d+1), w = fun Y => (V' Y : Amb (d+1)) := ⟨_, rfl⟩
  rw [← hwd] at hn hT he htan ⊢
  have hτ := S.tau_pos
  have hτ1 := S.tau_lt
  have hg0 := Near.good S hn
  have hfrm : ∀ x, S.frm w x = e x := fun x => funext fun a => (he x a).symm
  have hcen : ∀ x, S.cenF w x = (S.D.centres V' x : Amb (d+1)) := by
    intro x
    rw [cenF, hwd]
    exact normalizedExtension_coe _ _
  have hclose : ∀ x, ‖(S.D.centres V' x : Amb (d+1)) - S.tanF w x‖ + 2 * S.D.tests.σ <
      S.D.tests.τ/32 := fun x => hcen x ▸ hg0.close x
  have hcap : ∀ x, ∃ C : CapData d, C.T = S.tanF w x ∧ C.e = e x ∧
      C.t = S.D.tests.τ/32 ∧ C.σ = S.D.tests.σ ∧ C.c = (S.D.centres V' x : Amb (d+1)) ∧
      S.cco w x = frameCoord C.e C.c := by
    intro x
    refine ⟨⟨S.tanF w x, e x, S.D.centres V' x, S.D.tests.τ/32, S.D.tests.σ, hT x,
      by simp, htan x, S.sigma_pos, hclose x, by linarith⟩, rfl, rfl, rfl, rfl, rfl, ?_⟩
    rw [cco, hfrm, hcen]
  have hspin : ∀ x, S.spin w z x = spinAt (S.tanF w x) (e x) (euclidSite z x) := fun x => by
    rw [spin, hfrm]
  have hxi : ∀ r, wallLim S.D.tests (r^2/2) = S.D.tests.ξ r := fun _ => rfl
  by_cases h : ∀ x, ‖euclidSite z x‖ ≤ S.D.tests.τ/32
  · have hz1 : ∀ x, ‖euclidSite z x‖ < 1 := fun x => (h x).trans_lt (by linarith)
    have hmem : (fun x => euclidSite z x) ∈
        univ.pi fun _ : g.X => Metric.ball (0 : Amb d) 1 := fun x _ => by
      simpa using hz1 x
    have hcut : S.cut z = z := S.cut_eq_self h
    have hg : S.Good w z := hcut ▸ hn _ (S.cut_mem z)
    obtain ⟨q, hqc⟩ : ∃ q : Config g.X (d+1), (fun x => (q x : Amb (d+1))) = S.spin w z :=
      ⟨unitCfg _ (S.norm_spin hg), rfl⟩
    have hfun : (fun x => spinAt (S.tanF w x) (e x) (euclidSite z x)) =
        fun x => (q x : Amb (d+1)) := by
      rw [hqc]
      exact funext fun x => (hspin x).symm
    have hs : ∀ x, S.sx w z x = (residualChord q (S.D.centres V') x)^2/2 := by
      intro x
      obtain ⟨C, hCT, hCe, _, _, hCc, hcco⟩ := hcap x
      have h4 : ‖euclidSite z x‖ ≤ 1/4 := (h x).trans (by linarith)
      have hsp : spinAt C.T C.e (euclidSite z x) = (q x : Amb (d+1)) := by
        rw [hCT, hCe]
        exact congrFun hfun x
      rw [sx, hcco, C.radialChord_eq _ h4, hsp, hCc]
      rfl
    have hval : (fun q => F q * g.regularIntegrand S.D.φ S.D.tests S.D.b S.D.incoming.U
        S.D.centres S.D.Z q V') q = F q * g.regularIntegrand S.D.φ S.D.tests S.D.b
          S.D.incoming.U S.D.centres S.D.Z q V' := rfl
    rw [indicator_of_mem hmem, hfun, normalizedExtension_coe]
    have hprod : ∏ x, wallLim S.D.tests (S.sx w z x) =
        ∏ x, S.D.tests.ξ (residualChord q (S.D.centres V') x) :=
      Finset.prod_congr rfl fun x _ => by rw [hs, hxi]
    unfold integrand Compact.Grid.regularIntegrand
    rw [hprod]
    by_cases hall : ∀ x, S.sx w z x < 2 * S.D.tests.σ^2
    · have hpen : ∑ x, penExtension S.D.tests S.D.penCut (S.sx w z x) =
          S.D.tests.Dres q (S.D.centres V') := by
        rw [Tests.Dres, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [penExtension_eq_penFun S.kd_pos S.D.penCut (S.sx_nonneg hg z x) (hall x).le, hs]
        congr 2
        rw [mul_div_cancel₀ _ (two_ne_zero' ℝ)]
        exact Real.sqrt_sq (norm_nonneg _)
      have hU : normalizedExtension S.D.incoming.U (S.spin w z) = S.D.incoming.U q := by
        rw [← hqc, normalizedExtension_coe]
      have hcost : S.costf w z = g.Wzero S.D.φ q V' := by
        unfold Grid.Wzero Grid.noiseChord costf
        refine Finset.sum_congr rfl fun Y _ => ?_
        have h1 : hat (w Y) = (V' Y : Amb (d+1)) := by
          rw [hwd]
          exact hat_coe (V' Y)
        have h2 : g.mean S.D.φ q Y = S.meanF w z Y :=
          Finset.sum_congr rfl fun x _ => by rw [← hqc]
        rw [h1, h2]
      have hZ : S.Zl (Sum.elim (S.spin w z) w) = S.D.Z (q, V') := by
        rw [← hqc, hwd]
        exact S.Zl_coe q V'
      have hF' : normalizedExtension F (S.spin w z) = F q := by
        rw [← hqc, normalizedExtension_coe]
      have hsq : ∏ x, (Real.sqrt (1 - ‖euclidSite z x‖^2))⁻¹ =
          Real.exp (-(∑ x, Real.log (1 - ‖euclidSite z x‖^2))/2) :=
        prod_inv_sqrt _ fun x => by
          have := pow_lt_one₀ (norm_nonneg _) (hz1 x) two_ne_zero
          linarith
      unfold pre Pf
      rw [hcut, hpen, hU, hcost, hZ, hF', hsq]
      have hexp : Real.exp (-S.D.b * (S.D.incoming.U q + g.Wzero S.D.φ q V' - S.quadf w z) -
            (∑ x, Real.log (1 - ‖euclidSite z x‖^2))/2) *
          Real.exp (-S.D.b * S.quadf w z - S.D.b * S.D.tests.Dres q (S.D.centres V')) =
          Real.exp (-S.D.b * (S.D.incoming.U q + g.Wzero S.D.φ q V' +
              S.D.tests.Dres q (S.D.centres V'))) *
            Real.exp (-(∑ x, Real.log (1 - ‖euclidSite z x‖^2))/2) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      linear_combination (F q * S.D.Z (q, V') *
        ∏ x, S.D.tests.ξ (residualChord q (S.D.centres V') x)) * hexp
    · obtain ⟨x, hx⟩ := not_forall.1 hall
      have h0 : ∏ x, S.D.tests.ξ (residualChord q (S.D.centres V') x) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ x) ?_
        rw [← hxi, ← hs, wallLim, ite_eq_right hx]
      rw [h0]
      ring
  · obtain ⟨x, hx⟩ := not_forall.1 h
    rw [not_le] at hx
    have hfar : 2 * S.D.tests.σ^2 < S.sx w z x := by
      obtain ⟨C, _, _, hCt, hCσ, _, hcco⟩ := hcap x
      rw [sx, hcco, ← hCσ]
      exact C.radialChord_far _ (lt_of_lt_of_le two_pos S.two_le) (hCt.le.trans hx.le)
    have h0 : ∏ x, wallLim S.D.tests (S.sx w z x) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ x) ?_
      rw [wallLim, ite_eq_right hfar.not_gt]
    rw [integrand, h0, mul_zero]
    symm
    refine indicator_apply_eq_zero.2 fun hmem => ?_
    have hz1 : ∀ x, ‖euclidSite z x‖ < 1 := fun y => by
      simpa using hmem y (mem_univ y)
    have hn1 : ∀ y, ‖spinAt (S.tanF w y) (e y) (euclidSite z y)‖ = 1 := fun y =>
      norm_spinAt _ (hT y) (htan y) (hz1 y).le
    obtain ⟨q, hqc⟩ : ∃ q : Config g.X (d+1), (fun x => (q x : Amb (d+1))) =
        fun x => spinAt (S.tanF w x) (e x) (euclidSite z x) := ⟨unitCfg _ hn1, rfl⟩
    have hres : 2 * S.D.tests.σ < residualChord q (S.D.centres V') x := by
      have h1 : (q x : Amb (d+1)) = spinAt (S.tanF w x) (e x) (euclidSite z x) :=
        congrFun hqc x
      have h2 := norm_le_spinAt_sub (e x) (htan x) (euclidSite z x)
      have h3 := norm_sub_le_norm_sub_add_norm_sub (q x : Amb (d+1))
        (S.D.centres V' x : Amb (d+1)) (S.tanF w x)
      rw [← h1] at h2
      unfold residualChord
      linarith [hclose x]
    have hxi0 : S.D.tests.ξ (residualChord q (S.D.centres V') x) = 0 := by
      have h1 := pow_lt_pow_left₀ hres (by linarith [S.sigma_pos]) two_ne_zero
      have h2 : ¬ (residualChord q (S.D.centres V') x)^2/2 < 2 * S.D.tests.σ^2 := by
        rw [not_lt]
        nlinarith
      rw [Tests.ξ, ite_eq_right h2]
    have hR : g.regularIntegrand S.D.φ S.D.tests S.D.b S.D.incoming.U S.D.centres S.D.Z
        q V' = 0 := by
      unfold Compact.Grid.regularIntegrand
      exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ x) hxi0)
    rw [← hqc, normalizedExtension_coe, hR, mul_zero, zero_mul]

/-- The integral of the limit integrand is the regular integral. -/
theorem integral_wallLim (F : Config g.X (d+1) → ℝ) (V' : Config g.Y (d+1))
    (hn : S.Near (fun Y => (V' Y : Amb (d+1)))) (hV : V' ∈ chart (2 * S.D.tests.τ)) :
    ∫ z, S.integrand F (wallLim S.D.tests) (fun Y => (V' Y : Amb (d+1))) z =
      (((volume : Measure (Amb (d+1))).toSphere univ).toReal) ^ Fintype.card g.X *
        ∫ q in chart S.D.tests.τ, F q * g.regularIntegrand S.D.φ S.D.tests S.D.b
          S.D.incoming.U S.D.centres S.D.Z q V' ∂productUnif g.X (d+1) := by
  have hg0 := Near.good S hn
  obtain ⟨e, hT, he, htan⟩ := S.exists_frame hg0
  have hτ := S.tau_pos
  have hτ1 := S.tau_lt
  have hsupp : ∀ q : Config g.X (d+1),
      F q * g.regularIntegrand S.D.φ S.D.tests S.D.b S.D.incoming.U S.D.centres S.D.Z q V'
        ≠ 0 →
      (∀ x, 0 < inner ℝ (S.tanF (fun Y => (V' Y : Amb (d+1))) x) (q x : Amb (d+1))) ∧
        q ∈ chart S.D.tests.τ := by
    intro q hq
    have hres : ∀ x, residualChord q (S.D.centres V') x < 2 * S.D.tests.σ := by
      intro x
      by_contra hx
      rw [not_lt] at hx
      have h2 : ¬ (residualChord q (S.D.centres V') x)^2/2 < 2 * S.D.tests.σ^2 := by
        have h1 := pow_le_pow_left₀ (by linarith [S.sigma_pos]) hx 2
        rw [not_lt]
        nlinarith
      have h3 : S.D.tests.ξ (residualChord q (S.D.centres V') x) = 0 := by
        rw [Tests.ξ, ite_eq_right h2]
      refine hq (mul_eq_zero_of_right _ ?_)
      unfold Compact.Grid.regularIntegrand
      exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ x) h3)
    refine ⟨fun x => ?_, ?_⟩
    · have hcen : S.cenF (fun Y => (V' Y : Amb (d+1))) x =
          (S.D.centres V' x : Amb (d+1)) := normalizedExtension_coe _ _
      have h1 := hg0.close x
      rw [hcen] at h1
      have h2 := norm_sub_le_norm_sub_add_norm_sub (q x : Amb (d+1))
        (S.D.centres V' x : Amb (d+1)) (S.tanF (fun Y => (V' Y : Amb (d+1))) x)
      have h3 : ‖(q x : Amb (d+1)) - S.tanF (fun Y => (V' Y : Amb (d+1))) x‖ < 1 := by
        have h4 := hres x
        unfold residualChord at h4
        linarith
      have h5 := pow_lt_one₀ (norm_nonneg _) h3 two_ne_zero
      have hq1 : ‖(q x : Amb (d+1))‖ = 1 := by simp
      rw [norm_sub_sq_real, hq1, hT x, real_inner_comm] at h5
      linarith
    · exact chart_mono (by linarith) (S.centres_chart V' hV q fun x => (hres x).le)
  simp only [S.integrand_wallLim F V' hn e hT he htan]
  rw [integral_tangent_coords (fun x => S.tanF (fun Y => (V' Y : Amb (d+1))) x) e hT htan _
    fun q hq => (hsupp q hq).1]
  congr 1
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq => ?_).symm
  by_contra h
  exact hq (hsupp q h).2

/-! ## Measurability -/

theorem measurable_integrand (F : Config g.X (d+1) → ℝ)
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension F) (ambientChart univ))
    {e : ℝ → ℝ} (he : Measurable e) {w : g.Y → Amb (d+1)} (hn : S.Near w) :
    Measurable fun z : EuclidCoords g.X d => S.integrand F e w z := by
  have hsx : ∀ x, Continuous fun z : EuclidCoords g.X d => S.sx w z x := fun x =>
    S.continuous_radial_site (S.cco w x) x
  have hP : Continuous fun z : EuclidCoords g.X d => S.Pf F w (S.cut z) :=
    continuous_iff_continuousAt.2 fun z =>
      ((S.contDiffAt_Pf F hF (hn _ (S.cut_mem z))).continuousAt.tendsto.comp
        ((continuous_const.prodMk S.continuous_cut).tendsto z) :)
  have hfr : ∀ x, Continuous fun z : EuclidCoords g.X d => S.frm w x (euclidSite z x) := by
    intro x
    have h : (fun z : EuclidCoords g.X d => S.frm w x (euclidSite z x)) =
        fun z => ∑ a, z (x, a) • S.frm w x (EuclideanSpace.single a 1) :=
      funext fun z => S.frm_sum _ _ _
    rw [h]
    exact continuous_finsetSum _ fun a _ => (continuous_apply (x, a)).smul continuous_const
  have hQ : Continuous fun z : EuclidCoords g.X d => S.quadf w z :=
    (continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ =>
      continuous_const.mul ((hfr x).inner (hfr y))).div_const 2
  have hpen : Continuous fun z : EuclidCoords g.X d =>
      ∑ x, penExtension S.D.tests S.D.penCut (S.sx w z x) :=
    continuous_finsetSum _ fun x _ =>
      (penExtension_contDiff S.kd_pos S.D.penCut).continuous.comp (hsx x)
  have hpre : Continuous fun z : EuclidCoords g.X d => S.pre F w z :=
    hP.mul (Real.continuous_exp.comp
      ((continuous_const.mul hQ).sub (continuous_const.mul hpen)))
  exact hpre.measurable.mul
    (Finset.measurable_prod _ fun x _ => he.comp (hsx x).measurable)

/-! ## Passage to the limit -/

theorem tendsto_jet (F : Config g.X (d+1) → ℝ)
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension F) (ambientChart univ))
    (k : ℕ) (hk : k ≤ 8) (I : Fin k → g.Y) (v : Fin k → Amb (d+1)) :
    Tendsto (fun m : ℕ => jet (fun V' =>
        ∫ z, normalizedExtension F (S.D.q V' (S.D.localFrame S.V S.E V') z) *
          Real.exp (-S.D.b * S.D.family S.V S.E (some m) V' z)) S.V I v)
      atTop (𝓝 ((((volume : Measure (Amb (d+1))).toSphere univ).toReal) ^ Fintype.card g.X *
        jet (fun V' => ∫ q in chart S.D.tests.τ, F q * g.regularIntegrand S.D.φ S.D.tests
          S.D.b S.D.incoming.U S.D.centres S.D.Z q V' ∂productUnif g.X (d+1)) S.V I v)) := by
  obtain ⟨A0, hA0⟩ : ∃ a : ℝ, a = (((volume : Measure (Amb (d+1))).toSphere univ).toReal) ^
      Fintype.card g.X := ⟨_, rfl⟩
  rw [← hA0]
  have hA0ne : A0 ≠ 0 := by
    rw [hA0]
    exact pow_ne_zero _ (ENNReal.toReal_ne_zero.2
      ⟨sphere_measure_ne_zero (Nat.succ_pos d), measure_ne_top _ _⟩)
  obtain ⟨ρ, hρ, hnear⟩ := S.exists_ball
  obtain ⟨K, hKd⟩ : ∃ K, K = Metric.closedBall S.w0 ρ := ⟨_, rfl⟩
  have hK : IsCompact K := hKd ▸ isCompact_closedBall _ _
  have hn : ∀ w ∈ K, S.Near w := hKd ▸ hnear
  have hnz : ∀ Y, S.w0 Y ≠ 0 := fun Y => spin_ne_zero (S.V Y)
  have hnrm : ∀ w : g.Y → Amb (d+1), (∀ Y, w Y ≠ 0) → ContDiffAt ℝ (8 : ℕ) nrm w :=
    fun w h => contDiffAt_pi.2 fun Y =>
      contDiffAt_hat (contDiffAt_apply ℝ (Amb (d+1)) Y w) (h Y)
  have hev : ∀ᶠ w in 𝓝 S.w0, (∀ Y, w Y ≠ 0) ∧ nrm w ∈ K := by
    refine (eventually_all.2 fun Y =>
      (continuous_apply Y).continuousAt.eventually_ne (hnz Y)).and ?_
    refine (hnrm _ hnz).continuousAt.eventually_mem ?_
    rw [S.nrm_w0, hKd]
    exact Metric.closedBall_mem_nhds _ hρ
  obtain ⟨ρ', hρ', hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hev
  obtain ⟨U, hUd⟩ : ∃ U, U = Metric.ball S.w0 ρ' := ⟨_, rfl⟩
  have hU : IsOpen U := hUd ▸ Metric.isOpen_ball
  have hw0 : S.w0 ∈ U := hUd ▸ Metric.mem_ball_self hρ'
  have hUc : ∀ w ∈ U, w ∈ Metric.closedBall S.w0 ρ' := fun w hw =>
    Metric.ball_subset_closedBall (hUd ▸ hw)
  have hUnz : ∀ w ∈ U, ∀ Y, w Y ≠ 0 := fun w hw => (hball (hUc w hw)).1
  have hUK : ∀ w ∈ U, nrm w ∈ K := fun w hw => (hball (hUc w hw)).2
  obtain ⟨An, hAn, hjn⟩ := exists_jet_family (r := 8) (ι := Unit)
    (isCompact_closedBall S.w0 ρ') (fun _ => nrm) fun _ w hw => hnrm w (hball hw).1
  obtain ⟨K₀, hK₀, hint⟩ := S.exists_integrand_jets hK hn F hF
  have hD := wallFacts S.valid
  obtain ⟨B, hB, hdec⟩ := wallExp_decay hD S.D.wallCut hK₀
  obtain ⟨C, hC, hCj⟩ := hint B (zero_le_one.trans hB)
  obtain ⟨ε, hε, hwj⟩ := wall_jets hD S.D.wallCut
  obtain ⟨e, he⟩ : ∃ e : ℕ → ℝ → ℝ, e = fun m => wallExp S.D.tests S.D.wallCut m := ⟨_, rfl⟩
  obtain ⟨einf, hei⟩ : ∃ f : ℝ → ℝ, f = wallLim S.D.tests := ⟨_, rfl⟩
  have hem : ∀ m, Measurable (e m) := fun m => by
    rw [he]
    exact (wallExp_contDiff hD S.D.wallCut m).continuous.measurable
  have heim : Measurable einf := by
    refine measurable_of_tendsto_metrizable hem (tendsto_pi_nhds.2 fun s => ?_)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun m => norm_nonneg _) ?_ hε
    filter_upwards [hwj] with m hm
    have h := (hm s).norm_le 0 (Nat.zero_le _)
    rw [norm_iteratedFDeriv_zero] at h
    rw [he, hei]
    exact h
  have hgood : ∀ᶠ m in atTop, (∀ t, JetAt 8 (e m) t (B * Real.exp (-K₀ * t))) ∧
      (∀ t, JetAt 8 einf t (B * Real.exp (-K₀ * t))) := by
    filter_upwards [hdec] with m hm
    rw [he, hei]
    exact ⟨fun t => (hm t).1, fun t => (hm t).2⟩
  have hinf : ∀ t, JetAt 8 einf t (B * Real.exp (-K₀ * t)) := by
    obtain ⟨m, hm⟩ := hgood.exists
    exact hm.2
  obtain ⟨Bd, hBd⟩ : ∃ Bd : EuclidCoords g.X d → ℝ, Bd = fun z =>
      (Nat.factorial 8 : ℝ) * (C * Real.exp (-coordSq z)) * (max 1 An)^8 := ⟨_, rfl⟩
  have hBdi : Integrable Bd := by
    rw [hBd]
    exact ((integrable_exp_neg_coordSq.const_mul C).const_mul _).mul_const _
  have key : ∀ f : ℝ → ℝ, Measurable f → (∀ t, JetAt 8 f t (B * Real.exp (-K₀ * t))) →
      (∀ᵐ z : EuclidCoords g.X d, ‖iteratedFDeriv ℝ k
          (fun w => S.integrand F f (nrm w) z) S.w0‖ ≤ Bd z) ∧
      AEStronglyMeasurable (fun z : EuclidCoords g.X d => iteratedFDeriv ℝ k
          (fun w => S.integrand F f (nrm w) z) S.w0) volume ∧
      ContDiffOn ℝ (8 : ℕ) (fun w => ∫ z, S.integrand F f (nrm w) z) U ∧
      iteratedFDeriv ℝ k (fun w => ∫ z, S.integrand F f (nrm w) z) S.w0 =
        ∫ z, iteratedFDeriv ℝ k (fun w => S.integrand F f (nrm w) z) S.w0 := by
    intro f hfm hfj
    have hj : ∀ z : EuclidCoords g.X d, ∀ w ∈ U,
        JetAt 8 (fun w => S.integrand F f (nrm w) z) w (Bd z) := by
      intro z w hw
      have h := (hjn () w (hUc w hw)).comp (g := fun w => S.integrand F f w z)
        (hCj f hfj _ (hUK w hw) z)
      rw [hBd]
      exact h
    have hm : ∀ w ∈ U, AEStronglyMeasurable
        (fun z : EuclidCoords g.X d => S.integrand F f (nrm w) z) volume := fun w hw =>
      (S.measurable_integrand F hF hfm (hn _ (hUK w hw))).aestronglyMeasurable
    have hs : ∀ᵐ z : EuclidCoords g.X d, ContDiffOn ℝ (8 : ℕ)
        (fun w => S.integrand F f (nrm w) z) U :=
      Eventually.of_forall fun z w hw => (hj z w hw).smooth.contDiffWithinAt
    have hmd := Bg.IteratedFDerivMeasurable.proof volume 8 U
      (fun w (z : EuclidCoords g.X d) => S.integrand F f (nrm w) z) hU hm hs
    have hpi := Bg.ParametricIntegralJet.proof volume 8 U
      (fun w (z : EuclidCoords g.X d) => S.integrand F f (nrm w) z) Bd hU hBdi hmd
      (Eventually.of_forall fun z => ⟨fun w hw => (hj z w hw).smooth.contDiffWithinAt,
        fun w hw => (hj z w hw).norm_le⟩)
    exact ⟨Eventually.of_forall fun z => (hj z _ hw0).norm_le k hk, hmd _ hw0 k hk, hpi.1,
      ((hpi.2 _ hw0).1 k hk).2⟩
  have hlim : Tendsto (fun m => iteratedFDeriv ℝ k
        (fun w => ∫ z, S.integrand F (e m) (nrm w) z) S.w0) atTop
      (𝓝 (iteratedFDeriv ℝ k (fun w => ∫ z, S.integrand F einf (nrm w) z) S.w0)) := by
    rw [(key einf heim hinf).2.2.2]
    refine Tendsto.congr' (f₁ := fun m => ∫ z, iteratedFDeriv ℝ k
      (fun w => S.integrand F (e m) (nrm w) z) S.w0) ?_ ?_
    · filter_upwards [hgood] with m hm
      exact ((key (e m) (hem m) hm.1).2.2.2).symm
    refine tendsto_integral_filter_of_dominated_convergence Bd ?_ ?_ hBdi ?_
    · filter_upwards [hgood] with m hm
      exact (key (e m) (hem m) hm.1).2.1
    · filter_upwards [hgood] with m hm
      exact (key (e m) (hem m) hm.1).1
    refine Eventually.of_forall fun z => ?_
    have hwK : nrm S.w0 ∈ K := hUK _ hw0
    obtain ⟨Cz, _, hsub⟩ := S.exists_integrand_sub_jets hK hn F hF
      (zero_le_one.trans hB) hwK z
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Tendsto (fun m => (Nat.factorial 8 : ℝ) * (Cz * ε m) * (max 1 An)^8) atTop
        (𝓝 0) := by
      simpa using ((hε.const_mul Cz).const_mul (Nat.factorial 8 : ℝ)).mul_const ((max 1 An)^8)
    refine squeeze_zero' (Eventually.of_forall fun m => norm_nonneg _) ?_ h0
    filter_upwards [hgood, hwj] with m hm hm'
    have hbd : ∀ f : ℝ → ℝ, (∀ t, JetAt 8 f t (B * Real.exp (-K₀ * t))) →
        ∀ t, 0 ≤ t → JetAt 8 f t B := fun f hf t ht => by
      refine (hf t).mono (mul_le_of_le_one_right (zero_le_one.trans hB) ?_)
      rw [Real.exp_le_one_iff, neg_mul, neg_nonpos]
      exact mul_nonneg hK₀ ht
    have hd := hsub (e m) einf (ε m) (hbd _ hm.1) (hbd _ hm.2) (by
      rw [he, hei]
      exact hm')
    have hc := (hjn () S.w0 (hUc _ hw0)).comp
      (g := fun w => S.integrand F (e m) w z - S.integrand F einf w z) hd
    have h1 : ∀ f : ℝ → ℝ, (∀ t, JetAt 8 f t (B * Real.exp (-K₀ * t))) →
        ContDiffAt ℝ (k : ℕ) (fun w => S.integrand F f (nrm w) z) S.w0 := fun f hf => by
      have h := (hjn () S.w0 (hUc _ hw0)).comp (g := fun w => S.integrand F f w z)
        (hCj f hf _ hwK z)
      exact h.smooth.of_le (by exact_mod_cast hk)
    have h2 := hc.norm_le k hk
    have h3 := iteratedFDeriv_sub_apply (h1 _ hm.1) (h1 _ hm.2)
    rw [← h3]
    exact h2
  have hunit : ∀ w ∈ U, ∃ V' : Config g.Y (d+1),
      (fun Y => (V' Y : Amb (d+1))) = nrm w ∧ S.Near (fun Y => (V' Y : Amb (d+1))) ∧
      V' ∈ chart (2 * S.D.tests.τ) ∧
      ∀ Φ : Config g.Y (d+1) → ℝ, normalizedExtension Φ w = Φ V' := by
    intro w hw
    have hv : (fun Y => (unitSpin (w Y) (hUnz w hw Y) : Amb (d+1))) = nrm w := rfl
    have hN : S.Near (fun Y => (unitSpin (w Y) (hUnz w hw Y) : Amb (d+1))) :=
      hv ▸ hn _ (hUK w hw)
    refine ⟨fun Y => unitSpin (w Y) (hUnz w hw Y), hv, hN, ?_, fun Φ => ?_⟩
    · obtain ⟨h0, hc⟩ := (Near.good S hN).dom
      have h1 : (fun Y => unitSpin ((unitSpin (w Y) (hUnz w hw Y) : Amb (d+1))) (h0 Y)) =
          fun Y => unitSpin (w Y) (hUnz w hw Y) :=
        funext fun Y => Subtype.ext (hat_coe _)
      exact h1 ▸ hc
    · rw [normalizedExtension, dite_eq_left (hUnz w hw)]
  have hL : ∀ᶠ m in atTop, iteratedFDeriv ℝ k (normalizedExtension fun V' =>
        ∫ z, normalizedExtension F (S.D.q V' (S.D.localFrame S.V S.E V') z) *
          Real.exp (-S.D.b * S.D.family S.V S.E (some m) V' z)) S.w0 =
      iteratedFDeriv ℝ k (fun w => ∫ z, S.integrand F (e m) (nrm w) z) S.w0 := by
    refine Eventually.of_forall fun m => Filter.EventuallyEq.eq_of_nhds ?_
    refine Filter.EventuallyEq.iteratedFDeriv ℝ ?_ k
    filter_upwards [hU.mem_nhds hw0] with w hw
    obtain ⟨V', hv, hN, _, hΦ⟩ := hunit w hw
    rw [hΦ, ← hv]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    rw [he]
    exact S.lhs_eq F m V' hN z
  obtain ⟨H, hHd⟩ : ∃ H : Config g.Y (d+1) → ℝ, H = fun V' => ∫ q in chart S.D.tests.τ,
      F q * g.regularIntegrand S.D.φ S.D.tests S.D.b S.D.incoming.U S.D.centres S.D.Z q V'
        ∂productUnif g.X (d+1) := ⟨_, rfl⟩
  have hR : normalizedExtension H =ᶠ[𝓝 S.w0]
      A0⁻¹ • fun w => ∫ z, S.integrand F einf (nrm w) z := by
    filter_upwards [hU.mem_nhds hw0] with w hw
    obtain ⟨V', hv, hN, hV, hΦ⟩ := hunit w hw
    rw [hΦ, Pi.smul_apply, smul_eq_mul, ← hv, hei, S.integral_wallLim F V' hN hV, ← hA0,
      inv_mul_cancel_left₀ hA0ne, hHd]
  have hsm : ContDiffAt ℝ (k : ℕ) (fun w => ∫ z, S.integrand F einf (nrm w) z) S.w0 :=
    ((key einf heim hinf).2.2.1.contDiffAt (hU.mem_nhds hw0)).of_le (by exact_mod_cast hk)
  have hRd : iteratedFDeriv ℝ k (normalizedExtension H) S.w0 =
      A0⁻¹ • iteratedFDeriv ℝ k (fun w => ∫ z, S.integrand F einf (nrm w) z) S.w0 := by
    rw [(hR.iteratedFDeriv ℝ k).eq_of_nhds]
    exact iteratedFDeriv_const_smul_apply hsm
  rw [← hHd]
  unfold jet
  change Tendsto (fun m => iteratedFDeriv ℝ k (normalizedExtension _) S.w0 _) atTop
    (𝓝 (A0 * iteratedFDeriv ℝ k (normalizedExtension H) S.w0
      fun j => Pi.single (I j) (v j)))
  rw [hRd, smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hA0ne]
  refine Tendsto.congr' (f₁ := fun m => iteratedFDeriv ℝ k
    (fun w => ∫ z, S.integrand F (e m) (nrm w) z) S.w0 fun j => Pi.single (I j) (v j)) ?_ ?_
  · filter_upwards [hL] with m hm
    rw [hm]
  · exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => g.Y → Amb (d+1)) ℝ
      fun j => Pi.single (I j) (v j)).continuous.tendsto _).comp hlim

end Setup

end

end SigmaModel.ConditionalWallLimit

namespace SigmaModel

open MeasureTheory

/-- The wall limit of the conditional integrals (P2:L2516–2517). -/
theorem ConditionalWallLimit.proof : ConditionalWallLimit.Stmt := by
  intro d hd
  refine ⟨((volume : Measure (Amb (d+1))).toSphere Set.univ).toReal,
    ENNReal.toReal_pos (sphere_measure_ne_zero (Nat.succ_pos d)) (measure_ne_top _ _), ?_⟩
  intro g D c B a csp M' p Cc ac Ch ch vh M Ader j hin hchart V hV E hE hclose _ hconv F hF
    k hk I v
  let S : ConditionalWallLimit.Setup g d :=
    { D := D, V := V, E := E, two_le := hd, c := c, B := B, a := a, csp := csp, M' := M',
      p := p, Cc := Cc, ac := ac, Ch := Ch, ch := ch, vh := vh, M := M, Ader := Ader, j := j,
      input := hin, centres_chart := hchart, V_mem := hV, frame := hE, close := hclose,
      convex := hconv }
  exact S.tendsto_jet F hF k hk I v

end SigmaModel
