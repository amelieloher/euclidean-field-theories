module

public import SigmaModel.Proofs.Stiff.PairFamily.Chart
public import SigmaModel.Proofs.Stiff.Interpolation.Proof
public import SigmaModel.Proofs.Stiff.Taylor.Proof
public import SigmaModel.Proofs.Euclid.Parameters.NormalizedIntegral
public import SigmaModel.Proofs.Euclid.Parameters.CoordinateJets

/-!
# PairFamily
P2:L2538–2546, L2679–2682. The interpolated potentials form a family with parameters near the
whole interval of the interpolation, and at both ends the derivatives in the common increment are
those of the free energies of the two fields.

The estimates at the interval are `ConditionalInterpolation`; near it the lower Hessian bound is
kept with half the constant, by the continuity of the site Hessian in the parameters, uniformly
in the site variables.
-/

public section

namespace SigmaModel.PairFamily

open Set Filter MeasureTheory
open SigmaModel.Compact SigmaModel.Stiff SigmaModel.ConditionalInterpolation
open SigmaModel.RegularFamily
open scoped Topology

variable {g : Grid} {d : ℕ} {D : ConditionalData g d}

local notation "P" => (PairLabel g d → ℝ)
local notation "Z" => EuclidCoords g.X d

/-! ### The two sides -/

private theorem small_from_majorant {τ H C x : ℝ}
    (hτ : 0 < τ) (hτ' : τ < 1) (hH : 0 ≤ H) (hC : 0 ≤ C) (hx : 0 ≤ x)
    (hbound : x ≤ H*τ) (hsmall : τ ≤ (1 + 16*C*(H + H^2))⁻¹) :
    C * (τ^2*x + x^2) ≤ 1/16 := by
  have hτ₂ : τ^2 ≤ τ := by nlinarith [mul_nonneg hτ.le (sub_nonneg.mpr hτ'.le)]
  have hτ₃ : τ^3 ≤ τ := by nlinarith [mul_le_mul_of_nonneg_right hτ₂ hτ.le]
  have hpos : 0 < 1 + 16*C*(H + H^2) := by positivity
  have hquot : τ ≤ 1 / (1 + 16*C*(H + H^2)) := by rwa [one_div]
  have hprod := (le_div_iff₀ hpos).mp hquot
  have hx₂ : x^2 ≤ (H*τ)^2 := by gcongr
  have hx₃ := mul_le_mul_of_nonneg_left hbound (sq_nonneg τ)
  calc
    _ ≤ C * (τ^2*(H*τ) + (H*τ)^2) :=
      mul_le_mul_of_nonneg_left (add_le_add hx₃ hx₂) hC
    _ = C * (H*τ^3 + H^2*τ^2) := by ring
    _ ≤ C * (H*τ + H^2*τ) := by gcongr
    _ ≤ _ := by nlinarith

/-- One of the two coarse fields has a chart with all the inputs of the family, and its centre
coordinates are small. -/
private theorem side {Cc ac : ℝ} (hCc : 0 < Cc) (hac : 0 < ac) (hd : 0 < d)
    (hv : D.tests.Valid) (hτ : 0 < D.tests.τ) (hτ1 : D.tests.τ < 1)
    (hcap : D.tests.τ ≤ (1 + 16*Cc*(2*(4*CompactMargins.expMass ac) +
      (2*(4*CompactMargins.expMass ac))^2))⁻¹)
    (htaylor : ∀ V ∈ chart (2*D.tests.τ), ∀ E : Frame d g.X, Stiff.IsFrame (D.pred V) E →
      (∀ z (q : Config g.X (d+1)), (∀ x, (q x : Amb (d+1)) = D.q V E z x) →
        q ∈ chart (D.tests.τ/2) ∧ ∀ Y, g.mean D.φ q Y ≠ 0))
    (hunit : ∀ V ∈ chart (2*D.tests.τ), ∀ E : Frame d g.X, Stiff.IsFrame (D.pred V) E →
      ∀ z x, ‖D.q V E z x‖ = 1)
    (hsmooth : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension D.incoming.U)
      (ambientChart (chart D.tests.τ)))
    (hZ : Hist.SmoothOn D.Z D.HistoryDomain) (hZpos : ∀ r ∈ D.HistoryDomain, 0 < D.Z r)
    (hsymm : (g.A D.φ D.incoming.K).transpose = g.A D.φ D.incoming.K)
    {Sstar : Config g.Y (d+1) → Config g.X (d+1)} {Ader : ℕ → ℝ} {j : ℕ}
    (hcentre : CompactCentreEstimates g D.φ D.incoming D.b D.tests.τ D.tests.kpen
      D.tests.δ D.tests.σ Cc ac Ader j Sstar D.centres)
    {V : Config g.Y (d+1)} (hV : V ∈ chart (2*D.tests.τ)) {E : Frame d g.X}
    (hE : Stiff.IsFrame (D.pred V) E) :
    ∃ S : LocalChart D V, FamilyInput S E ∧ ∀ x, ‖D.centreCoord V E x‖ ≤ 1/16 := by
  have hpred : ∀ x, g.predict D.φ D.incoming.K V x ≠ 0 := by
    intro x h
    have h1 := (hE x).1
    change ‖hat (g.predict D.φ D.incoming.K V x)‖ = 1 at h1
    rw [h] at h1
    simp [hat] at h1
  obtain ⟨S⟩ := local_chart D hV hpred hE
  have hdom : S.FineDomain E := by
    intro t ht z
    have hfr := S.frame hE ht
    have hu := hunit _ (S.read_chart ht) _ hfr z
    let q : Config g.X (d+1) := fun x => ⟨_, by
      rw [Metric.mem_sphere, dist_zero_right, hu x]⟩
    obtain ⟨h1, h2⟩ := htaylor _ (S.read_chart ht) _ hfr z q (fun _ => rfl)
    exact ⟨q, fun _ => rfl, h1, h2⟩
  have hbound : ∀ u ∈ chart (2*D.tests.τ), ∀ x,
      ‖(D.centres u x : Amb (d+1)) - D.pred u x‖ ≤ 1/16 := by
    intro u hu x
    have hu4 : u ∈ chart (4*D.tests.τ) := fun e => (hu e).trans_le (by linarith)
    have h1 := (hcentre.2.2.2.2 u hu4 x).2.2
    have h2 : g.majorant ac u x ≤ 2*(4*CompactMargins.expMass ac)*D.tests.τ :=
      (majorant_le hac hτ.le hu x).trans_eq (by ring)
    have h3 : 0 ≤ g.majorant ac u x :=
      Finset.sum_nonneg fun e _ => mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
    exact h1.trans (small_from_majorant hτ hτ1
      (by linarith [CompactMargins.expMass_pos hac]) hCc.le h3 h2 hcap)
  have hcS : ∀ x, ContDiffOn ℝ (⊤ : ℕ∞)
      (normalizedExtension (fun u => (D.centres u x : Amb (d+1))))
      (ambientChart (chart (4 * D.tests.τ))) := hcentre.2.1.2.2
  have hsmall (t : g.Y × Fin (d+1) → ℝ) (ht : t ∈ S.U) (x : g.X) :
      ‖LocalChart.centre (D := D) (V := V) E x t‖ ≤ 1/4 :=
    S.centre_small hE ht x ((hbound _ (S.read_chart ht) x).trans (by norm_num))
  refine ⟨S, ⟨hE, hd, hτ, hτ1, hdom, hsmooth, hZ, hZpos, hsymm, S.centre_smooth hE hτ hcS,
    hsmall, hv⟩, fun x => ?_⟩
  obtain ⟨e, he⟩ := (hE x).2.1
  have htan : ∀ u, inner ℝ (D.pred V x) (e u) = 0 := by
    rw [← he]
    exact (hE x).2.2
  unfold ConditionalData.centreCoord
  rw [he]
  exact (frame_coord_le e htan).trans (hbound V hV x)

/-! ### The interval and its ends -/

private theorem shifted_point (V : Config g.Y (d+1)) (t : ℝ) :
    shiftedField V (pairPoint g d t) = fun Y => (V Y : Amb (d+1)) := by
  funext Y
  ext k
  change (V Y : Amb (d+1)) k + 0 = _
  rw [add_zero]

private theorem pair_at_point {V₀ V₁ : Config g.Y (d+1)} {E₀ E₁ : Frame d g.X}
    (hE₀ : Stiff.IsFrame (D.pred V₀) E₀) (hE₁ : Stiff.IsFrame (D.pred V₁) E₁)
    (N : Option ℕ) (t : ℝ) :
    D.pairFamily V₀ V₁ E₀ E₁ N (pairPoint g d t) = D.interpolate V₀ V₁ E₀ E₁ N t := by
  funext z
  unfold ConditionalData.pairFamily
  rw [shifted_point, shifted_point, CompactLocalCentres.normalizedExtension_coe,
    CompactLocalCentres.normalizedExtension_coe, localFrame_self hE₀, localFrame_self hE₁]
  rfl

private theorem interpolate_zero (W₀ W₁ : Config g.Y (d+1)) (E₀ E₁ : Frame d g.X)
    (N : Option ℕ) (z : Z) :
    D.interpolate W₀ W₁ E₀ E₁ N 0 z =
      (match N with | none => D.W W₀ E₀ | some m => D.WM W₀ E₀ m) z := by
  cases N with
  | none => simp [ConditionalData.interpolate]
  | some m =>
    simp only [ConditionalData.interpolate, ConditionalData.WM, ConditionalData.J, Pi.add_apply,
      sub_zero, one_mul, zero_mul, add_zero, one_smul, zero_smul]
    ring

private theorem interpolate_one (W₀ W₁ : Config g.Y (d+1)) (E₀ E₁ : Frame d g.X)
    (N : Option ℕ) (z : Z) :
    D.interpolate W₀ W₁ E₀ E₁ N 1 z =
      (match N with | none => D.W W₁ E₁ | some m => D.WM W₁ E₁ m) z := by
  cases N with
  | none => simp [ConditionalData.interpolate]
  | some m =>
    simp only [ConditionalData.interpolate, ConditionalData.WM, ConditionalData.J, Pi.add_apply,
      sub_self, one_mul, zero_mul, zero_add, one_smul, zero_smul]
    ring

/-- Inserting an increment of the field as parameters. -/
private noncomputable def inclL (g : Grid) (d : ℕ) :
    (g.Y × Fin (d+1) → ℝ) →L[ℝ] (PairLabel g d → ℝ) :=
  ContinuousLinearMap.pi fun o => o.elim 0 fun c => ContinuousLinearMap.proj c

private theorem inclL_single (c : g.Y × Fin (d+1)) :
    inclL g d (flatMap g.Y (d+1) (Pi.single c.1 (EuclideanSpace.single c.2 1))) =
      Pi.single (some c) 1 := by
  funext o
  cases o with
  | none =>
    rw [Pi.single_eq_of_ne (by simp)]
    rfl
  | some k =>
    change (Pi.single c.1 (EuclideanSpace.single c.2 (1 : ℝ)) : g.Y → Amb (d+1)) k.1 k.2 = _
    obtain ⟨y, i⟩ := c
    obtain ⟨y', i'⟩ := k
    by_cases hy : y' = y
    · subst hy
      simp [Pi.single_apply]
    · simp [hy]

/-- The endpoint identities, for an end of the interval at which the family is the potential of
one field. -/
private theorem endpoint {U : Set P} (hU : IsOpen U)
    {W : P → Z → ℝ}
    (hΦ : ContDiffOn ℝ (⊤ : ℕ∞) (fun θ => euclidFreeEnergy D.b (W θ)) U)
    {V : Config g.Y (d+1)} {E : Frame d g.X} {N : Option ℕ} {t : ℝ}
    (ht : pairPoint g d t ∈ U)
    (hW : ∀ v : g.Y → Amb (d+1), ∀ hv : ∀ Y, v Y ≠ 0,
      pairPoint g d t + inclL g d (flatMap g.Y (d+1) v - fieldCoord V) ∈ U →
      W (pairPoint g d t + inclL g d (flatMap g.Y (d+1) v - fieldCoord V)) =
        D.family V E N (fun Y => unitSpin (v Y) (hv Y))) :
    ContDiffAt ℝ (⊤ : ℕ∞) (normalizedExtension (D.logIntegral V E N))
        (fun Y => (V Y : Amb (d+1))) ∧
      ∀ (m : ℕ) (label : Fin m → g.Y × Fin (d+1)),
        euclidParamPartial (fun θ => euclidFreeEnergy D.b (W θ))
            (List.ofFn fun k => some (label k)) (pairPoint g d t) =
          jet (D.logIntegral V E N) V (fun i => (label i).1)
            (fun i => EuclideanSpace.single (label i).2 1) := by
  set Φ := fun θ : P => euclidFreeEnergy D.b (W θ) with hΦdef
  set L : (g.Y → Amb (d+1)) →L[ℝ] P := (inclL g d).comp (flatMap g.Y (d+1)) with hL
  set c₀ : P := pairPoint g d t - inclL g d (fieldCoord V) with hc₀
  have hA : ∀ v : g.Y → Amb (d+1),
      pairPoint g d t + inclL g d (flatMap g.Y (d+1) v - fieldCoord V) = c₀ + L v := by
    intro v
    rw [map_sub, hc₀, hL, ContinuousLinearMap.comp_apply]
    abel
  set v₀ : g.Y → Amb (d+1) := fun Y => (V Y : Amb (d+1)) with hv₀
  have hbase : c₀ + L v₀ = pairPoint g d t := by
    have h : flatMap g.Y (d+1) v₀ = fieldCoord V := rfl
    rw [← hA, h, sub_self, map_zero, add_zero]
  have hΦat : ContDiffAt ℝ (⊤ : ℕ∞) Φ (c₀ + L v₀) := by
    rw [hbase]
    exact hΦ.contDiffAt (hU.mem_nhds ht)
  have hev : normalizedExtension (D.logIntegral V E N) =ᶠ[𝓝 v₀] fun v => Φ (c₀ + L v) := by
    have h1 : ∀ᶠ v in 𝓝 v₀, ∀ Y, v Y ≠ 0 := by
      rw [eventually_all]
      intro Y
      exact (continuous_apply Y).continuousAt.eventually_ne
        (CompactLocalCentres.spin_ne_zero (V Y))
    have h2 : ∀ᶠ v in 𝓝 v₀, c₀ + L v ∈ U := by
      have hcont : Continuous fun v => c₀ + L v := continuous_const.add L.continuous
      have hmem : U ∈ 𝓝 (c₀ + L v₀) := by
        rw [hbase]
        exact hU.mem_nhds ht
      exact hcont.continuousAt.eventually_mem hmem
    filter_upwards [h1, h2] with v hv hvU
    have h := hW v hv (by rw [hA]; exact hvU)
    rw [hA] at h
    rw [normalizedExtension, dite_eq_left hv]
    simp only [hΦdef]
    rw [h]
    rfl
  refine ⟨?_, fun m label => ?_⟩
  · have haff : ContDiffAt ℝ (⊤ : ℕ∞) (fun v => c₀ + L v) v₀ :=
      contDiffAt_const.add L.contDiff.contDiffAt
    have h : ContDiffAt ℝ (⊤ : ℕ∞) (fun v => Φ (c₀ + L v)) v₀ :=
      ContDiffAt.comp (g := Φ) v₀ hΦat haff
    exact h.congr_of_eventuallyEq hev
  rw [EuclidParameters.partial_eq_iterated hU (hΦ.of_le (by exact_mod_cast le_top)) m le_rfl
    (fun k => some (label k)) _ ht]
  unfold jet
  change _ = iteratedFDeriv ℝ m (normalizedExtension (D.logIntegral V E N)) v₀ _
  rw [(hev.iteratedFDeriv ℝ m).eq_of_nhds, iteratedFDeriv_comp_affine L c₀ hΦat, hbase,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  refine congrArg _ (funext fun k => ?_)
  exact (inclL_single (label k)).symm

end SigmaModel.PairFamily

namespace SigmaModel

open Set Filter MeasureTheory
open SigmaModel.Compact SigmaModel.Stiff SigmaModel.ConditionalInterpolation
open SigmaModel.RegularFamily SigmaModel.PairFamily
open scoped Topology

/-- P2:L2538–2546, L2679–2682. -/
theorem PairFamily.proof : PairFamily.Stmt := by
  intro d hd φ hφ c B a vh hc hB ha hvh trunc radial
  have hd0 : 0 < d := by omega
  obtain ⟨c', C', hc', hC', hI⟩ := ConditionalInterpolation.proof_of ConditionalTaylor.proof
    d hd φ hφ c B a vh hc hB ha hvh trunc radial
  obtain ⟨_, _, hTaylor⟩ := ConditionalTaylor.proof d hd c B a hc hB ha trunc
  refine ⟨c'/2, C', half_pos hc', hC', fun csp hcsp => ?_⟩
  obtain ⟨Li, hLi, hi⟩ := hI csp hcsp
  obtain ⟨Lt, hLt, ht⟩ := hTaylor csp hcsp
  refine ⟨max Li Lt, hLi.trans (le_max_left _ _),
    fun L hL h8 M hM M' p Cc ac hM' hp hCc hac => ?_⟩
  set MC := 1 + ∑ k ∈ Finset.range 9, M k with hMCdef
  have hMC : 0 < MC := by
    have h := Finset.sum_nonneg (s := Finset.range 9) fun k _ => (hM k).le
    linarith
  have hMle (k : ℕ) (hk : k ≤ 8) : M k ≤ MC := by
    have h := Finset.single_le_sum (s := Finset.range 9) (fun j _ => (hM j).le)
      (Finset.mem_range.mpr (show k < 9 by omega))
    linarith
  obtain ⟨τi, σi, hτi, hσi, hσi', hI'⟩ :=
    hi L ((le_max_left _ _).trans hL) h8 MC M' p Cc ac hMC hM' hp hCc hac
  obtain ⟨_, τT, _, hτT, _, hTaylor'⟩ :=
    ht L ((le_max_right _ _).trans hL) h8 MC M' hMC hM'
  set cap := (1 + 16*Cc*(2*(4*CompactMargins.expMass ac) +
    (2*(4*CompactMargins.expMass ac))^2))⁻¹ with hcapdef
  have hcap : 0 < cap := by
    have := CompactMargins.expMass_pos hac
    rw [hcapdef]
    positivity
  set τ₀ := min τi (min τT (min cap (1/2))) with hτ₀def
  have hτ₀ : 0 < τ₀ := lt_min hτi (lt_min hτT (lt_min hcap (by norm_num)))
  have hτ₀i : τ₀ ≤ τi := min_le_left _ _
  have hτ₀T : τ₀ ≤ τT := (min_le_right _ _).trans (min_le_left _ _)
  have hτ₀c : τ₀ ≤ cap :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hτ₀1 : τ₀ < 1 := lt_of_le_of_lt
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) (by norm_num)
  refine ⟨τ₀, σi, hτ₀, hτ₀1, hσi, hσi', fun tests hv hr penCut wallCut j Ader Ch ch hCh
    hch => ?_⟩
  have hri : ConditionalRadii tests τi σi := ⟨hr.1, hr.2.1.trans hτ₀i, hr.2.2⟩
  obtain ⟨b₀, _, _, hb₀, _, _, _, _, hI''⟩ :=
    hI' tests hv hri penCut wallCut j Ader Ch ch hCh hch
  refine ⟨b₀, hb₀, fun g hg D hDφ hDt htr hra hpen hwall hb hD V₀ hV₀ V₁ hV₁ E₀ E₁ hE₀ hE₁
    N => ?_⟩
  dsimp only
  obtain ⟨hgD, hφD, htestD, hprec, hquad, hreg, hbτ, ⟨Sstar, hcentre⟩, hhist⟩ := hD
  have hreg' : Pred.StepRegular D.tests.τ csp D.b (fun _ => MC) M' p D.incoming.U
      D.incoming.K := by
    refine ⟨hreg.1, hreg.2.1, hreg.2.2.1, fun m hm hm8 I v hv q hq => ?_⟩
    obtain ⟨hbd, hcmp⟩ := hreg.2.2.2 m hm hm8 I v hv q hq
    exact ⟨hbd.trans (mul_le_mul_of_nonneg_right (hMle _ (max_le (by norm_num) hm8))
      (Real.exp_nonneg _)), hcmp⟩
  have hD' : D.Input c B a csp M' p Cc ac Ch ch vh (fun _ => MC) Ader j :=
    ⟨hgD, hφD, htestD, hprec, hquad, hreg', hbτ, ⟨Sstar, hcentre⟩, hhist⟩
  have hint := hI'' g hg D hDφ hDt htr hra hpen hwall hb hD' V₀ hV₀ V₁ hV₁ E₀ E₁ hE₀ hE₁
  have hvD : D.tests.Valid := hDt ▸ hv
  have hτ : 0 < D.tests.τ := hDt ▸ hr.1
  have hτ1 : D.tests.τ < 1 := hDt ▸ (hr.2.1.trans_lt hτ₀1)
  have hτT' : D.tests.τ ≤ τT := hDt ▸ hr.2.1.trans hτ₀T
  have hτc : D.tests.τ ≤ cap := hDt ▸ hr.2.1.trans hτ₀c
  have hbpos : 0 < D.b := zero_lt_one.trans_le (hb₀.trans hb)
  have th := hTaylor' g hg hgD D hφD htr hτ hτT' hbτ hprec hquad p hreg'
  have hV₀' : V₀ ∈ chart (2*D.tests.τ) := hDt.symm ▸ hV₀
  have hV₁' : V₁ ∈ chart (2*D.tests.τ) := hDt.symm ▸ hV₁
  have hsides : ∀ V ∈ chart (2*D.tests.τ), ∀ E : Frame d g.X, Stiff.IsFrame (D.pred V) E →
      ∃ S : LocalChart D V, FamilyInput S E ∧ ∀ x, ‖D.centreCoord V E x‖ ≤ 1/16 :=
    fun V hV E hE => side hCc hac hd0 hvD hτ hτ1 hτc
      (fun V hV E hE z q hq => by
        obtain ⟨h1, h2⟩ := (th V hV E hE).2.1 z q hq
        exact ⟨h1, fun Y => norm_pos_iff.mp
          ((by norm_num : (0 : ℝ) < 3/4).trans (h2 Y))⟩)
      (fun V hV E hE => (th V hV E hE).1) hreg.1 hhist.2.1 hhist.2.2.1 hprec.1 hcentre hV hE
  obtain ⟨S₀, H₀, hc₀⟩ := hsides V₀ hV₀' E₀ hE₀
  obtain ⟨S₁, H₁, hc₁⟩ := hsides V₁ hV₁' E₁ hE₁
  obtain ⟨η, cη, Sη, hη, h0, h1⟩ := total_profile D hvD hbpos N
  set W := D.pairFamily V₀ V₁ E₀ E₁ N with hWdef
  set U₁ := pairSet S₀ S₁ E₀ E₁ with hU₁def
  have hU₁ : IsOpen U₁ := pairSet_open H₀ H₁
  have hsm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry W) (U₁ ×ˢ univ) :=
    pair_smooth H₀ H₁ hη h0 h1
  have hnice : ∀ θ ∈ U₁, HessNice W θ := fun θ hθ => pair_hessNice H₀ H₁ hη h0 h1 hθ
  -- the interval lies in the chart
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, pairPoint g d t ∈ U₁ := by
    intro t ht
    have hpar : ∀ V : Config g.Y (d+1), coarsePar V (pairPoint g d t) = fieldCoord V := by
      intro V
      funext k
      exact add_zero _
    have hbase : ∀ (V : Config g.Y (d+1)) (E : Frame d g.X), Stiff.IsFrame (D.pred V) E →
        ∀ x, LocalChart.centre (D := D) (V := V) E x (fieldCoord V) = D.centreCoord V E x := by
      intro V E hE x
      unfold LocalChart.centre
      rw [read_base, localFrame_self hE]
    refine ⟨by rw [hpar]; exact S₀.base_mem, by rw [hpar]; exact S₁.base_mem, fun x => ?_⟩
    unfold pairCentre
    rw [hpar, hpar, hbase V₀ E₀ hE₀, hbase V₁ E₁ hE₁]
    change ‖(1-t) • D.centreCoord V₀ E₀ x + t • D.centreCoord V₁ E₁ x‖ < 1/8
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [ht.2] : (0:ℝ) ≤ 1-t),
      Real.norm_of_nonneg ht.1]
    have e1 := mul_le_mul_of_nonneg_left (hc₀ x) (by linarith [ht.2] : (0:ℝ) ≤ 1-t)
    have e2 := mul_le_mul_of_nonneg_left (hc₁ x) ht.1
    linarith
  have hpoint : ∀ t : ℝ, W (pairPoint g d t) = D.interpolate V₀ V₁ E₀ E₁ N t :=
    fun t => pair_at_point hE₀ hE₁ N t
  set γ := c'/2/(L : ℝ)^2 with hγdef
  have hLi0 : 10 ≤ L := hLi.trans ((le_max_left _ _).trans hL)
  have hLr : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hγ : 0 < γ := div_pos (half_pos hc') (by positivity)
  -- the open set with half of the lower bound
  obtain ⟨U, hSU, hUsub, hfam⟩ := exists_euclidFamily hU₁ hsm hnice
    (fun θ hθ => pair_growth H₀ H₁ hη h0 h1 hθ) hγ
    (S := (fun t => pairPoint g d t) '' Icc (0 : ℝ) 1) (image_subset_iff.mpr hmem) (by
      rintro θ ⟨t, ht, rfl⟩ z v
      have h2γ : 2 * γ = c'/(L : ℝ)^2 := by
        rw [hγdef]
        ring
      rw [hpoint, h2γ]
      exact (hint t ht.1 ht.2 N).1.2.2.1 z v)
  have hU : IsOpen U := hfam.1.1
  have hIU : ∀ t ∈ Icc (0 : ℝ) 1, pairPoint g d t ∈ U := fun t ht => hSU ⟨t, ht, rfl⟩
  -- the free energy is smooth on the chart
  have hΦ : ContDiffOn ℝ (⊤ : ℕ∞) (fun θ => euclidFreeEnergy D.b (W θ)) U := by
    obtain ⟨hZ, hpos⟩ := EuclidParameters.partition_derivative hbpos hfam
    exact contDiffOn_const.mul (hZ.log fun θ hθ => (hpos θ hθ).1.ne')
  -- at the ends the family is the potential of one field
  have hother : ∀ (V : Config g.Y (d+1)) (S : LocalChart D V) (θ : PairLabel g d → ℝ),
      coarsePar V θ ∈ S.U → ∀ Y, shiftedField V θ Y ≠ 0 := fun V S θ h => S.nonzero h
  have hshift : ∀ (V : Config g.Y (d+1)) (t : ℝ) (v : g.Y → Amb (d+1)),
      shiftedField V (pairPoint g d t + inclL g d (flatMap g.Y (d+1) v - fieldCoord V)) = v := by
    intro V t v
    funext Y
    ext k
    change (V Y : Amb (d+1)) k + (0 + (v Y k - (V Y : Amb (d+1)) k)) = v Y k
    ring
  have hend₀ := endpoint (D := D) hU hΦ (V := V₀) (E := E₀) (N := N) (t := 0)
    (hIU 0 ⟨le_rfl, zero_le_one⟩) (by
      intro v hv hθ
      have hn := hother V₁ S₁ _ (hUsub hθ).2.1
      funext z
      rw [hWdef]
      unfold ConditionalData.pairFamily
      have hown : ∀ Y, shiftedField V₀ (pairPoint g d 0 +
          inclL g d (flatMap g.Y (d+1) v - fieldCoord V₀)) Y ≠ 0 := by
        rw [hshift]
        exact hv
      rw [normalizedExtension, dite_eq_left hown, normalizedExtension, dite_eq_left hn]
      have hu : (fun Y => unitSpin (shiftedField V₀ (pairPoint g d 0 +
          inclL g d (flatMap g.Y (d+1) v - fieldCoord V₀)) Y) (hown Y)) =
          fun Y => unitSpin (v Y) (hv Y) := by
        funext Y
        apply Subtype.ext
        exact congrArg hat (congrFun (hshift V₀ 0 v) Y)
      rw [hu]
      have ht0 : (pairPoint g d 0 + inclL g d (flatMap g.Y (d+1) v - fieldCoord V₀)) none =
          0 := add_zero _
      rw [ht0, interpolate_zero]
      rfl)
  have hend₁ := endpoint (D := D) hU hΦ (V := V₁) (E := E₁) (N := N) (t := 1)
    (hIU 1 ⟨zero_le_one, le_rfl⟩) (by
      intro v hv hθ
      have hn := hother V₀ S₀ _ (hUsub hθ).1
      funext z
      rw [hWdef]
      unfold ConditionalData.pairFamily
      have hown : ∀ Y, shiftedField V₁ (pairPoint g d 1 +
          inclL g d (flatMap g.Y (d+1) v - fieldCoord V₁)) Y ≠ 0 := by
        rw [hshift]
        exact hv
      rw [normalizedExtension, dite_eq_left hn, normalizedExtension, dite_eq_left hown]
      have hu : (fun Y => unitSpin (shiftedField V₁ (pairPoint g d 1 +
          inclL g d (flatMap g.Y (d+1) v - fieldCoord V₁)) Y) (hown Y)) =
          fun Y => unitSpin (v Y) (hv Y) := by
        funext Y
        apply Subtype.ext
        exact congrArg hat (congrFun (hshift V₁ 1 v) Y)
      rw [hu]
      have ht1 : (pairPoint g d 1 + inclL g d (flatMap g.Y (d+1) v - fieldCoord V₁)) none =
          1 := add_zero _
      rw [ht1, interpolate_one]
      rfl)
  refine ⟨⟨U, hIU, hfam⟩, fun t ht => ⟨hpoint t, ?_⟩, hend₀.1, hend₁.1, fun m label =>
    ⟨hend₀.2 m label, hend₁.2 m label⟩⟩
  rw [hpoint]
  obtain ⟨H, hH, hHb, hsum⟩ := (hint t ht.1 ht.2 N).2.1
  refine ⟨H, hH, hHb, fun x => le_trans (Finset.sum_le_sum fun y _ => ?_) (hsum x)⟩
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (mul_nonneg (hH x y).1 (sq_nonneg _))
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

end SigmaModel
