module

public import SigmaModel.Proofs.Stiff.RegularFamily.Chart
public import SigmaModel.Proofs.Stiff.Convexity.Spin
public import SigmaModel.Proofs.Stiff.Convexity.Blocks

/-! # Truncated terms of the potential in RegularFamily (P2:L2465–2472, P2:L2487–2489). -/

public section

open Set Filter SigmaModel.Compact SigmaModel.Stiff
open SigmaModel.CompactLocalCentres
open SigmaModel.ConditionalConvexity (cut_contDiff norm_cut_le siteL siteL_apply)

namespace SigmaModel.RegularFamily

noncomputable section

variable {g : Grid} {d : ℕ}

local notation "P" => (g.Y × Fin (d+1) → ℝ)
local notation "Z" => EuclidCoords g.X d

@[expose] def cutField (D : ConditionalData g d) (z : Z) : g.X → Amb d :=
  fun x => cutCoord D.trunc D.tests.τ (euclidSite z x)

@[expose] def familyQuad (D : ConditionalData g d) (V : Config g.Y (d+1))
    (E : Frame d g.X) (t : P) (z : Z) : ℝ :=
  D.quad (D.localFrame V E (read V t)) (euclidSite z)

@[expose] def familySites (D : ConditionalData g d) (V : Config g.Y (d+1))
    (E : Frame d g.X) (m : ℕ) (t : P) (z : Z) : ℝ :=
  ∑ x, let s := radialChord D.radial (euclidSite z x)
            (D.centreCoord (read V t) (D.localFrame V E (read V t)) x)
       penExtension D.tests D.penCut s + wallApprox D.tests D.wallCut m s / D.b

/-- The terms which read only truncated fine coordinates. -/
@[expose] def core (D : ConditionalData g d) (V : Config g.Y (d+1))
    (E : Frame d g.X) (N : Option ℕ) (t : P) (u : g.X → Amb d) : ℝ :=
  let v := read V t
  let f := D.localFrame V E v
  let q := fun x => spinAt (D.pred v x) (f x) (u x)
  normalizedExtension (fun s => D.incoming.U s + g.Wzero D.φ s v) q
    - D.quad f u + (∑ x, Real.log (1 - ‖u x‖^2)) / (2 * D.b) +
    if N.isSome then -Real.log (normalizedExtension (fun s => D.Z (s,v)) q) / D.b else 0

theorem family_decomposition {D : ConditionalData g d} {V : Config g.Y (d+1)}
    (S : LocalChart D V) (E : Frame d g.X) (N : Option ℕ) {t : P} (ht : t ∈ S.U) (z : Z) :
    D.ambientFamily V E N t z = core D V E N t (cutField D z) + familyQuad D V E t z +
      (match N with | none => 0 | some m => familySites D V E m t z) := by
  rw [S.ambientFamily_apply N ht]
  cases N <;> simp only [ConditionalData.family, ConditionalData.WM, ConditionalData.W,
    ConditionalData.J, Pi.add_apply, familyQuad, core, familySites, Option.isSome,
    Bool.false_eq_true, ↓reduceIte] <;> unfold ConditionalData.q cutField <;> ring

theorem cut_saturated (D : ConditionalData g d) (hτ : 0 < D.tests.τ) (z w : Z)
    (h : ∀ x, euclidSite z x = euclidSite w x ∨
     (D.tests.τ/16 < ‖euclidSite z x‖ ∧ D.tests.τ/16 < ‖euclidSite w x‖)) :
    cutField D z = cutField D w := by
  funext x
  rcases h x with h | ⟨h₁,h₂⟩
  · simp only [cutField, h]
  · have h₁' : (1/16 : ℝ) ≤ ‖euclidSite z x‖ / D.tests.τ := by
      rw [le_div_iff₀ hτ]; linarith
    have h₂' : (1/16 : ℝ) ≤ ‖euclidSite w x‖ / D.tests.τ := by
      rw [le_div_iff₀ hτ]; linarith
    simp only [cutField, cutCoord, D.trunc.zero _ h₁', D.trunc.zero _ h₂', zero_smul]

namespace LocalChart

variable {D : ConditionalData g d} {V : Config g.Y (d+1)} (S : LocalChart D V)

local notation "J" => (Set.prod S.U (univ : Set Z))

private theorem cut_smooth (hτ : 0 < D.tests.τ) (x : g.X) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : P × Z => cutField D p.2 x) :=
  (cut_contDiff D.trunc hτ).comp (((siteL x).contDiff).comp contDiff_snd)

theorem q_smooth (hτ : 0 < D.tests.τ) (hτ' : D.tests.τ < 1)
    {E : Frame d g.X} (hE : Stiff.IsFrame (D.pred V) E) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : P × Z => D.q (read V p.1)
      (D.localFrame V E (read V p.1)) p.2) J := by
  apply contDiffOn_pi.mpr
  intro x
  have hcut := (cut_smooth hτ x).contDiffOn (s := J)
  have hm : MapsTo (Prod.fst : P × Z → P) J S.U := fun _ h => h.1
  have hp := (S.pred_smooth x).comp contDiff_fst.contDiffOn hm
  have hr := S.frame_smooth hE x contDiff_fst.contDiffOn hcut hm
  have hsq : ∀ p : P × Z, 1 - ‖cutField D p.2 x‖^2 ≠ 0 := by
    intro p
    have h : ‖cutField D p.2 x‖ ≤ D.tests.τ/16 :=
      norm_cut_le D.trunc hτ (euclidSite p.2 x)
    have hlt : ‖cutField D p.2 x‖ < 1 := by linarith
    nlinarith [norm_nonneg (cutField D p.2 x)]
  exact (((contDiffOn_const.sub (hcut.norm_sq ℝ)).sqrt fun p _ => hsq p).smul hp).add hr

private theorem potential_smooth {E : Frame d g.X}
    (hq : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : P × Z => D.q (read V p.1)
      (D.localFrame V E (read V p.1)) p.2) J)
    (hU : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension D.incoming.U)
      (ambientChart (chart D.tests.τ)))
    (hdom : ∀ t ∈ S.U, ∀ z, ∃ q : Config g.X (d+1),
      (∀ x, (q x : Amb (d+1)) = D.q (read V t) (D.localFrame V E (read V t)) z x) ∧
      q ∈ chart D.tests.τ ∧ ∀ Y, g.mean D.φ q Y ≠ 0) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : P × Z => normalizedExtension
      (fun q => D.incoming.U q + g.Wzero D.φ q (read V p.1))
      (D.q (read V p.1) (D.localFrame V E (read V p.1)) p.2)) J := by
  let qv := fun p : P × Z => D.q (read V p.1) (D.localFrame V E (read V p.1)) p.2
  have hdom' (p : P × Z) (hp : p ∈ J) := hdom p.1 hp.1 p.2
  have hread : MapsTo qv J (ambientChart (chart D.tests.τ)) := by
    intro p hp
    obtain ⟨q, hq', hqc, _⟩ := hdom' p hp
    have he : qv p = fun x => (q x : Amb (d+1)) := funext fun x => (hq' x).symm
    rw [he]
    exact ambientChart_coe _ q hqc
  have hsU := hU.comp hq hread
  let mean := fun (Y : g.Y) (p : P × Z) => ∑ x, g.Q D.φ Y x • (qv p x)
  have hsMean (Y : g.Y) : ContDiffOn ℝ (⊤ : ℕ∞) (mean Y) J :=
    ContDiffOn.sum fun x _ => ((contDiffOn_pi.mp hq x).const_smul _)
  have hsHat (Y : g.Y) : ContDiffOn ℝ (⊤ : ℕ∞) (hat ∘ mean Y) J := by
    apply (S.isOpen.prod isOpen_univ).contDiffOn_iff.mpr
    intro p hp
    obtain ⟨q, hq', _, hnon⟩ := hdom' p hp
    have he : mean Y p = g.mean D.φ q Y := by
      unfold mean Grid.mean
      exact Finset.sum_congr rfl fun x _ => congrArg ((g.Q D.φ Y x) • ·) (hq' x).symm
    have hhat := CompactMinimumTools.hat_contDiffAt (show mean Y p ≠ 0 by rw [he]; exact hnon Y)
    exact hhat.comp p ((hsMean Y).contDiffAt ((S.isOpen.prod isOpen_univ).mem_nhds hp))
  have hsN : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : P × Z => ∑ Y, ‖(read V p.1 Y : Amb (d+1)) - hat (mean Y p)‖^2 / 2) J :=
    ContDiffOn.sum fun Y _ =>
      ((((read_smooth V Y).mono S.subset_fieldDomain).comp contDiff_fst.contDiffOn
        (fun (_ : P × Z) (h : _ ∈ J) => h.1)).sub (hsHat Y)).norm_sq ℝ |>.div_const 2
  apply (hsU.add hsN).congr
  intro p hp
  obtain ⟨q, hq', _, _⟩ := hdom' p hp
  have he : qv p = fun x => (q x : Amb (d+1)) := funext fun x => (hq' x).symm
  change normalizedExtension _ (qv p) = normalizedExtension _ (qv p) + _
  rw [he, normalizedExtension_coe, normalizedExtension_coe]
  simp only [Grid.Wzero, Grid.noiseChord, mean, he, Grid.mean]

/-- The spin chart maps into the domains of both the incoming energy and the history factor. -/
@[expose] def FineDomain (E : Frame d g.X) : Prop :=
  ∀ t ∈ S.U, ∀ z, ∃ q : Config g.X (d+1),
    (∀ x, (q x : Amb (d+1)) = D.q (read V t) (D.localFrame V E (read V t)) z x) ∧
    q ∈ chart (D.tests.τ/2) ∧ ∀ Y, g.mean D.φ q Y ≠ 0

private theorem history_smooth {E : Frame d g.X}
    (hq : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : P × Z => D.q (read V p.1)
      (D.localFrame V E (read V p.1)) p.2) J) (hτ : 0 < D.tests.τ)
    (hdom : S.FineDomain E) (hZ : Hist.SmoothOn D.Z D.HistoryDomain)
    (hpos : ∀ r ∈ D.HistoryDomain, 0 < D.Z r) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : P × Z => -Real.log (normalizedExtension
      (fun q => D.Z (q, read V p.1)) (D.q (read V p.1) (D.localFrame V E (read V p.1)) p.2)) /
        D.b) J := by
  let joint := fun (p : P × Z) => Sum.elim
    (D.q (read V p.1) (D.localFrame V E (read V p.1)) p.2)
    (fun Y => (read V p.1 Y : Amb (d+1)))
  have hj : ContDiffOn ℝ (⊤ : ℕ∞) joint J := by
    apply contDiffOn_pi.mpr
    intro a
    cases a with
    | inl x => exact contDiffOn_pi.mp hq x
    | inr Y =>
      exact ((read_smooth V Y).mono S.subset_fieldDomain).comp contDiff_fst.contDiffOn
        (fun (_ : P × Z) (h : _ ∈ J) => h.1)
  have hread (p : P × Z) (hp : p ∈ J) :
      ∃ q, joint p = (fun a => (joinState (q, read V p.1) a : Amb (d+1))) ∧
        (q, read V p.1) ∈ D.HistoryDomain ∧
        D.q (read V p.1) (D.localFrame V E (read V p.1)) p.2 = fun x => (q x : Amb (d+1)) := by
    obtain ⟨q, hq', hqc, _⟩ := hdom p.1 hp.1 p.2
    refine ⟨q, ?_, ⟨?_, ?_⟩, funext fun x => (hq' x).symm⟩
    · funext a
      cases a with
      | inl x => exact (hq' x).symm
      | inr Y => rfl
    · exact fun e => (hqc e).trans (by linarith)
    · exact fun e => (S.read_chart hp.1 e).trans (by linarith)
  have hMaps : MapsTo joint J (ambientChart (splitState ⁻¹' D.HistoryDomain)) := by
    intro p hp
    obtain ⟨q, he, hdom', _⟩ := hread p hp
    rw [he]
    exact ambientChart_coe _ _ hdom'
  have hL := (hZ.comp hj hMaps).log (fun p hp => ?_)
  · refine (hL.neg.div_const D.b).congr fun p hp => ?_
    obtain ⟨q, he, _, hq'⟩ := hread p hp
    change -Real.log (normalizedExtension _ (_) ) / D.b =
      -Real.log (normalizedExtension (D.Z ∘ splitState) (joint p)) / D.b
    rw [he, hq', normalizedExtension_coe, normalizedExtension_coe]
    rfl
  · obtain ⟨q, he, hdom', _⟩ := hread p hp
    change normalizedExtension (D.Z ∘ splitState) (joint p) ≠ 0
    rw [he, normalizedExtension_coe]
    exact (hpos _ hdom').ne'

theorem core_smooth {E : Frame d g.X} (hE : Stiff.IsFrame (D.pred V) E)
    (N : Option ℕ) (hτ : 0 < D.tests.τ) (hτ' : D.tests.τ < 1)
    (hdom : S.FineDomain E)
    (hU : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension D.incoming.U)
      (ambientChart (chart D.tests.τ)))
    (hZ : Hist.SmoothOn D.Z D.HistoryDomain) (hpos : ∀ r ∈ D.HistoryDomain, 0 < D.Z r) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : P × Z => core D V E N p.1 (cutField D p.2)) J := by
  have hq := S.q_smooth hτ hτ' hE
  have hm : MapsTo (Prod.fst : P × Z → P) J S.U := fun _ h => h.1
  have hr (x : g.X) := S.frame_smooth hE x contDiff_fst.contDiffOn
    (cut_smooth hτ x).contDiffOn hm
  have hquad : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : P × Z =>
      D.quad (D.localFrame V E (read V p.1)) (cutField D p.2)) J := by
    unfold ConditionalData.quad
    exact (ContDiffOn.sum fun x _ =>
      ContDiffOn.sum fun y _ => contDiffOn_const.mul ((hr x).inner ℝ (hr y))).div_const 2
  have ha : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : P × Z =>
      (∑ x, Real.log (1 - ‖cutField D p.2 x‖^2)) / (2 * D.b)) J := by
    apply ContDiffOn.div_const
    apply ContDiffOn.sum
    intro x _
    refine (contDiffOn_const.sub ((cut_smooth hτ x).contDiffOn.norm_sq ℝ)).log ?_
    intro p _
    have h : ‖cutField D p.2 x‖ ≤ D.tests.τ/16 := norm_cut_le D.trunc hτ (euclidSite p.2 x)
    have hlt : ‖cutField D p.2 x‖ < 1 := by linarith
    nlinarith [norm_nonneg (cutField D p.2 x)]
  have hU' := S.potential_smooth hq hU fun t ht z => by
    obtain ⟨q, hq', hchart, hmean⟩ := hdom t ht z
    exact ⟨q, hq', fun e => (hchart e).trans (by linarith), hmean⟩
  have hH := S.history_smooth hq hτ hdom hZ hpos
  cases N
  · exact (hU'.sub hquad).add ha |>.add contDiffOn_const
  · exact (hU'.sub hquad).add ha |>.add hH

end LocalChart

end
end SigmaModel.RegularFamily


