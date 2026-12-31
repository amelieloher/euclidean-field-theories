module

public import SigmaModel.Statements.Cal.SmoothingSteps
public import SigmaModel.Proofs.Cal.CancelLocalisation.Data
public import SigmaModel.Proofs.Cal.CancelLocalisation.Approx
public import SigmaModel.Proofs.Cal.CancelLocalisation.Recursion
public import SigmaModel.Proofs.Cal.CancelLocalisation.Patch
public import SigmaModel.Proofs.Stiff.ChainConditional

/-! # The derivative of the first localised test along a line

For `CalCancelFirstDerivative` (P2:L4904–4912): the first
test is an average of pinned integrals, each differentiated along a line of coarse fields. -/

public section

namespace SigmaModel.CalCancelFirstDerivative

open MeasureTheory Set Filter Compact Stiff Cal
open scoped RealInnerProductSpace Topology
open Classical

variable {d sL : ℕ} {sH sβ sD₀ : ℝ} {sR smesh : ℕ}

/-- The schedules with spins in dimension `d+1`. -/
abbrev sch (d sL : ℕ) (sH sβ sD₀ : ℝ) (sR smesh : ℕ) : Schedule :=
  ⟨d + 1, sL, sH, sβ, sD₀, sR, smesh⟩

variable {hs : (sch d sL sH sβ sD₀ sR smesh).Valid}

/-- The facts on one step of a chain which the derivative uses. -/
structure StepFacts (D : Chain (sch d sL sH sβ sD₀ sR smesh) hs) (r : Rules)
    (i : Fin (sch d sL sH sβ sD₀ sR smesh).J)
    (F : Frozen ((sch d sL sH sβ sD₀ sR smesh).grid hs true i) (d + 1)) : Prop where
  valid : r.Valid
  chain : r.ChainInput D
  smooth : F.Smooth
  t : F.t = r.t
  centres : (D.laws true).centres i = F.S
  law : ∀ Bl V a, Cal.pinned D r i Bl V a = pinnedLaw Bl F.φ F.t F.b F.U F.S F.Z V a
  disk : ∀ V ∈ levelSupport D r.t true i.succ,
    ∀ q : Config ((sch d sL sH sβ sD₀ sR smesh).grid hs true i).X (d + 1),
    (∀ x, residualChord q (F.S V) x ≤ 2 * r.t.σ) → q ∈ chart r.t.τ
  pos : ∀ Bl, ∀ V ∈ levelSupport D r.t true i.succ, ∀ a, pinnedAdmissible Bl r.t F.S V a →
    0 < ∫ u, pinnedWeight Bl F.φ F.t F.b F.U F.S F.Z V a u
      ∂productUnif (freeSites ((sch d sL sH sβ sD₀ sR smesh).grid hs true i) Bl) (d + 1)

variable {D : Chain (sch d sL sH sβ sD₀ sR smesh) hs} {r : Rules}
  {i : Fin (sch d sL sH sβ sD₀ sR smesh).J}
  {F : Frozen ((sch d sL sH sβ sD₀ sR smesh).grid hs true i) (d + 1)}

/-- Coarse fields with small chords stay good along a line. -/
theorem goodLine (h : StepFacts D r i F)
    (v w : ((sch d sL sH sβ sD₀ sR smesh).grid hs true i).Y → Amb (d + 1)) :
    GoodLine F v w {s | line v w s ∈ ambientChart (chart (min r.t.ε (r.t.τ / 2)))} := by
  have hτ : 0 < r.t.τ := h.valid.2.2.2.2.1.2.2.2.2.1
  let _ := (sch d sL sH sβ sD₀ sR smesh).levelNeZero hs true i.succ
  let _ : NeZero ((sch d sL sH sβ sD₀ sR smesh).grid hs true i).coarse :=
    (sch d sL sH sβ sD₀ sR smesh).levelNeZero hs true i.succ
  have hne : ∀ s, line v w s ∈ ambientChart (chart (min r.t.ε (r.t.τ / 2))) →
      ∀ Y, line v w s Y ≠ 0 := fun s hs' => hs'.1
  refine ⟨(isOpen_ambientChart_chart _).preimage contDiff_line.continuous, hne, fun s hs' => ?_⟩
  set V := units (line v w s) (hne s hs') with hV
  have hc : V ∈ (chart (min r.t.ε (r.t.τ / 2)) :
      Set (Config ((sch d sL sH sβ sD₀ sR smesh).grid hs true i).Y (d + 1))) :=
    (mem_ambientChart_iff (hne s hs')).1 hs'
  have hsupp : V ∈ levelSupport D r.t true i.succ :=
    CalCancelLocalisation.mem_levelSupport_of_chord h.valid h.chain i.succ V fun e => (hc e).le
  refine ⟨?_, fun q hq => ?_⟩
  · rw [h.t]
    intro e
    refine (hc e).trans_le ((min_le_right _ _).trans ?_)
    linarith
  · rw [h.t] at hq ⊢
    exact h.disk V hsupp q hq

/-- A patch about a site of a block has all its sites in the blocks about that block. -/
theorem ball_subset_free (g : Grid) (hg : g.Legal) (hL : 10 ≤ g.L) (x : g.X) (y : g.Y)
    (hx : g.index x = y) {m : ℕ} (hm : 40 ≤ m) (z : g.X) (hz : z ∈ Compact.ball x m) :
    z ∈ freeSites g (Compact.ball y (m / 2)) := by
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
  refine CalCancelLocalisation.mem_ball_of_siteDist_le ?_
  have h1 := GluedGeometry.mul_siteDist_index_le g hg x z
  have h2 : @siteDist g.fine g.fine x z ≤ 2 * m :=
    ChainConditional.siteDist_le_of_mem_ball (x := x) hz
  have h3 : siteDist (g.index x) (g.index z) ≤ m / 5 + 2 := by
    have h5 := Nat.mul_le_mul_right (siteDist (g.index x) (g.index z) - 2) hL
    rw [Nat.mul_sub, Nat.mul_sub] at h5
    omega
  rw [hx] at h3
  rw [Bg.PathGeometry.dist_comm (g.index z) y]
  exact h3.trans (by omega)

/-- The free sites of a set of blocks are at most a fixed multiple of it. -/
theorem card_free_le (g : Grid) (hg : g.Legal) (Bl : Finset g.Y) :
    (freeSites g Bl).card ≤ (g.L + 1) ^ 2 * Bl.card := by
  classical
  have h : freeSites g Bl ⊆ Bl.biUnion g.block := by
    intro x hx
    refine Finset.mem_biUnion.2 ⟨g.index x, (Finset.mem_filter.1 hx).2, ?_⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
  refine (Finset.card_le_card h).trans (Finset.card_biUnion_le.trans ?_)
  refine (Finset.sum_le_card_nsmul Bl (fun Y => (g.block Y).card) _ fun Y _ =>
    CalPinnedBoundarySum.card_block_le g hg Y).trans ?_
  rw [smul_eq_mul, mul_comm]

section Mean

variable {l : ℕ} {S : SmoothTests (sch d sL sH sβ sD₀ sR smesh) l}
  {i₀ i₁ : Fin ((sch d sL sH sβ sD₀ sR smesh).J + 1)} {m : ℕ} {ε B C c : ℝ} {P : ℕ}
  {FF : TensorTests (sch d sL sH sβ sD₀ sR smesh) l}

/-- The localised test of the first step is differentiable along a line, with the bound of the
pinned integrals. -/
theorem exists_deriv_mean {N : ℕ} (h : StepFacts D r i F)
    (J : Jets ((sch d sL sH sβ sD₀ sR smesh).grid hs true i) d F)
    (K : Blocks ((sch d sL sH sβ sD₀ sR smesh).grid hs true i) d F N) {E : ℝ} (hE0 : 0 ≤ E)
    (hE₁ : ∀ o : ((sch d sL sH sβ sD₀ sR smesh).grid hs true i).X,
      ∑ y, Real.exp (-J.κ * siteDist o y) ≤ E)
    (hE₂ : ∀ o : ((sch d sL sH sβ sD₀ sR smesh).grid hs true i).Y,
      ∑ y, Real.exp (-J.χ * siteDist o y) ≤ E)
    (hE₃ : ∀ o : ((sch d sL sH sβ sD₀ sR smesh).grid hs true i).Y,
      ∑ y, Real.exp (-J.α * siteDist o y) ≤ E)
    (hb : 1 ≤ F.b) (hT : TestBounds D r l i₀ i₁ B C c P FF) (hgeo : S.Geometry i₀ i₁ m)
    (hi : i.castSucc = i₀) (hi1 : i.succ ≤ i₁) (hε : 0 < ε)
    (hκ : 3 * ε ≤ min r.t.ε (r.t.τ / 2) / 2) (hm : 40 ≤ m) (hB : 0 ≤ B)
    (hL : 10 ≤ ((sch d sL sH sβ sD₀ sR smesh).grid hs true i).L)
    (y : ((sch d sL sH sβ sD₀ sR smesh).grid hs true i).Y) {Pm : ℝ}
    (hPm : patchConst J E N (Compact.ball y (m / 2)).card
      (freeSites ((sch d sL sH sβ sD₀ sR smesh).grid hs true i) (Compact.ball y (m / 2))).card
      (1 + 2 * m) ≤ Pm)
    (V : Level (sch d sL sH sβ sD₀ sR smesh) true i.succ)
    (hV : cancelGood i.succ y m ε V)
    (w : (sch d sL sH sβ sD₀ sR smesh).LevelSite true i.succ → Amb (d + 1))
    (hw : ∀ z, ⟪(V z : Amb (d + 1)), w z⟫ = 0 ∧ ‖w z‖ ≤ 1 + siteDist z y)
    (Vs : ℝ → Level (sch d sL sH sβ sD₀ sR smesh) true i.succ)
    (hVs : ∀ s z, (Vs s z : Amb (d + 1)) = hat ((V z : Amb (d + 1)) + s • w z))
    (x : (sch d sL sH sβ sD₀ sR smesh).LevelSite true i.castSucc)
    (hx : ((sch d sL sH sβ sD₀ sR smesh).grid hs true i).index x = y) :
    ∃ Dx : Tensor (d + 1) l, ‖Dx‖ ≤ 2 * B * Pm ∧ HasDerivAt (fun s => ∫ q,
      (if cancelGood i.castSucc x m (ε / 3) q then
        FF i.castSucc x (q ∘ S.retraction i.castSucc x) else 0)
      ∂pinned D r i (Compact.ball y (m / 2)) (Vs s ∘ S.retraction i.succ y)
        (fun z => (D.laws true).centres i (Vs s ∘ S.retraction i.succ y) z.val)) Dx 0 := by
  let g := (sch d sL sH sβ sD₀ sR smesh).grid hs true i
  let _ := (sch d sL sH sβ sD₀ sR smesh).levelNeZero hs true i.succ
  let _ := (sch d sL sH sβ sD₀ sR smesh).levelNeZero hs true i.castSucc
  let _ : NeZero g.fine := (sch d sL sH sβ sD₀ sR smesh).levelNeZero hs true i.castSucc
  let _ : NeZero g.coarse := (sch d sL sH sβ sD₀ sR smesh).levelNeZero hs true i.succ
  have hleg : g.Legal := K.legal
  have hle : i₀ ≤ i.castSucc := hi.symm.le
  have hle1 : i.castSucc ≤ i₁ := Fin.castSucc_lt_succ.le.trans hi1
  set κ0 := min r.t.ε (r.t.τ / 2) with hκ0
  have hκpos : 0 < κ0 := by linarith
  set retr := S.retraction i.succ y with hretr
  have hg1 := hgeo i.succ (hle.trans Fin.castSucc_lt_succ.le) hi1 y
  have hin : ∀ z, retr z ∈ Compact.ball y m := fun z => (hg1 z).1
  set v' : g.Y → Amb (d + 1) := fun z => (V (retr z) : Amb (d + 1)) with hv'
  set w' : g.Y → Amb (d + 1) := fun z => w (retr z) with hw'
  set I : Set ℝ := {s | line v' w' s ∈ ambientChart (chart κ0)} with hI
  have Ln : GoodLine F v' w' I := goodLine h v' w'
  have hv1 : ∀ z, ‖v' z‖ = 1 := fun z => norm_eq_of_mem_sphere (V (retr z))
  have hvne : ∀ z, v' z ≠ 0 := fun z => coe_nonzero (V ∘ retr) z
  set V0 : Config g.Y (d + 1) := V ∘ retr with hV0
  have hV0c : ∀ e, chord V0 e ≤ 3 * ε :=
    CalCancelLocalisation.chord_retract hin (fun z z' => (hg1 z).2.2 z') (by positivity) hV
  have hunit0 : units v' hvne = V0 := units_coe V0
  have h0 : (0 : ℝ) ∈ I := by
    have hl0 : line v' w' 0 = v' := by
      funext z
      rw [line, zero_smul, add_zero]
    change line v' w' 0 ∈ ambientChart (chart κ0)
    rw [hl0, mem_ambientChart_iff hvne, hunit0]
    exact fun e => (hV0c e).trans_lt (by linarith)
  have hsupp0 : V0 ∈ levelSupport D r.t true i.succ :=
    CalCancelLocalisation.mem_levelSupport_of_chord h.valid h.chain i.succ V0 fun e =>
      (hV0c e).trans (by linarith)
  set G : Config g.X (d + 1) → Tensor (d + 1) l := fun q =>
    if cancelGood i.castSucc x m (ε / 3) q then
      FF i.castSucc x (q ∘ S.retraction i.castSucc x) else 0 with hG
  have hF := hT i.castSucc hle hle1 x
  have hg2 := hgeo i.castSucc hle hle1 x
  have hin2 : ∀ z, S.retraction i.castSucc x z ∈ Compact.ball x m := fun z => (hg2 z).1
  have hGm : StronglyMeasurable G := by
    have h2 : Measurable fun q : Config g.X (d + 1) => q ∘ S.retraction i.castSucc x :=
      Measurable.of_eval fun z => measurable_pi_apply (S.retraction i.castSucc x z)
    have h3 : Measurable G :=
      Measurable.ite (CalCancelLocalisation.measurableSet_cancelGood hs i.castSucc x m (ε / 3))
        (hF.1.comp h2) measurable_const
    exact h3.stronglyMeasurable
  have hGb : ∀ q, ‖G q‖ ≤ B := fun q => by
    by_cases hq : cancelGood i.castSucc x m (ε / 3) q
    · rw [hG]
      dsimp only
      rw [ite_eq_left hq]
      refine (hF.2.1 _ ?_).1
      refine CalCancelLocalisation.mem_levelSupport_of_chord h.valid h.chain i.castSucc _
        fun e => ?_
      refine (CalCancelLocalisation.chord_retract hin2 (fun z z' => (hg2 z).2.2 z') hε.le
        (fun e h1 h2 => (hq e h1 h2).trans_eq (by ring)) e).trans ?_
      linarith
    · rw [hG]
      dsimp only
      rw [ite_eq_right hq, norm_zero]
      exact hB
  have hfree := ball_subset_free g hleg hL x y hx hm
  have hGloc : ∀ q q' : Config g.X (d + 1),
      (∀ z ∈ freeSites g (Compact.ball y (m / 2)), q z = q' z) → G q = G q' := by
    intro q q' hq
    have hq' : ∀ z ∈ Compact.ball x m, q z = q' z := fun z hz => hq z (hfree z hz)
    have hiff : cancelGood i.castSucc x m (ε / 3) q ↔ cancelGood i.castSucc x m (ε / 3) q' := by
      refine forall_congr' fun e => forall_congr' fun h1 => forall_congr' fun h2 => ?_
      unfold chord
      rw [hq' _ h1, hq' _ h2]
    have hc : q ∘ S.retraction i.castSucc x = q' ∘ S.retraction i.castSucc x :=
      funext fun z => hq' _ (hin2 z)
    rw [hG]
    dsimp only
    by_cases h1 : cancelGood i.castSucc x m (ε / 3) q
    · rw [ite_eq_left h1, ite_eq_left (hiff.1 h1), hc]
    · rw [ite_eq_right h1, ite_eq_right (mt hiff.2 h1)]
  have hH : ∀ z, ‖w' z‖ ≤ 1 + 2 * (m : ℝ) := by
    intro z
    refine (hw (retr z)).2.trans ?_
    have h1 : siteDist (retr z) y ≤ 2 * m :=
      (Bg.PathGeometry.dist_comm _ _).trans_le
        (ChainConditional.siteDist_le_of_mem_ball (x := y) (hin z))
    have h2 : (siteDist (retr z) y : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast h1
    linarith
  have hunit : ∀ s (hs' : s ∈ I), units (line v' w' s) (Ln.ne s hs') = Vs s ∘ retr := by
    intro s hs'
    funext z
    exact Subtype.ext (hVs s (retr z)).symm
  have hpos : ∀ s (hs' : s ∈ I), s = 0 →
      0 < ∫ u, pinnedWeight (Compact.ball y (m / 2)) F.φ F.t F.b F.U F.S F.Z
        (units (line v' w' s) (Ln.ne s hs'))
        (fun z => F.S (units (line v' w' s) (Ln.ne s hs')) z.val) u
        ∂productUnif (freeSites g (Compact.ball y (m / 2))) (d + 1) := by
    intro s hs' hs0
    have e : units (line v' w' s) (Ln.ne s hs') = V0 := by
      rw [← hunit0]
      funext z
      refine Subtype.ext (congrArg hat ?_)
      rw [line, hs0, zero_smul, add_zero]
    rw [e]
    refine h.pos _ V0 hsupp0 _ fun z => ?_
    rw [sub_self, norm_zero]
    have hσ := h.smooth.σ_pos
    rw [h.t] at hσ
    linarith
  obtain ⟨Dx, hD, hDn⟩ := exists_hasDerivAt_pinned (B := Compact.ball y (m / 2)) h.smooth J K Ln
    h0 hv1 (fun z => (hw (retr z)).1) (H := 1 + 2 * (m : ℝ)) (by positivity) hH hE0 hE₁ hE₂ hE₃
    hb (G := G) hGm (M := B) hGb hGloc hpos
    (Φ := fun s => ∫ q, G q ∂pinned D r i (Compact.ball y (m / 2)) (Vs s ∘ retr)
      (fun z => (D.laws true).centres i (Vs s ∘ retr) z.val))
    fun s hs' => by
      rw [h.law, h.centres, hunit s hs']
      rfl
  exact ⟨Dx, hDn.trans (mul_le_mul_of_nonneg_left hPm (by positivity)), hD⟩

end Mean

end SigmaModel.CalCancelFirstDerivative
