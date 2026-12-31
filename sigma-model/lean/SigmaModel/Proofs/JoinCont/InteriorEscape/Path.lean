module

public import SigmaModel.Statements.JoinCont.Escape
public import SigmaModel.Proofs.Geom.Mobius.Smooth
public import Mathlib.Analysis.Calculus.MeanValue

/-! # The Möbius path of maps, for `JoinContInteriorEscape`
A Lipschitz path of half-space parameters starting at `(0, 1)` gives a homotopy of the fields
obtained by acting inside the disk of radius `r`, where the field is north on a collar of the
circle of radius `r` (P2:L4094–4127, C3).
-/

public section

open Set Topology

namespace SigmaModel.JoinContInteriorEscape

/-- The action as one function of the parameter and the spin. -/
private noncomputable def act (z : (E2 × ℝ) × Amb 3) : Amb 3 :=
  halfSpaceMobius z.1.1 z.1.2 z.2

/-- The set on which the action is smooth. -/
private def actDomain : Set ((E2 × ℝ) × Amb 3) :=
  {z | halfSpaceMobiusDenom z.1.1 z.1.2 z.2 ≠ 0}

private theorem isOpen_actDomain : IsOpen actDomain := HalfSpaceMobiusSmooth.proof.1

private theorem mem_actDomain {q : E2 × ℝ} (hq : 0 < q.2) {w : Amb 3} (hw : ‖w‖ = 1) :
    (q, w) ∈ actDomain :=
  HalfSpaceMobiusSmooth.proof.2.1 q.1 q.2 ⟨w, by simpa using hw⟩ hq

private theorem contDiffOn_act : ContDiffOn ℝ 1 act actDomain :=
  HalfSpaceMobiusSmooth.proof.2.2.1.of_le (by exact_mod_cast le_top)

private theorem continuousOn_act : ContinuousOn act actDomain := contDiffOn_act.continuousOn

private theorem continuousOn_fderiv_act : ContinuousOn (fderiv ℝ act) actDomain :=
  contDiffOn_act.continuousOn_fderiv_of_isOpen isOpen_actDomain le_rfl

private theorem differentiableAt_act {z : (E2 × ℝ) × Amb 3} (hz : z ∈ actDomain) :
    DifferentiableAt ℝ act z :=
  (contDiffOn_act.contDiffAt (isOpen_actDomain.mem_nhds hz)).differentiableAt one_ne_zero

/-- The action fixes the north pole. -/
private theorem halfSpaceMobius_north (y : E2) (η : ℝ) :
    halfSpaceMobius y η joinNorth = joinNorth := by
  have h0 : (!₂[0, 0] : E2) = 0 := by
    ext i
    fin_cases i <;> rfl
  have h : halfSpaceMobiusDenom y η (EuclideanSpace.single 2 1) = 2 := by
    simp [halfSpaceMobiusDenom, h0]
  unfold joinNorth
  ext i
  fin_cases i <;> simp [halfSpaceMobius, h]

/-- The parameter `(0, 1)` acts as the identity. -/
private theorem halfSpaceMobius_zero_one (w : Amb 3) : halfSpaceMobius 0 1 w = w := by
  have h : halfSpaceMobiusDenom 0 1 w = 2 := by
    simp [halfSpaceMobiusDenom]
  ext i
  fin_cases i <;> simp [halfSpaceMobius, h]
  ring

/-- Uniform Lipschitz bound in the parameter, on a compact set of parameters. -/
private theorem exists_lipschitz {S : Set (E2 × ℝ)} (hS : IsCompact S) (hne : S.Nonempty)
    (hpos : S ⊆ joinHalfSpace) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ a ∈ S, ∀ b ∈ S, ∀ w : Amb 3, ‖w‖ = 1 →
      ‖act (a, w) - act (b, w)‖ ≤ M * dist a b := by
  obtain ⟨N, hN⟩ := hS.isBounded.exists_norm_le
  obtain ⟨c, ⟨z, hz, hzc⟩, hc⟩ := (hS.image continuous_snd).exists_isLeast (hne.image _)
  have hc0 : 0 < c := hzc ▸ hpos hz
  set B : Set (E2 × ℝ) := Metric.closedBall (0 : E2) N ×ˢ Icc c N with hB
  have hSB : S ⊆ B := fun a ha =>
    ⟨by simpa using (norm_fst_le a).trans (hN a ha), hc (mem_image_of_mem _ ha),
      (le_abs_self _).trans ((norm_snd_le a).trans (hN a ha))⟩
  have hBc : Convex ℝ B := (convex_closedBall _ _).prod (convex_Icc _ _)
  have hdom : B ×ˢ Metric.sphere (0 : Amb 3) 1 ⊆ actDomain := fun x hx =>
    mem_actDomain (hc0.trans_le hx.1.2.1) (by simpa using hx.2)
  obtain ⟨M, hM⟩ :=
    (((isCompact_closedBall (0 : E2) N).prod (isCompact_Icc (a := c) (b := N))).prod
      (isCompact_sphere (0 : Amb 3) 1)).exists_bound_of_continuousOn
      (continuousOn_fderiv_act.mono hdom)
  refine ⟨max M 0, le_max_right _ _, fun a ha b hb w hw => ?_⟩
  have hmem : ∀ q ∈ B, (q, w) ∈ B ×ˢ Metric.sphere (0 : Amb 3) 1 :=
    fun q hq => ⟨hq, by simpa using hw⟩
  have hd : ∀ q ∈ B, HasFDerivAt (fun q => act (q, w))
      ((fderiv ℝ act (q, w)).comp (.inl ℝ (E2 × ℝ) (Amb 3))) q := fun q hq =>
    HasFDerivAt.comp (g := act) (f := fun e => (e, w)) q
      (differentiableAt_act (hdom (hmem q hq))).hasFDerivAt (hasFDerivAt_prodMk_left q w)
  rw [dist_eq_norm]
  refine hBc.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun q hq => (hd q hq).hasFDerivWithinAt) (fun q hq => ?_) (hSB hb) (hSB ha)
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans
    ((hM _ (hmem q hq)).trans (le_max_left _ _))
  exact ContinuousLinearMap.norm_inl_le_one ℝ (E2 × ℝ) (Amb 3)

/-- Glue continuity on `[0, 1] × Ω` from two open pieces in space. -/
private theorem continuousOn_cover {X : Type*} [TopologicalSpace X] {f g h : ℝ × E2 → X}
    {Ω U V : Set E2} (hU : IsOpen U) (hV : IsOpen V) (hUV : Ω ⊆ U ∪ V)
    (hg : ContinuousOn g (Icc 0 1 ×ˢ (Ω ∩ U))) (hh : ContinuousOn h (Icc 0 1 ×ˢ (Ω ∩ V)))
    (efg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Ω, x ∈ U → f (t, x) = g (t, x))
    (efh : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Ω, x ∈ V → f (t, x) = h (t, x)) :
    ContinuousOn f (Icc 0 1 ×ˢ Ω) := by
  have key : ∀ (W : Set E2) (k : ℝ × E2 → X), IsOpen W →
      ContinuousOn k (Icc 0 1 ×ˢ (Ω ∩ W)) →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Ω, x ∈ W → f (t, x) = k (t, x)) →
      ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Ω, p.2 ∈ W → ContinuousWithinAt f (Icc 0 1 ×ˢ Ω) p := by
    intro W k hW hk e p hp hpW
    have hf : ContinuousOn f (Icc 0 1 ×ˢ (Ω ∩ W)) :=
      hk.congr fun q hq => e q.1 hq.1 q.2 hq.2.1 hq.2.2
    refine (hf p ⟨hp.1, hp.2, hpW⟩).mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (continuous_snd.continuousAt (hW.mem_nhds hpW))] with q hq hq'
    exact ⟨hq.1, hq.2, hq'⟩
  intro p hp
  rcases hUV hp.2 with hpU | hpV
  · exact key U g hU hg efg p hp hpU
  · exact key V h hV hh efh p hp hpV

/-- A Lipschitz parameter path from the identity gives a homotopy of the fields. -/
theorem mobiusHomotopy {R r H L : ℝ} {v : JoinContField}
    (hv : JoinContRegular R v)
    (hcol : ∃ d : ℝ, 0 < d ∧ ∀ x, |‖x‖ - r| < d → v x = joinNorth)
    {q : ℝ → E2 × ℝ} (hL : 0 ≤ L) (h0 : q 0 = (0, 1))
    (hq : ∀ t ∈ Icc (0 : ℝ) 1, q t ∈ joinHalfSpace)
    (hlip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (q s) (q t) ≤ L * |s - t|)
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, JoinContRegular R (joinMobiusInterior v r (q t)))
    (hE : ∀ t ∈ Icc (0 : ℝ) 1,
      joinContEnergy (joinMobiusInterior v r (q t)) (joinContDisk R) ≤ H) :
    JoinContHomotopy R (Metric.ball 0 r) H v (joinMobiusInterior v r (q 1))
      (fun t => joinMobiusInterior v r (q t)) := by
  obtain ⟨d, hd, hcol⟩ := hcol
  set U : Set E2 := {x | ‖x‖ < r + d} with hUdef
  set V : Set E2 := {x | r - d < ‖x‖} with hVdef
  have hU : IsOpen U := isOpen_lt continuous_norm continuous_const
  have hV : IsOpen V := isOpen_lt continuous_const continuous_norm
  have hUV : joinContRegion R ⊆ U ∪ V := fun x _ => by
    by_cases h : ‖x‖ < r + d
    · exact Or.inl h
    · exact Or.inr (show r - d < ‖x‖ by linarith [not_lt.1 h])
  -- near the disk the field is the action, near the exterior it is `v`
  have inU : ∀ (a : E2 × ℝ), ∀ x ∈ U, joinMobiusInterior v r a x = act (a, v x) := by
    intro a x hx
    by_cases h : ‖x‖ < r
    · simp [joinMobiusInterior, act, h]
    · have hx' : ‖x‖ < r + d := hx
      have e := hcol x (abs_lt.2 ⟨by linarith [not_lt.1 h], by linarith⟩)
      simp [joinMobiusInterior, act, h, e, halfSpaceMobius_north]
  have inV : ∀ (a : E2 × ℝ), ∀ x ∈ V, joinMobiusInterior v r a x = v x := by
    intro a x hx
    by_cases h : ‖x‖ < r
    · have hx' : r - d < ‖x‖ := hx
      have e := hcol x (abs_lt.2 ⟨by linarith, by linarith⟩)
      simp [joinMobiusInterior, h, e, halfSpaceMobius_north]
    · simp [joinMobiusInterior, h]
  have qc : ContinuousOn q (Icc 0 1) :=
    (LipschitzOnWith.of_dist_le_mul (K := ⟨L, hL⟩) hlip).continuousOn
  -- the pair of parameter and spin
  have zc : ContinuousOn (fun tx : ℝ × E2 => (q tx.1, v tx.2))
      (Icc 0 1 ×ˢ (joinContRegion R ∩ U)) :=
    (qc.comp continuousOn_fst fun _ h => h.1).prodMk
      (hv.1.continuousOn.comp continuousOn_snd fun _ h => h.2.1)
  have zm : MapsTo (fun tx : ℝ × E2 => (q tx.1, v tx.2))
      (Icc 0 1 ×ˢ (joinContRegion R ∩ U)) actDomain :=
    fun tx h => mem_actDomain (hq _ h.1) (hv.2 _ h.2.1)
  have dv : ContinuousOn (fderiv ℝ v) (joinContRegion R) :=
    hv.1.continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by norm_num)
  refine ⟨?_, rfl, fun t ht => ⟨hreg t ht, ?_, hE t ht⟩, ?_, ?_, ?_⟩
  · funext x
    simp [joinMobiusInterior, h0, halfSpaceMobius_zero_one]
  · intro x hx
    have h : ¬ ‖x‖ < r := by simpa using hx
    simp [joinMobiusInterior, h]
  · refine continuousOn_cover (g := fun tx => act (q tx.1, v tx.2)) (h := fun tx => v tx.2)
      hU hV hUV (continuousOn_act.comp zc zm) ?_ (fun t _ x _ hx => inU _ x hx)
      (fun t _ x _ hx => inV _ x hx)
    exact hv.1.continuousOn.comp continuousOn_snd fun _ h => h.2.1
  · refine continuousOn_cover
      (g := fun tx => (fderiv ℝ act (q tx.1, v tx.2)).comp
        ((0 : E2 →L[ℝ] E2 × ℝ).prod (fderiv ℝ v tx.2)))
      (h := fun tx => fderiv ℝ v tx.2) hU hV hUV ?_ ?_ ?_ ?_
    · refine (continuousOn_fderiv_act.comp zc zm).clm_comp ?_
      have h2 : ContinuousOn (fun tx : ℝ × E2 => fderiv ℝ v tx.2)
          (Icc 0 1 ×ˢ (joinContRegion R ∩ U)) :=
        dv.comp continuousOn_snd fun _ h => h.2.1
      exact (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp_continuousOn
        (continuousOn_const.prodMk h2)
    · exact dv.comp continuousOn_snd fun _ h => h.2.1
    · intro t ht x hx hxU
      have e : joinMobiusInterior v r (q t) =ᶠ[𝓝 x] fun x => act (q t, v x) :=
        (show EqOn _ _ U from fun y hy => inU _ y hy).eventuallyEq_of_mem (hU.mem_nhds hxU)
      have dvx : DifferentiableAt ℝ v x :=
        (hv.1.contDiffAt (Metric.isOpen_ball.mem_nhds hx)).differentiableAt two_ne_zero
      exact e.fderiv_eq.trans (HasFDerivAt.comp (g := act) (f := fun x => (q t, v x)) x
        (differentiableAt_act (mem_actDomain (hq t ht) (hv.2 x hx))).hasFDerivAt
        ((hasFDerivAt_const (q t) x).prodMk dvx.hasFDerivAt)).fderiv
    · intro t _ x _ hx
      exact ((show EqOn (joinMobiusInterior v r (q t)) v V from
        fun y hy => inV _ y hy).eventuallyEq_of_mem (hV.mem_nhds hx)).fderiv_eq
  · obtain ⟨M, hM, hlipM⟩ := exists_lipschitz (isCompact_Icc.image_of_continuousOn qc)
      ((nonempty_Icc.2 zero_le_one).image q) (image_subset_iff.2 hq)
    refine ⟨M * L, mul_nonneg hM hL, fun s hs t ht x hx => ?_⟩
    by_cases h : ‖x‖ < r
    · have := hlipM _ (mem_image_of_mem q hs) _ (mem_image_of_mem q ht) (v x) (hv.2 x hx)
      simp only [joinMobiusInterior, h, ite_true]
      refine this.trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hlip s hs t ht) hM
    · simp only [joinMobiusInterior, h, ite_false, sub_self, norm_zero]
      positivity

end SigmaModel.JoinContInteriorEscape
