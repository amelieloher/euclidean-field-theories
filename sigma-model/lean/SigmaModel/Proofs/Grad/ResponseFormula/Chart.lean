module

public import SigmaModel.Proofs.Grad.CoordinateMoments.Potential
public import SigmaModel.Proofs.Stiff.RegularFamily.Family
public import SigmaModel.Proofs.Grad.ResponseFormula.Convex

/-!
# GradResponseFormula: the conditional potential on a local chart of the coarse field
Near the base field the potential in the transported frames is a smooth parameter family of
strongly convex potentials, and the observable read in the same frames is a parameter test
(P2:L3141–3145, with L2465 and L2643). The family comes from `Stiff.RegularFamily`; here the
chart is shrunk around the base field so that strong convexity, known at the base field only,
persists.
-/

public section

open Set Filter MeasureTheory SigmaModel.Compact SigmaModel.Stiff SigmaModel.Grad
open SigmaModel.RegularFamily SigmaModel.CompactLocalCentres
open SigmaModel.ConditionalConvexity (norm_cut_le cut_contDiff siteL)
open SigmaModel.GradCoordinateMoments (Field localFrame_self)
open scoped Topology

namespace SigmaModel.GradResponseFormula

variable {g : Grid} {d : ℕ}

/-- The data with a trivial history factor and centres at the prediction. Neither enters the
regular potential; they only feed the inputs of the smooth family. -/
private noncomputable def patched (D : ConditionalData g d) : ConditionalData g d := by
  classical
  exact { D with
    Z := fun _ => 1
    centres := fun V' x => if h : g.predict D.φ D.incoming.K V' x ≠ 0 then
      unitSpin _ h else D.centres V' x }

local notation "P" => (g.Y × Fin (d+1) → ℝ)
local notation "Z" => EuclidCoords g.X d

private def restrict {D : ConditionalData g d} {V : Config g.Y (d+1)} (S : LocalChart D V)
    (U : Set P) (hU : IsOpen U) (hm : fieldCoord V ∈ U) (hs : U ⊆ S.U) : LocalChart D V :=
  ⟨U, hU, hm, hs.trans S.subset_fieldDomain, fun t ht => S.predict_ne t (hs ht),
    fun t ht => S.transport_ne t (hs ht)⟩

/-- The observable in the transported frames. -/
@[expose] noncomputable def chartTest (D : ConditionalData g d) (V : Config g.Y (d+1))
    (E : Frame d g.X) (F : Config g.X (d+1) → ℝ) (t : P) (z : Z) : ℝ :=
  normalizedExtension F (D.q (read V t) (D.localFrame V E (read V t)) z)

private theorem cut_compact (D : ConditionalData g d) (hτ : 0 < D.tests.τ) :
    IsCompact (Set.pi univ fun _ : g.X =>
      range (cutCoord D.trunc D.tests.τ : Amb d → Amb d)) := by
  refine isCompact_univ_pi fun _ => ?_
  refine HasCompactSupport.isCompact_range ?_ (cut_contDiff D.trunc hτ).continuous
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Amb d) (D.tests.τ / 16))
    fun w hw => ?_
  rw [mem_closedBall_zero_iff, not_le] at hw
  have h : (1/16 : ℝ) ≤ ‖w‖ / D.tests.τ := by
    rw [le_div_iff₀ hτ]
    linarith
  rw [cutCoord, D.trunc.zero _ h, zero_smul]

/-- A truncated spin in an isometric frame is a unit vector. -/
private theorem norm_q_eq_one {D : ConditionalData g d} {V : Config g.Y (d+1)}
    {E : Frame d g.X} (hE : Stiff.IsFrame (D.pred V) E) (hτ : 0 < D.tests.τ)
    (hτ1 : D.tests.τ < 1) (z : Z) (x : g.X) : ‖D.q V E z x‖ = 1 := by
  obtain ⟨hT, ⟨e, he⟩, horth⟩ := hE x
  have hsmall : ‖cutField D z x‖ ≤ 1 := by
    have h1 : ‖cutField D z x‖ ≤ D.tests.τ/16 := norm_cut_le D.trunc hτ (euclidSite z x)
    linarith
  change ‖spinAt (D.pred V x) (E x) (cutField D z x)‖ = 1
  have ho : inner ℝ (D.pred V x) (e (cutField D z x)) = 0 := by
    have := horth (cutField D z x)
    rwa [he] at this
  rw [spinAt, he]
  have hsq : ‖Real.sqrt (1 - ‖cutField D z x‖^2) • D.pred V x + e (cutField D z x)‖^2 = 1 := by
    have h1 : 0 ≤ 1 - ‖cutField D z x‖^2 := by
      nlinarith [norm_nonneg (cutField D z x)]
    rw [norm_add_sq_real, norm_smul, real_inner_smul_left, ho, mul_zero, mul_zero, add_zero,
      hT, mul_one, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt h1, e.norm_map]
    ring
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp hsq

/-- Near the base field every configuration read in the transported frames stays in the
chart, with nonzero block means. -/
private theorem fine_nhds {D : ConditionalData g d} {V : Config g.Y (d+1)} {E : Frame d g.X}
    (h : Field D V E) (S : LocalChart D V)
    (hmid : ∀ z, D.q V E z ∈ ambientChart (chart (D.tests.τ/2))) :
    ∀ᶠ t in 𝓝 (fieldCoord V), t ∈ S.U ∧ ∀ z : Z, ∃ q : Config g.X (d+1),
      (∀ x, (q x : Amb (d+1)) = D.q (read V t) (D.localFrame V E (read V t)) z x) ∧
      q ∈ chart (D.tests.τ/2) ∧ ∀ Y, g.mean D.φ q Y ≠ 0 := by
  have hτ := h.tau_pos
  let K : Set (g.X → Amb d) := Set.pi univ fun _ => range (cutCoord D.trunc D.tests.τ)
  let Q : P × (g.X → Amb d) → g.X → Amb (d+1) := fun p x =>
    spinAt (D.pred (read V p.1) x) (D.localFrame V E (read V p.1) x) (p.2 x)
  let J : Set (P × (g.X → Amb d)) := S.U ×ˢ univ
  have hJ : IsOpen J := S.isOpen.prod isOpen_univ
  have hQ : ContinuousOn Q J := by
    refine continuousOn_pi.mpr fun x => ?_
    have hm : MapsTo (Prod.fst : P × (g.X → Amb d) → P) J S.U := fun _ hp => hp.1
    have hz : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : P × (g.X → Amb d) => p.2 x) J :=
      ((contDiff_apply ℝ (Amb d) x).comp contDiff_snd).contDiffOn
    have hp := ((S.pred_smooth x).comp contDiff_fst.contDiffOn hm).continuousOn
    have hr := (S.frame_smooth h.frame x contDiff_fst.contDiffOn hz hm).continuousOn
    exact (((continuousOn_const.sub (hz.continuousOn.norm.pow 2)).sqrt).smul hp).add hr
  let G : Set (P × (g.X → Amb d)) := J ∩ Q ⁻¹' ambientChart (chart (D.tests.τ/2))
  have hG : IsOpen G :=
    hQ.isOpen_inter_preimage hJ (isOpen_ambientChart _ (isOpen_chart _))
  let M : g.Y → P × (g.X → Amb d) → Amb (d+1) := fun Y p => ∑ x, g.Q D.φ Y x • Q p x
  have hM (Y : g.Y) : ContinuousOn (M Y) G :=
    continuousOn_finsetSum _ fun x _ =>
      ((continuousOn_pi.mp (hQ.mono inter_subset_left)) x).const_smul (g.Q D.φ Y x)
  let W : Set (P × (g.X → Amb d)) := ⋂ Y : g.Y, G ∩ M Y ⁻¹' {0}ᶜ
  have hW : IsOpen W := isOpen_iInter_of_finite fun Y =>
    (hM Y).isOpen_inter_preimage hG isOpen_compl_singleton
  have hbase (ζ : g.X → Amb d) (hζ : ζ ∈ K) : (fieldCoord V, ζ) ∈ G ∩ W := by
    have hu (x : g.X) : ∃ u, cutCoord D.trunc D.tests.τ u = ζ x := hζ x (mem_univ x)
    choose u hu using hu
    let z : Z := fun c => u c.1 c.2
    have hQz : Q (fieldCoord V, ζ) = D.q V E z := by
      funext x
      change spinAt (D.pred (read V (fieldCoord V)) x)
        (D.localFrame V E (read V (fieldCoord V)) x) (ζ x) = _
      rw [read_base, localFrame_self h, ← hu x]
      rfl
    have hGm : (fieldCoord V, ζ) ∈ G := by
      refine ⟨⟨S.base_mem, trivial⟩, ?_⟩
      change Q (fieldCoord V, ζ) ∈ ambientChart (chart (D.tests.τ/2))
      rw [hQz]
      exact hmid z
    refine ⟨hGm, mem_iInter.mpr fun Y => ⟨hGm, ?_⟩⟩
    have hn (x : g.X) : (D.q V E z x) ∈ Metric.sphere (0 : Amb (d+1)) 1 :=
      mem_sphere_zero_iff_norm.mpr (h.unit z x)
    let w : Config g.X (d+1) := fun x => ⟨_, hn x⟩
    have hmean := (h.inside z w fun _ => rfl).2 Y
    change M Y (fieldCoord V, ζ) ≠ 0
    have : M Y (fieldCoord V, ζ) = g.mean D.φ w Y := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hQz]
    rwa [this]
  have hev : ∀ᶠ t in 𝓝 (fieldCoord V), ∀ ζ ∈ K, (t, ζ) ∈ G ∩ W := by
    refine (cut_compact D hτ).eventually_forall_of_forall_eventually fun ζ hζ => ?_
    exact (hG.inter hW).mem_nhds (hbase ζ hζ)
  filter_upwards [hev, S.isOpen.mem_nhds S.base_mem] with t ht htU
  refine ⟨htU, fun z => ?_⟩
  have hz : cutField D z ∈ K := fun x _ => ⟨euclidSite z x, rfl⟩
  obtain ⟨hGm, hWm⟩ := ht _ hz
  have hq : Q (t, cutField D z) = D.q (read V t) (D.localFrame V E (read V t)) z := rfl
  have hnorm (x : g.X) : ‖D.q (read V t) (D.localFrame V E (read V t)) z x‖ = 1 :=
    norm_q_eq_one (S.frame h.frame htU) hτ h.tau_lt z x
  have hsph (x : g.X) : D.q (read V t) (D.localFrame V E (read V t)) z x ∈
      Metric.sphere (0 : Amb (d+1)) 1 := mem_sphere_zero_iff_norm.mpr (hnorm x)
  let q : Config g.X (d+1) := fun x => ⟨_, hsph x⟩
  refine ⟨q, fun _ => rfl, ?_, fun Y => ?_⟩
  · have hmem : Q (t, cutField D z) ∈ ambientChart (chart (D.tests.τ/2)) := hGm.2
    rw [hq] at hmem
    obtain ⟨hn, hc⟩ := hmem
    have e : (fun x => unitSpin (D.q (read V t) (D.localFrame V E (read V t)) z x) (hn x)) =
        q := by
      refine funext fun x => Subtype.ext ?_
      change hat (D.q (read V t) (D.localFrame V E (read V t)) z x) = _
      rw [hat, hnorm x, inv_one, one_smul]
    rwa [e] at hc
  · exact (mem_iInter.mp hWm Y).2

/-- The observable is a parameter test on a chart whose configurations stay in the domain. -/
private theorem chart_test {D : ConditionalData g d} {V : Config g.Y (d+1)} {E : Frame d g.X}
    (h : Field D V E) (hd : 0 < d) (S : LocalChart D V)
    (hdom : ∀ t ∈ S.U, ∀ z, D.q (read V t) (D.localFrame V E (read V t)) z ∈
      ambientChart (chart D.tests.τ))
    {F : Config g.X (d+1) → ℝ}
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension F) (ambientChart (chart D.tests.τ))) :
    EuclidParamTest S.U (chartTest D V E F) := by
  have hτ := h.tau_pos
  have hq := S.q_smooth hτ h.tau_lt h.frame
  have hmaps : MapsTo (fun p : P × Z => D.q (read V p.1)
      (D.localFrame V E (read V p.1)) p.2) (Set.prod S.U univ)
      (ambientChart (chart D.tests.τ)) := fun p hp => hdom p.1 hp.1 p.2
  have hf : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (chartTest D V E F))
      (S.U ×ˢ univ) := hF.comp hq hmaps
  refine ⟨S.isOpen, hf, fun t ht => ?_⟩
  obtain ⟨s, hs, hsU⟩ := Metric.isOpen_iff.mp S.isOpen t ht
  have hcs : Metric.closedBall t (s/2) ⊆ S.U :=
    (Metric.closedBall_subset_ball (half_lt_self hs)).trans hsU
  refine ⟨s/2, half_pos hs, Metric.ball_subset_closedBall.trans hcs, fun J => ?_⟩
  have hsat : ∀ u ∈ S.U, ∀ z w : Z, (∀ x, euclidSite z x = euclidSite w x ∨
      (D.tests.τ / 16 < ‖euclidSite z x‖ ∧ D.tests.τ / 16 < ‖euclidSite w x‖)) →
      chartTest D V E F u z = chartTest D V E F u w := by
    intro u _ z w hzw
    have hc := cut_saturated D hτ z w hzw
    refine congrArg (normalizedExtension F) (funext fun x => ?_)
    change spinAt _ _ (cutField D z x) = spinAt _ _ (cutField D w x)
    rw [hc]
  obtain ⟨C, hC, hb⟩ := saturated_iterated_bound (F := chartTest D V E F)
    (show 0 ≤ D.tests.τ / 16 by linarith) hd S.isOpen (isCompact_closedBall t (s/2)) hcs
    hf hsat J.length
  refine ⟨C, 0, hC, fun u hu z => ?_⟩
  rw [pow_zero, mul_one]
  have huc := Metric.ball_subset_closedBall hu
  exact (mixed_le_iterated S.isOpen hf J (hcs huc) z).trans (hb u huc z)

/-- The chart of the coarse field: a strongly convex smooth family with a smooth test. -/
theorem exists_chart {D : ConditionalData g d} {V : Config g.Y (d+1)} {E : Frame d g.X}
    (h : Field D V E) (hd : 0 < d) (hV : V ∈ chart D.tests.τ) (hvalid : D.tests.Valid)
    (hsym : (g.A D.φ D.incoming.K).transpose = g.A D.φ D.incoming.K)
    (hmid : ∀ z, D.q V E z ∈ ambientChart (chart (D.tests.τ/2)))
    {γ : ℝ} (hpot : EuclidPotential (D.W V E) γ)
    {F : Config g.X (d+1) → ℝ}
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension F) (ambientChart (chart D.tests.τ))) :
    ∃ U : Set (g.Y × Fin (d+1) → ℝ), IsOpen U ∧ fieldCoord V ∈ U ∧
      EuclidFamily U (D.ambientFamily V E none) (γ/2) ∧
      EuclidParamTest U (chartTest D V E F) ∧
      ∀ t ∈ U, (∀ Y, coordField t Y ≠ 0) ∧ ∀ x, 1 + inner ℝ (D.pred V x)
        (D.pred (read V t) x) ≠ 0 ∧ g.predict D.φ D.incoming.K (read V t) x ≠ 0 := by
  have hτ := h.tau_pos
  have hτ1 := h.tau_lt
  have hV2 : V ∈ chart (2*D.tests.τ) := fun e => (hV e).trans (by linarith)
  obtain ⟨S0⟩ := local_chart D hV2 h.predict h.frame
  -- shrink to a ball where the fine configurations stay in the chart
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp (fine_nhds h S0 hmid)
  let D' := patched D
  let S1 : LocalChart D' V := ⟨S0.U, S0.isOpen, S0.base_mem, S0.subset_fieldDomain,
    S0.predict_ne, S0.transport_ne⟩
  have hsub1 : Metric.ball (fieldCoord V) r ⊆ S1.U := fun t ht => (hball t ht).1
  let S2 : LocalChart D' V :=
    restrict S1 _ Metric.isOpen_ball (Metric.mem_ball_self hr) hsub1
  have hdom : S2.FineDomain E := fun t ht z => (hball t ht).2 z
  have hZ : Hist.SmoothOn D'.Z D'.HistoryDomain := by
    refine (contDiffOn_const (c := (1 : ℝ))).congr fun v hv => ?_
    obtain ⟨hn, -⟩ := hv
    rw [normalizedExtension, dite_eq_left hn]
    rfl
  let R : P → Z → ℝ := fun t z => core D' V E none t (cutField D' z)
  have hR : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry R) (S2.U ×ˢ univ) :=
    S2.core_smooth h.frame none hτ hτ1 hdom h.energy hZ fun _ _ => one_pos
  have hbound (K : Set P) (hK : IsCompact K) (hKU : K ⊆ S2.U) (n : ℕ) :=
    saturated_iterated_bound (F := R) (show 0 ≤ D.tests.τ / 16 by linarith) hd S2.isOpen hK
      hKU hR (fun s _ z w hzw => congrArg (core D' V E none s) (cut_saturated D' hτ z w hzw)) n
  -- the precision form in the moving frames
  have hfr (t : P) (ht : t ∈ S2.U) (x : g.X) :
      ∃ e : Amb d →L[ℝ] Amb (d+1), ∀ a, D.localFrame V E (read V t) x a = e a := by
    obtain ⟨e, he⟩ := (S2.frame h.frame ht x).2.1
    exact ⟨e.toContinuousLinearMap, fun a => congrFun he a⟩
  choose! M hM using hfr
  let A := g.A D.φ D.incoming.K
  let B : P → Z →L[ℝ] Z →L[ℝ] ℝ := fun t => ∑ x, ∑ y, (A x y / 2) •
    (innerSL ℝ).bilinearComp ((M t x).comp (siteL x)) ((M t y).comp (siteL y))
  have hB (t : P) (v w : Z) : B t v w =
      ∑ x, ∑ y, A x y / 2 * inner ℝ (M t x (euclidSite v x)) (M t y (euclidSite w y)) := by
    simp only [B, _root_.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    rfl
  have hQB (t : P) (ht : t ∈ S2.U) (z : Z) : familyQuad D' V E t z = B t z z := by
    change (∑ x, ∑ y, A x y * inner ℝ (D.localFrame V E (read V t) x (euclidSite z x))
      (D.localFrame V E (read V t) y (euclidSite z y))) / 2 = _
    rw [hB, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hM t ht, hM t ht]
    ring
  have hBc (v w : Z) : ContinuousOn (fun t => B t v w) S2.U := by
    have hF (x : g.X) (u : Z) : ContinuousOn (fun t => M t x (euclidSite u x)) S2.U := by
      have h1 := S2.frame_smooth h.frame x (p := id) (z := fun _ => euclidSite u x)
        contDiffOn_id contDiffOn_const (fun _ ht => ht)
      exact h1.continuousOn.congr fun t ht => (hM t ht x _).symm
    simp only [hB]
    exact continuousOn_finsetSum _ fun x _ => continuousOn_finsetSum _ fun y _ =>
      continuousOn_const.mul ((hF x v).inner (hF y w))
  have hfam (t : P) (ht : t ∈ S2.U) :
      D.ambientFamily V E none t = fun z => R t z + B t z z := by
    funext z
    have := family_decomposition S2 E none ht z
    rw [show D.ambientFamily V E none t z = D'.ambientFamily V E none t z from rfl, this,
      ← hQB t ht]
    exact add_zero _
  have h0S : fieldCoord V ∈ S2.U := S2.base_mem
  have h0pot : D.ambientFamily V E none (fieldCoord V) = D.W V E := by
    funext z
    rw [show D.ambientFamily V E none (fieldCoord V) z =
      D'.ambientFamily V E none (fieldCoord V) z from rfl, S2.ambientFamily_apply none h0S,
      read_base]
    change D.W V (D.localFrame V E V) z = _
    rw [localFrame_self h]
  obtain ⟨ρ, hρ, hsub3, hpotU⟩ := exists_ball_potential S2.isOpen h0S hR hbound B hBc
    (D.ambientFamily V E none) hfam (γ := γ) (by rw [h0pot]; exact hpot)
  let S3 : LocalChart D' V := restrict S2 _ Metric.isOpen_ball (Metric.mem_ball_self hρ) hsub3
  have H3 : FamilyInput S3 E := by
    have hcentre (t : P) (ht : t ∈ S3.U) (x : g.X) :
        LocalChart.centre (D := D') (V := V) E x t = 0 := by
      have hne := S3.predict_ne t ht x
      have hfr' := S3.frame h.frame ht x
      refine PiLp.ext fun k => ?_
      change inner ℝ (D.localFrame V E (read V t) x (EuclideanSpace.single k 1))
        ((D'.centres (read V t) x : Amb (d+1))) = 0
      have hc : (D'.centres (read V t) x : Amb (d+1)) = D.pred (read V t) x := by
        change g.predict D.φ D.incoming.K (read V t) x ≠ 0 at hne
        simp only [D', patched, dite_eq_left hne]
        rfl
      rw [hc, real_inner_comm]
      exact hfr'.2.2 _
    refine ⟨h.frame, hd, hτ, hτ1, fun t ht => hdom t (hsub3 ht), h.energy, hZ,
      fun _ _ => one_pos, hsym, fun x => ?_, fun t ht x => ?_, hvalid⟩
    · exact (contDiffOn_const (c := (0 : Amb d))).congr fun t ht => hcentre t ht x
    · rw [hcentre t ht x, norm_zero]
      norm_num
  have hfamily : EuclidFamily S3.U (D.ambientFamily V E none) (γ/2) :=
    family_on_chart H3 none (fun _ hm => by simp at hm) hpotU
  have htest : EuclidParamTest S3.U (chartTest D V E F) := by
    refine chart_test h hd ⟨S3.U, S3.isOpen, S3.base_mem, S3.subset_fieldDomain,
      S3.predict_ne, S3.transport_ne⟩ (fun t ht z => ?_) hF
    obtain ⟨q, hq', hc, -⟩ := hdom t (hsub3 ht) z
    have e : D.q (read V t) (D.localFrame V E (read V t)) z =
        fun x => (q x : Amb (d+1)) := funext fun x => (hq' x).symm
    rw [e]
    exact ambientChart_coe _ q fun b =>
      (hc b).trans_le (show D.tests.τ / 2 ≤ D.tests.τ by linarith)
  exact ⟨S3.U, S3.isOpen, S3.base_mem, hfamily, htest, fun t ht =>
    ⟨S3.nonzero ht, fun x => ⟨S3.transport_ne t ht x, S3.predict_ne t ht x⟩⟩⟩

end SigmaModel.GradResponseFormula
