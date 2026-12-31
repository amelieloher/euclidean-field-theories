module

public import SigmaModel.Proofs.Stiff.RegularFamily.Core
public import SigmaModel.Proofs.Stiff.RegularJetEstimate.Envelopes
public import SigmaModel.Proofs.Compact.GridFacts.Weights

/-!
# `PoleCoreJets`: smoothness of the potential near the constant pole field
P2:L2708–2714. Near the constant field the predictions are near the pole, so the folded fine spins
stay in the domain of the incoming energy and their block means do not vanish, at every value of
the fine coordinates. Hence the normalized extension of the regular potential is smooth there,
jointly in the coarse field and the fine coordinates. No history factor enters.
-/

public section

open Set SigmaModel.Compact SigmaModel.Stiff SigmaModel.RegularJetEstimate
open SigmaModel.RegularFamily
open SigmaModel.ConditionalConvexity (norm_cut_le siteL)

namespace SigmaModel.PoleCoreJets

variable {g : Grid} {d : ℕ} (D : ConditionalData g d) {c B a : ℝ}

/-- The fine spin at a unit prediction with a small fine coordinate. -/
private theorem spin_near {T : Amb (d+1)} (hT : ‖T‖ = 1) (e : Amb d →ₗᵢ[ℝ] Amb (d+1))
    (horth : ∀ v, inner ℝ T (e v) = 0) {u : Amb d} (hu : ‖u‖ ≤ 1) :
    ‖spinAt T e u‖ = 1 ∧ ‖spinAt T e u - T‖ ≤ 2 * ‖u‖ := by
  have h0 : 0 ≤ 1 - ‖u‖^2 := by nlinarith [norm_nonneg u]
  have hs := Real.sq_sqrt h0
  have hs0 := Real.sqrt_nonneg (1 - ‖u‖^2)
  constructor
  · have h : ‖spinAt T e u‖^2 = 1 := by
      unfold spinAt
      rw [norm_add_sq_real, real_inner_smul_left, horth, mul_zero, mul_zero, add_zero, norm_smul,
        mul_pow, Real.norm_of_nonneg hs0, hs, hT, e.norm_map]
      ring
    nlinarith [norm_nonneg (spinAt T e u)]
  · have he : spinAt T e u - T = (Real.sqrt (1 - ‖u‖^2) - 1) • T + e u := by
      unfold spinAt
      rw [sub_smul, one_smul]
      abel
    have h1 : Real.sqrt (1 - ‖u‖^2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith [norm_nonneg u])
    have h2 : 1 - ‖u‖^2 ≤ Real.sqrt (1 - ‖u‖^2) := by nlinarith
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, hT, mul_one, e.norm_map, Real.norm_eq_abs, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr h1)]
    nlinarith [norm_nonneg u]

/-- A block mean of spins near the pole does not vanish. -/
private theorem mean_ne_zero (hφ : IsBump D.φ) (hg : g.Legal) (hL : 10 ≤ g.L)
    (q : Config g.X (d+1)) (h : ∀ x, ‖(q x : Amb (d+1)) - (poleSpin d : Amb (d+1))‖ ≤ 1/2)
    (Y : g.Y) : g.mean D.φ q Y ≠ 0 := by
  have hsum : ∑ x, g.Q D.φ Y x = 1 := CompactGridFacts.Q_sum hφ hg hL Y
  have he : g.mean D.φ q Y - (poleSpin d : Amb (d+1)) =
      ∑ x, g.Q D.φ Y x • ((q x : Amb (d+1)) - (poleSpin d : Amb (d+1))) := by
    simp only [Grid.mean, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum, one_smul]
  have hle : ‖g.mean D.φ q Y - (poleSpin d : Amb (d+1))‖ ≤ 1/2 := by
    rw [he]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun x _ => ?_).trans_eq
      (show ∑ x, g.Q D.φ Y x * (1/2) = 1/2 by rw [← Finset.sum_mul, hsum, one_mul]))
    have h0 := CompactGridFacts.Q_nonneg hφ g Y x
    rw [norm_smul, Real.norm_of_nonneg h0]
    exact mul_le_mul_of_nonneg_left (h x) h0
  intro h0
  rw [h0, zero_sub, norm_neg, norm_poleSpin] at hle
  norm_num at hle

/-- A local chart at the constant field whose folded spins stay near the pole. -/
private theorem pole_chart (hP : D.Precision c B a) (hφ : IsBump D.φ) (hg : g.Legal)
    (hL : 10 ≤ g.L) (hτ : 0 < D.tests.τ) (hτ1 : D.tests.τ < 1) :
    ∃ S : LocalChart D (fun _ => poleSpin d), S.FineDomain (poleFrame d g.X) := by
  have hE := isFrame_pole D hP
  have hpred (x : g.X) : g.predict D.φ D.incoming.K (fun _ => poleSpin d) x ≠ 0 := by
    have h : g.predict D.φ D.incoming.K (fun _ => poleSpin d) x = (poleSpin d : Amb (d+1)) := by
      unfold Grid.predict
      rw [← Finset.sum_smul, hP.2.2.2.2.1 x, one_smul]
    rw [h, ← norm_ne_zero_iff, norm_poleSpin]
    exact one_ne_zero
  obtain ⟨S⟩ := local_chart D (pole_mem_chart (by positivity)) hpred hE
  set U := S.U ∩ ⋂ x : g.X, S.U ∩ (fun t => D.pred (read (fun _ => poleSpin d) t) x) ⁻¹'
    Metric.ball (poleSpin d : Amb (d+1)) (D.tests.τ/8) with hU
  have hopen : IsOpen U := S.isOpen.inter (isOpen_iInter_of_finite fun x =>
    (S.pred_smooth x).continuousOn.isOpen_inter_preimage S.isOpen Metric.isOpen_ball)
  have hsub : U ⊆ S.U := inter_subset_left
  have hbase : fieldCoord (fun _ : g.Y => poleSpin d) ∈ U := by
    refine ⟨S.base_mem, mem_iInter.mpr fun x => ⟨S.base_mem, ?_⟩⟩
    rw [mem_preimage, read_base, pred_pole D hP]
    exact Metric.mem_ball_self (by positivity)
  refine ⟨⟨U, hopen, hbase, hsub.trans S.subset_fieldDomain,
    fun t ht => S.predict_ne t (hsub ht), fun t ht => S.transport_ne t (hsub ht)⟩, ?_⟩
  intro t ht z
  have hfr := S.frame hE (hsub ht)
  set v := read (fun _ => poleSpin d) t with hv
  have hu (x : g.X) : ‖cutCoord D.trunc D.tests.τ (euclidSite z x)‖ ≤ D.tests.τ/16 :=
    norm_cut_le D.trunc hτ _
  have hq (x : g.X) : ‖D.q v (D.localFrame (fun _ => poleSpin d) (poleFrame d g.X) v) z x‖ = 1 ∧
      ‖D.q v (D.localFrame (fun _ => poleSpin d) (poleFrame d g.X) v) z x -
        (poleSpin d : Amb (d+1))‖ < D.tests.τ/4 := by
    obtain ⟨hT, ⟨e, he⟩, horth⟩ := hfr x
    have h := spin_near hT e (u := cutCoord D.trunc D.tests.τ (euclidSite z x))
      (fun w => by have := horth w; rwa [he] at this) (by linarith [hu x])
    rw [← he] at h
    refine ⟨h.1, ?_⟩
    have hnear : ‖D.pred v x - (poleSpin d : Amb (d+1))‖ < D.tests.τ/8 := by
      have := (mem_iInter.mp ht.2 x).2
      rwa [mem_preimage, mem_ball_iff_norm] at this
    have htri := norm_sub_le_norm_sub_add_norm_sub
      (D.q v (D.localFrame (fun _ => poleSpin d) (poleFrame d g.X) v) z x) (D.pred v x)
      (poleSpin d : Amb (d+1))
    have h2 : ‖D.q v (D.localFrame (fun _ => poleSpin d) (poleFrame d g.X) v) z x -
        D.pred v x‖ ≤ 2 * ‖cutCoord D.trunc D.tests.τ (euclidSite z x)‖ := h.2
    linarith [hu x]
  let q : Config g.X (d+1) := fun x =>
    ⟨D.q v (D.localFrame (fun _ => poleSpin d) (poleFrame d g.X) v) z x, by
      rw [Metric.mem_sphere, dist_zero_right]
      exact (hq x).1⟩
  have hqn (x : g.X) : ‖(q x : Amb (d+1)) - (poleSpin d : Amb (d+1))‖ < D.tests.τ/4 := (hq x).2
  refine ⟨q, fun _ => rfl, fun e => ?_, fun Y => mean_ne_zero D hφ hg hL q
    (fun x => by linarith [hqn x]) Y⟩
  have h1 := hqn e.1
  have h2 := hqn e.tip
  rw [norm_sub_rev] at h2
  have h3 := norm_sub_le_norm_sub_add_norm_sub (q e.1 : Amb (d+1)) (poleSpin d : Amb (d+1))
    (q e.tip : Amb (d+1))
  unfold chord
  linarith

/-- The normalized extension of the regular potential in the frame of the constant field is smooth
near the constant field, jointly in the coarse field and the fine coordinates. -/
theorem potential_smooth_near (hP : D.Precision c B a) (hφ : IsBump D.φ) (hg : g.Legal)
    (hL : 10 ≤ g.L) (hτ : 0 < D.tests.τ) (hτ1 : D.tests.τ < 1)
    (hU : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension D.incoming.U)
      (ambientChart (chart D.tests.τ))) :
    ∃ U : Set (g.Y × Fin (d+1) → ℝ), IsOpen U ∧ fieldCoord (fun _ : g.Y => poleSpin d) ∈ U ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d =>
        normalizedExtension (fun V' =>
          D.family (fun _ => poleSpin d) (poleFrame d g.X) none V' p.2) p.1)
        ((flatMap g.Y (d+1) ⁻¹' U) ×ˢ univ) := by
  obtain ⟨S, hfine⟩ := pole_chart D hP hφ hg hL hτ hτ1
  have hE := isFrame_pole D hP
  refine ⟨S.U, S.isOpen, S.base_mem, ?_⟩
  -- the history factor is not read without the logarithm of `Z`
  set D' : ConditionalData g d := { D with Z := fun _ => 1 } with hD'
  let S' : LocalChart D' (fun _ => poleSpin d) :=
    ⟨S.U, S.isOpen, S.base_mem, S.subset_fieldDomain, S.predict_ne, S.transport_ne⟩
  have hZ : Hist.SmoothOn D'.Z D'.HistoryDomain := by
    refine (contDiffOn_const (c := (1 : ℝ))).congr fun v hv => ?_
    obtain ⟨h, -⟩ := hv
    rw [normalizedExtension, dite_eq_left h]
    rfl
  have hcore := S'.core_smooth (E := poleFrame d g.X) hE none hτ hτ1 hfine hU hZ
    fun _ _ => one_pos
  have hm : MapsTo (Prod.fst : (g.Y × Fin (d+1) → ℝ) × EuclidCoords g.X d → _)
      (S.U ×ˢ univ) S.U := fun _ h => h.1
  have hfr (x : g.X) := S.frame_smooth hE x (K := S.U ×ˢ (univ : Set (EuclidCoords g.X d)))
    contDiff_fst.contDiffOn ((siteL x).contDiff.comp contDiff_snd).contDiffOn hm
  have hquad : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : (g.Y × Fin (d+1) → ℝ) × EuclidCoords g.X d =>
      familyQuad D (fun _ => poleSpin d) (poleFrame d g.X) p.1 p.2) (S.U ×ˢ univ) := by
    unfold familyQuad ConditionalData.quad
    exact (ContDiffOn.sum fun x _ => ContDiffOn.sum fun y _ =>
      contDiffOn_const.mul ((hfr x).inner ℝ (hfr y))).div_const 2
  have hsum := ContDiffOn.add (s := S.U ×ˢ (univ : Set (EuclidCoords g.X d))) hcore hquad
  have hflat : ContDiff ℝ (⊤ : ℕ∞) (fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d =>
      (flatMap g.Y (d+1) p.1, p.2)) :=
    ((flatMap g.Y (d+1)).contDiff.comp contDiff_fst).prodMk contDiff_snd
  refine (hsum.comp hflat.contDiffOn (s := (flatMap g.Y (d+1) ⁻¹' S.U) ×ˢ univ)
    fun p hp => ⟨hp.1, trivial⟩).congr fun p hp => ?_
  have hdec := family_decomposition (D := D) (V := fun _ => poleSpin d) S (poleFrame d g.X) none
    (t := flatMap g.Y (d+1) p.1) hp.1 p.2
  rw [add_zero] at hdec
  exact hdec

end SigmaModel.PoleCoreJets
