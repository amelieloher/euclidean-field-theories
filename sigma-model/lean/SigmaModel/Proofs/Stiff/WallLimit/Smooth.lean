module

public import SigmaModel.Proofs.Stiff.WallLimit.Mean
public import SigmaModel.Proofs.Stiff.WallLimit.Jets

/-!
# ConditionalWallLimit: uniform jets in the coarse field (P2:L2505–2527)

The coarse field runs through a compact neighbourhood on which all maps are smooth. The
coordinates enter the frame and the radial chord polynomially, so all jets have Gaussian bounds.
-/

public section

open MeasureTheory Set Filter SigmaModel.Compact SigmaModel.Stiff SigmaModel.CompactLocalCentres
  SigmaModel.LiftFlatScore
open scoped Topology Matrix

namespace SigmaModel.ConditionalWallLimit

noncomputable section

variable {d : ℕ} {g : Grid}

/-! ## General bounds -/

/-- The squared norm of all site coordinates. -/
@[expose] def coordSq {X : Type} [Fintype X] (z : EuclidCoords X d) : ℝ :=
  ∑ x, ‖euclidSite z x‖^2

theorem coordSq_nonneg {X : Type} [Fintype X] (z : EuclidCoords X d) : 0 ≤ coordSq z :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem site_sq_le {X : Type} [Fintype X] (z : EuclidCoords X d) (x : X) :
    ‖euclidSite z x‖^2 ≤ coordSq z :=
  Finset.single_le_sum (f := fun x => ‖euclidSite z x‖^2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ x)

theorem site_le {X : Type} [Fintype X] (z : EuclidCoords X d) (x : X) :
    ‖euclidSite z x‖ ≤ 1 + coordSq z := by
  have := site_sq_le z x
  nlinarith [norm_nonneg (euclidSite z x), sq_nonneg (‖euclidSite z x‖ - 1)]

/-- The local rotation as a linear map. -/
def transportL {n : ℕ} (T T' : Amb n) : Amb n →ₗ[ℝ] Amb n where
  toFun v := transport T T' v
  map_add' a b := by
    simp only [transport, inner_add_right, add_div, add_smul]
    abel
  map_smul' c a := by
    simp only [transport, real_inner_smul_right, RingHom.id_apply, smul_sub, smul_smul,
      mul_div_assoc]

namespace Setup

variable (S : Setup g d)

/-! ## The frame and the chord -/

theorem frm_sum (w : g.Y → Amb (d+1)) (x : g.X) (v : Amb d) :
    S.frm w x v = ∑ a, v a • S.frm w x (EuclideanSpace.single a 1) := by
  let L : Amb d →ₗ[ℝ] Amb (d+1) :=
    (transportL (S.D.pred S.V x) (S.tanF w x)).comp (S.eiso x).toLinearMap
  have hL : ∀ u, S.frm w x u = L u := fun u => by
    rw [frm, S.E_eq]
    rfl
  have hv : ∑ a, v a • EuclideanSpace.single a (1 : ℝ) = v := by
    have h := (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using h
  simp only [hL]
  conv_lhs => rw [← hv]
  rw [map_sum]
  simp only [map_smul]

/-- The geometry of one site at a good coarse field. -/
theorem exists_cap {w : g.Y → Amb (d+1)} {u : EuclidCoords g.X d} (h : S.Good w u)
    (x : g.X) : ∃ C : CapData d, C.t = S.D.tests.τ/32 ∧
      S.cco w x = frameCoord C.e C.c := by
  have hT : ‖S.tanF w x‖ = 1 := by
    rw [tanF, hat, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (h.pre x))]
  have hc : ‖S.cenF w x‖ = 1 := by
    have h0 : ∀ i, w i ≠ 0 := h.nz
    rw [cenF, normalizedExtension, dite_eq_left h0]
    simp
  obtain ⟨e, he, htan⟩ := transport_frame (S.eiso x) (S.norm_pred x) hT (h.anti x)
    (S.pred_tangent x)
  refine ⟨⟨S.tanF w x, e, S.cenF w x, S.D.tests.τ/32, S.D.tests.σ, hT, hc, htan,
    S.sigma_pos, h.close x, ?_⟩, rfl, ?_⟩
  · linarith [S.tau_lt]
  · have h1 : S.frm w x = e := by
      funext a
      rw [he, frm, S.E_eq]
    rw [cco, h1]

theorem norm_cco_le {w : g.Y → Amb (d+1)} {u : EuclidCoords g.X d} (h : S.Good w u)
    (x : g.X) : ‖S.cco w x‖ ≤ 1/32 := by
  obtain ⟨C, ht, hc⟩ := S.exists_cap h x
  rw [hc]
  refine C.norm_coord_lt.le.trans ?_
  rw [ht]
  linarith [S.tau_lt]

theorem sx_nonneg {w : g.Y → Amb (d+1)} {u : EuclidCoords g.X d} (h : S.Good w u)
    (z : EuclidCoords g.X d) (x : g.X) : 0 ≤ S.sx w z x := by
  obtain ⟨C, _, hc⟩ := S.exists_cap h x
  rw [sx, hc]
  exact C.radialChord_nonneg _ (lt_of_lt_of_le two_pos S.two_le) _

theorem sx_lower {w : g.Y → Amb (d+1)} {u : EuclidCoords g.X d} (h : S.Good w u)
    (z : EuclidCoords g.X d) (x : g.X) : ‖euclidSite z x‖^2/8 - 1 ≤ S.sx w z x := by
  have hv := S.norm_cco_le h x
  set v := S.cco w x with hvd
  set r := ‖euclidSite z x‖ with hrd
  have hr : 0 ≤ r := norm_nonneg _
  have hv0 := norm_nonneg v
  have ha : 1/2 ≤ Real.sqrt (1 - ‖v‖^2) := Real.le_sqrt_of_sq_le (by nlinarith)
  have ha1 : Real.sqrt (1 - ‖v‖^2) ≤ 1 :=
    Real.sqrt_le_one.2 (sub_le_self _ (sq_nonneg _))
  have hG := sq_le_radialG S.D.radial hr
  have hi : inner ℝ v (euclidSite z x) ≤ r/32 :=
    (real_inner_le_norm _ _).trans (by rw [← hrd]; nlinarith)
  have hsx : S.sx w z x = 1 - Real.sqrt (1 - ‖v‖^2) +
      Real.sqrt (1 - ‖v‖^2) * radialG S.D.radial r - inner ℝ v (euclidSite z x) := rfl
  have h1 : r^2/4 ≤ Real.sqrt (1 - ‖v‖^2) * radialG S.D.radial r := by
    have := mul_le_mul ha hG (by positivity) (Real.sqrt_nonneg _)
    linarith
  rw [hsx]
  nlinarith [sq_nonneg (r - 1/8)]

/-! ## Jets on a compact set of coarse fields -/

/-- The coarse fields at which every cut coordinate is good. -/
@[expose] def Near (w : g.Y → Amb (d+1)) : Prop := ∀ u ∈ S.cutSet, S.Good w u

theorem exists_ball : ∃ ρ : ℝ, 0 < ρ ∧ ∀ w ∈ Metric.closedBall S.w0 ρ, S.Near w := by
  obtain ⟨ρ, hρ, h⟩ := Metric.nhds_basis_closedBall.mem_iff.1 S.eventually_good_base
  exact ⟨ρ, hρ, fun w hw => h hw⟩

theorem Near.good {w : g.Y → Amb (d+1)} (h : S.Near w) : S.Good w (S.cut 0) :=
  h _ (S.cut_mem 0)

theorem contDiffAt_frm' {w : g.Y → Amb (d+1)} (h : S.Near w) {n : WithTop ℕ∞} (x : g.X)
    (a : Amb d) : ContDiffAt ℝ n (fun w => S.frm w x a) w :=
  have h' := Near.good S h
  S.contDiffAt_frm h'.nz h'.pre h'.anti x a

theorem contDiffAt_cco {w : g.Y → Amb (d+1)} (h : S.Near w) (x : g.X) :
    ContDiffAt ℝ (8 : ℕ) (fun w => S.cco w x) w := by
  have h' := Near.good S h
  have hc : ContDiffAt ℝ (8 : ℕ) (fun w => S.cenF w x) w :=
    (S.contDiffAt_cenF (S.dom4 h'.dom) x).of_le (natCast_le_smooth 8)
  have hk : ContDiffAt ℝ (8 : ℕ) (fun w => fun k : Fin d =>
      inner ℝ (S.frm w x (EuclideanSpace.single k 1)) (S.cenF w x)) w :=
    contDiffAt_pi.2 fun k => (S.contDiffAt_frm' h x _).inner ℝ hc
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.toContinuousLinearMap
    |>.contDiff.contDiffAt.comp w hk

theorem exists_sx_jets {K : Set (g.Y → Amb (d+1))} (hK : IsCompact K)
    (hn : ∀ w ∈ K, S.Near w) : ∃ C : ℝ, 1 ≤ C ∧ ∀ w ∈ K, ∀ (z : EuclidCoords g.X d)
      (x : g.X), JetAt 8 (fun w => S.sx w z x) w (C * (1 + coordSq z)) := by
  obtain ⟨Bv, hBv, hv⟩ := exists_jet_family (r := 8) hK (fun x w => S.cco w x)
    fun x w hw => S.contDiffAt_cco (hn w hw) x
  obtain ⟨Ba, hBa, ha⟩ := exists_jet_family (r := 8) hK
    (fun x w => Real.sqrt (1 - ‖S.cco w x‖^2)) fun x w hw => by
      have h1 := S.norm_cco_le (Near.good S (hn w hw)) x
      have h2 : (1 : ℝ) - ‖S.cco w x‖^2 ≠ 0 := by
        have := norm_nonneg (S.cco w x)
        nlinarith
      exact (contDiffAt_const.sub ((S.contDiffAt_cco (hn w hw) x).norm_sq ℝ)).sqrt h2
  obtain ⟨CG, hCG, hG⟩ := radialG_le_sq S.D.radial
  refine ⟨1 + Ba + CG * Ba + 2^8 * Bv, ?_, fun w hw z x => ?_⟩
  · have : 0 ≤ CG * Ba := mul_nonneg (by linarith) (by linarith)
    have : (0 : ℝ) ≤ 2^8 * Bv := mul_nonneg (by positivity) (by linarith)
    linarith
  set r := ‖euclidSite z x‖ with hrd
  set G := radialG S.D.radial r with hGd
  have hr : 0 ≤ r := norm_nonneg _
  have hj := (((JetAt.const 8 (1 : ℝ) w).sub (ha x w hw)).add ((ha x w hw).smul G)).sub
    ((hv x w hw).inner (JetAt.const 8 (euclidSite z x) w))
  refine (hj.congr (Eventually.of_forall fun w => ?_)).mono ?_
  · simp only [sx, radialChord, smul_eq_mul, ← hrd, ← hGd]
    ring
  have hN := coordSq_nonneg z
  have hrN : r ≤ 1 + coordSq z := site_le z x
  have hG0 : 0 ≤ G := radialG_nonneg' _ hr
  have hGN : G ≤ CG * coordSq z :=
    (hG r hr).trans (mul_le_mul_of_nonneg_left (site_sq_le z x) (by linarith))
  rw [norm_one, Real.norm_of_nonneg hG0, ← hrd]
  have h1 : G * Ba ≤ CG * Ba * coordSq z :=
    (mul_le_mul_of_nonneg_right hGN (by linarith)).trans_eq (by ring)
  have h2 : 2^8 * Bv * r ≤ 2^8 * Bv * (1 + coordSq z) :=
    mul_le_mul_of_nonneg_left hrN (mul_nonneg (by positivity) (by linarith))
  have h3 : 0 ≤ (1 + Ba) * coordSq z := mul_nonneg (by linarith) hN
  have h4 : 0 ≤ CG * Ba := mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- The quadratic part of the potential. -/
@[expose] def quadf (w : g.Y → Amb (d+1)) (u : EuclidCoords g.X d) : ℝ :=
  (∑ x, ∑ y, g.A S.D.φ S.D.incoming.K x y *
    inner ℝ (S.frm w x (euclidSite u x)) (S.frm w y (euclidSite u y))) / 2

theorem exists_quadf_jets {K : Set (g.Y → Amb (d+1))} (hK : IsCompact K)
    (hn : ∀ w ∈ K, S.Near w) : ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ K, ∀ z : EuclidCoords g.X d,
      JetAt 8 (fun w => S.quadf w z) w (C * (1 + coordSq z)) := by
  obtain ⟨B, hB, hf⟩ := exists_jet_family (r := 8) hK
    (fun p : g.X × Fin d => fun w => S.frm w p.1 (EuclideanSpace.single p.2 1))
    fun p w hw => S.contDiffAt_frm' (hn w hw) _ _
  have hfr : ∀ w ∈ K, ∀ (x : g.X) (v : Amb d),
      JetAt 8 (fun w => S.frm w x v) w ((d * B) * ‖v‖) := by
    intro w hw x v
    have h := JetAt.sum (r := 8) (x := w) Finset.univ fun a _ => (hf (x, a) w hw).smul (v a)
    refine (h.congr (Eventually.of_forall fun w => S.frm_sum w x v)).mono ?_
    refine (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right
      (PiLp.norm_apply_le v a) (by linarith)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  obtain ⟨A, hA⟩ : ∃ A : g.X → g.X → ℝ, A = fun x y => g.A S.D.φ S.D.incoming.K x y :=
    ⟨_, rfl⟩
  refine ⟨(∑ x, ∑ y, ‖A x y‖) * (2^8 * (d * B)^2), mul_nonneg
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
    (by positivity), fun w hw z => ?_⟩
  have hN := coordSq_nonneg z
  have hdB : 0 ≤ (d : ℝ) * B := mul_nonneg (Nat.cast_nonneg d) (by linarith)
  have h := (JetAt.sum (r := 8) (x := w) Finset.univ fun x _ =>
    JetAt.sum (r := 8) (x := w) Finset.univ fun y _ =>
      ((hfr w hw x (euclidSite z x)).inner (hfr w hw y (euclidSite z y))).smul (A x y)).smul
        (1/2 : ℝ)
  refine (h.congr (Eventually.of_forall fun w => ?_)).mono ?_
  · simp only [quadf, smul_eq_mul, ← hA]
    ring
  have hterm : ∀ x y : g.X,
      ‖A x y‖ * (2^8 * ((d * B) * ‖euclidSite z x‖) * ((d * B) * ‖euclidSite z y‖)) ≤
        ‖A x y‖ * (2^8 * (d * B)^2) * (1 + coordSq z) := by
    intro x y
    have h1 : ‖euclidSite z x‖ * ‖euclidSite z y‖ ≤ 1 + coordSq z := by
      have h2 := two_mul_le_add_sq ‖euclidSite z x‖ ‖euclidSite z y‖
      linarith [site_sq_le z x, site_sq_le z y]
    have h3 := mul_le_mul_of_nonneg_left h1
      (show (0 : ℝ) ≤ ‖A x y‖ * (2^8 * (d * B)^2) by positivity)
    refine le_trans (le_of_eq ?_) h3
    ring
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun x (_ : x ∈ Finset.univ) =>
    Finset.sum_le_sum (s := Finset.univ) fun y (_ : y ∈ Finset.univ) => hterm x y
  simp only [← Finset.sum_mul] at hsum ⊢
  have h0 : 0 ≤ ∑ x, ∑ y, ‖A x y‖ *
      (2^8 * ((d * B) * ‖euclidSite z x‖) * ((d * B) * ‖euclidSite z y‖)) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  rw [Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)]
  exact (mul_le_of_le_one_left h0 (by norm_num)).trans hsum

/-! ## The smooth factor -/

/-- The observation cost as a function of the coarse field. -/
@[expose] def costf (w : g.Y → Amb (d+1)) (u : EuclidCoords g.X d) : ℝ :=
  ∑ Y, ‖hat (w Y) - hat (S.meanF w u Y)‖^2/2

/-- The factor of the integrand that depends on the cut coordinates only. -/
@[expose] def Pf (F : Config g.X (d+1) → ℝ) (w : g.Y → Amb (d+1)) (u : EuclidCoords g.X d) :
    ℝ :=
  normalizedExtension F (S.spin w u) *
    Real.exp (-S.D.b * (normalizedExtension S.D.incoming.U (S.spin w u) + S.costf w u -
      S.quadf w u) - (∑ x, Real.log (1 - ‖euclidSite u x‖^2))/2) *
    S.Zl (Sum.elim (S.spin w u) w)

theorem contDiffAt_Pf (F : Config g.X (d+1) → ℝ)
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension F) (ambientChart univ))
    {w : g.Y → Amb (d+1)} {u : EuclidCoords g.X d} (h : S.Good w u) :
    ContDiffAt ℝ (8 : ℕ) (fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d => S.Pf F p.1 p.2)
      (w, u) := by
  have hspin : ContDiffAt ℝ (8 : ℕ)
      (fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d => S.spin p.1 p.2) (w, u) :=
    contDiffAt_pi.2 fun x => S.contDiffAt_spin h.nz h.pre h.anti h.ulin x
  have hw : ∀ Y, ContDiffAt ℝ (8 : ℕ)
      (fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d => p.1 Y) (w, u) := fun Y =>
    (contDiffAt_apply ℝ (Amb (d+1)) Y w).comp (w, u) contDiffAt_fst
  have hs : ∀ x, ContDiffAt ℝ (8 : ℕ)
      (fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d => euclidSite p.2 x) (w, u) := fun x =>
    (contDiff_site x).contDiffAt.comp (w, u) contDiffAt_snd
  have hFs : ContDiffAt ℝ (8 : ℕ) (fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d =>
      normalizedExtension F (S.spin p.1 p.2)) (w, u) := by
    have hm : S.spin w u ∈ ambientChart (univ : Set (Config g.X (d+1))) := by
      obtain ⟨h0, _⟩ := h.chartq
      exact ⟨h0, mem_univ _⟩
    have h1 := (hF.contDiffAt ((isOpen_ambientChart _ isOpen_univ).mem_nhds hm)).of_le
      (natCast_le_smooth 8)
    exact h1.comp (w, u) hspin
  have hU : ContDiffAt ℝ (8 : ℕ) (fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d =>
      normalizedExtension S.D.incoming.U (S.spin p.1 p.2)) (w, u) :=
    ContDiffAt.comp (g := normalizedExtension S.D.incoming.U)
      (f := fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d => S.spin p.1 p.2) (w, u)
      ((S.contDiffAt_U h.chartq).of_le (natCast_le_smooth 8)) hspin
  have hcost : ContDiffAt ℝ (8 : ℕ) (fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d =>
      S.costf p.1 p.2) (w, u) := by
    refine ContDiffAt.sum fun Y _ => ContDiffAt.div_const ?_ _
    refine ContDiffAt.norm_sq ℝ ((contDiffAt_hat (hw Y) (h.nz Y)).sub ?_)
    rcases h.mean Y with hQ | hm
    · have h0 : (fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d =>
          hat (S.meanF p.1 p.2 Y)) = fun _ => 0 := by
        funext p
        have : S.meanF p.1 p.2 Y = 0 :=
          Finset.sum_eq_zero fun x _ => by rw [hQ x, zero_smul]
        rw [this, hat, smul_zero]
      rw [h0]
      exact contDiffAt_const
    · refine contDiffAt_hat ?_ hm
      exact ContDiffAt.sum fun x _ => (contDiffAt_pi.1 hspin x).const_smul _
  have hfr : ∀ x, ContDiffAt ℝ (8 : ℕ) (fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d =>
      S.frm p.1 x (euclidSite p.2 x)) (w, u) := by
    intro x
    have h0 : (fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d =>
        S.frm p.1 x (euclidSite p.2 x)) = fun p => ∑ a, (euclidSite p.2 x) a •
          S.frm p.1 x (EuclideanSpace.single a 1) := funext fun p => S.frm_sum _ _ _
    rw [h0]
    refine ContDiffAt.sum fun a _ => ?_
    have h1 : ContDiffAt ℝ (8 : ℕ) (fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d =>
        p.2 (x, a)) (w, u) :=
      (contDiffAt_apply ℝ ℝ (x, a) u).comp (w, u) contDiffAt_snd
    have h2 : ContDiffAt ℝ (8 : ℕ) (fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d =>
        S.frm p.1 x (EuclideanSpace.single a 1)) (w, u) :=
      ContDiffAt.comp (g := fun w => S.frm w x (EuclideanSpace.single a 1)) (f := Prod.fst)
        (w, u) (S.contDiffAt_frm h.nz h.pre h.anti x _) contDiffAt_fst
    exact h1.smul h2
  have hquad : ContDiffAt ℝ (8 : ℕ) (fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d =>
      S.quadf p.1 p.2) (w, u) := by
    refine ContDiffAt.div_const (ContDiffAt.sum fun x _ => ContDiffAt.sum fun y _ => ?_) _
    exact contDiffAt_const.mul ((hfr x).inner ℝ (hfr y))
  have hlog : ContDiffAt ℝ (8 : ℕ) (fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d =>
      ∑ x, Real.log (1 - ‖euclidSite p.2 x‖^2)) (w, u) := by
    refine ContDiffAt.sum fun x _ => (contDiffAt_const.sub ((hs x).norm_sq ℝ)).log ?_
    have := pow_lt_one₀ (norm_nonneg _) (h.ulin x) two_ne_zero
    exact (sub_pos.2 this).ne'
  have hZ : ContDiffAt ℝ (8 : ℕ) (fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d =>
      S.Zl (Sum.elim (S.spin p.1 p.2) p.1)) (w, u) := by
    have helim : ContDiffAt ℝ (8 : ℕ) (fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d =>
        (Sum.elim (S.spin p.1 p.2) p.1 : g.X ⊕ g.Y → Amb (d+1))) (w, u) := by
      refine contDiffAt_pi.2 fun i => ?_
      cases i with
      | inl x => exact contDiffAt_pi.1 hspin x
      | inr Y => exact hw Y
    exact ((S.contDiffAt_Zl h.chartq (S.dom4 h.dom)).of_le (natCast_le_smooth 8)).comp
      (w, u) helim
  exact (hFs.mul ((contDiffAt_const.mul ((hU.add hcost).sub hquad)).sub
    (hlog.div_const _)).exp).mul hZ

/-! ## The integrand -/

/-- The factor of the integrand without the wall. -/
@[expose] def pre (F : Config g.X (d+1) → ℝ) (w : g.Y → Amb (d+1)) (z : EuclidCoords g.X d) :
    ℝ :=
  S.Pf F w (S.cut z) *
    Real.exp (-S.D.b * S.quadf w z -
      S.D.b * ∑ x, penExtension S.D.tests S.D.penCut (S.sx w z x))

/-- The integrand with a site profile in place of the wall. -/
@[expose] def integrand (F : Config g.X (d+1) → ℝ) (e : ℝ → ℝ) (w : g.Y → Amb (d+1))
    (z : EuclidCoords g.X d) : ℝ :=
  S.pre F w z * ∏ x, e (S.sx w z x)

theorem exists_pre_jets {K : Set (g.Y → Amb (d+1))} (hK : IsCompact K)
    (hn : ∀ w ∈ K, S.Near w) (F : Config g.X (d+1) → ℝ)
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension F) (ambientChart univ)) :
    ∃ (C Q : ℝ) (p : ℕ), 0 ≤ C ∧ 0 ≤ Q ∧ ∀ w ∈ K, ∀ z : EuclidCoords g.X d,
      JetAt 8 (fun w => S.pre F w z) w
        (C * (1 + coordSq z)^p * Real.exp (Q * coordSq z)) := by
  obtain ⟨BP, hBP, hP⟩ := JetAt.compact (r := 8) (hK.prod S.isCompact_cutSet)
    (f := fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d => S.Pf F p.1 p.2)
    fun p hp => S.contDiffAt_Pf F hF (hn _ hp.1 _ hp.2)
  obtain ⟨Cs, hCs, hsx⟩ := S.exists_sx_jets hK hn
  obtain ⟨Cq, hCq, hq⟩ := S.exists_quadf_jets hK hn
  obtain ⟨Cp, hCp, hp⟩ := penExtension_jets S.kd_pos S.zeta_pos.le S.D.penCut
  have hb := S.b_pos
  obtain ⟨n, hnd⟩ : ∃ n : ℕ, n = Fintype.card g.X := ⟨_, rfl⟩
  obtain ⟨c1, hc1⟩ : ∃ c : ℝ, c = (Nat.factorial 8 : ℝ) * (Cp * (2 * Cs)) * Cs^8 := ⟨_, rfl⟩
  obtain ⟨Cf, hCf⟩ : ∃ c : ℝ, c = S.D.b * Cq + S.D.b * (n * c1) + 1 := ⟨_, rfl⟩
  have hc10 : 0 ≤ c1 := by
    have : 0 ≤ Cp := by linarith
    have : 0 ≤ Cs := by linarith
    rw [hc1]
    positivity
  have hCf1 : 1 ≤ Cf := by
    have h1 : 0 ≤ S.D.b * Cq := mul_nonneg hb.le hCq
    have h2 : 0 ≤ S.D.b * (n * c1) := mul_nonneg hb.le (mul_nonneg (Nat.cast_nonneg _) hc10)
    linarith
  obtain ⟨c2, hc2⟩ : ∃ c : ℝ, c = (Nat.factorial 8 : ℝ) * Real.exp (S.D.b * Cq) * Cf^8 :=
    ⟨_, rfl⟩
  have hc20 : 0 ≤ c2 := by
    have : 0 ≤ Cf := by linarith
    rw [hc2]
    positivity
  refine ⟨2^8 * BP * c2, S.D.b * Cq, 72, ?_, mul_nonneg hb.le hCq, fun w hw z => ?_⟩
  · have : 0 ≤ BP := by linarith
    positivity
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = coordSq z := ⟨_, rfl⟩
  rw [← hN]
  have hN0 : 0 ≤ N := hN ▸ coordSq_nonneg z
  have hN1 : 1 ≤ 1 + N := by linarith
  have hPj : JetAt 8 (fun w => S.Pf F w (S.cut z)) w BP := by
    let L := ContinuousLinearMap.inl ℝ (g.Y → Amb (d+1)) (EuclidCoords g.X d)
    have heq : ((0, S.cut z) : (g.Y → Amb (d+1)) × EuclidCoords g.X d) + L w =
        (w, S.cut z) := by simp [L]
    have h1 := hP (w, S.cut z) ⟨hw, S.cut_mem z⟩
    rw [← heq] at h1
    have h2 := JetAt.affine L (0, S.cut z) h1
    have h3 : max 1 ‖L‖ = 1 := max_eq_left (ContinuousLinearMap.norm_inl_le_one ℝ _ _)
    rw [h3, one_pow, mul_one] at h2
    refine h2.congr (Eventually.of_forall fun w' => ?_)
    simp [L]
  have hpen : ∀ x : g.X, JetAt 8
      (fun w => penExtension S.D.tests S.D.penCut (S.sx w z x)) w (c1 * (1 + N)^9) := by
    intro x
    have hs := hsx w hw z x
    rw [← hN] at hs
    have hs0 := S.sx_nonneg (Near.good S (hn w hw)) z x
    have hsle : S.sx w z x ≤ Cs * (1 + N) := by
      have h := hs.norm_le 0 (Nat.zero_le _)
      rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg hs0] at h
      exact h
    have h1 := hs.comp (g := penExtension S.D.tests S.D.penCut) (hp _ hs0)
    have h2 : (1 : ℝ) ≤ Cs * (1 + N) := one_le_mul_of_one_le_of_one_le hCs hN1
    refine h1.mono ?_
    rw [max_eq_right h2]
    have h3 : Cp * (1 + S.sx w z x) ≤ Cp * (2 * Cs * (1 + N)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by positivity))
      (pow_nonneg (by linarith) 8)).trans_eq ?_
    rw [hc1]
    ring
  have hqz := hq w hw z
  rw [← hN] at hqz
  have hf := (hqz.smul (-S.D.b)).sub
    ((JetAt.sum (r := 8) (x := w) Finset.univ fun x _ => hpen x).smul S.D.b)
  have hfB : ‖-S.D.b‖ * (Cq * (1 + N)) + ‖S.D.b‖ * ∑ _x : g.X, c1 * (1 + N)^9 ≤
      Cf * (1 + N)^9 := by
    rw [norm_neg, Real.norm_of_nonneg hb.le, Finset.sum_const, Finset.card_univ, ← hnd,
      nsmul_eq_mul]
    have h1 : 1 + N ≤ (1 + N)^9 := le_self_pow₀ hN1 (by norm_num)
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hb.le hCq)
    have h3 : 0 ≤ (1 + N)^9 := pow_nonneg (by linarith) 9
    rw [hCf]
    nlinarith
  have hexp := Tools.jetAt_exp (hf.mono hfB)
  have hval : -S.D.b • S.quadf w z -
      S.D.b • ∑ x, penExtension S.D.tests S.D.penCut (S.sx w z x) ≤ S.D.b * Cq * (1 + N) := by
    have h1 := hqz.norm_le 0 (Nat.zero_le _)
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h1
    have h2 : 0 ≤ ∑ x, penExtension S.D.tests S.D.penCut (S.sx w z x) :=
      Finset.sum_nonneg fun x _ => penExtension_nonneg S.kd_pos S.zeta_pos.le _
        (S.sx_nonneg (Near.good S (hn w hw)) z x)
    have h3 := mul_le_mul_of_nonneg_left (neg_le_of_abs_le h1) hb.le
    have h4 := mul_nonneg hb.le h2
    simp only [smul_eq_mul]
    linarith
  have h1 : (1 : ℝ) ≤ Cf * (1 + N)^9 :=
    one_le_mul_of_one_le_of_one_le hCf1 (one_le_pow₀ hN1)
  have hE : JetAt 8 (fun w => Real.exp (-S.D.b * S.quadf w z -
      S.D.b * ∑ x, penExtension S.D.tests S.D.penCut (S.sx w z x))) w
      (c2 * (1 + N)^72 * Real.exp (S.D.b * Cq * N)) := by
    refine hexp.mono ?_
    rw [max_eq_right h1]
    have h2 := Real.exp_le_exp.2 hval
    rw [mul_add, mul_one, Real.exp_add] at h2
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity))
      (pow_nonneg (by linarith) 8)).trans_eq ?_
    rw [hc2]
    ring
  refine (hPj.mul hE).mono (le_of_eq ?_)
  ring

/-- Gaussian jet bounds for every site profile that decays fast enough. -/
theorem exists_integrand_jets {K : Set (g.Y → Amb (d+1))} (hK : IsCompact K)
    (hn : ∀ w ∈ K, S.Near w) (F : Config g.X (d+1) → ℝ)
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension F) (ambientChart univ)) :
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ B : ℝ, 0 ≤ B → ∃ C : ℝ, 0 ≤ C ∧ ∀ e : ℝ → ℝ,
      (∀ t, JetAt 8 e t (B * Real.exp (-K₀*t))) → ∀ w ∈ K, ∀ z : EuclidCoords g.X d,
        JetAt 8 (fun w => S.integrand F e w z) w (C * Real.exp (-coordSq z)) := by
  obtain ⟨Cs, hCs, hsx⟩ := S.exists_sx_jets hK hn
  obtain ⟨C, Q, p, hC, hQ, hpre⟩ := S.exists_pre_jets hK hn F hF
  refine ⟨8 * (Q + 2), by positivity, fun B hB => ?_⟩
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℝ, K₀ = 8 * (Q + 2) := ⟨_, rfl⟩
  rw [← hK₀]
  have hK00 : 0 ≤ K₀ := by
    rw [hK₀]
    positivity
  have hCs0 : 0 ≤ Cs := by linarith
  obtain ⟨n, hnd⟩ : ∃ n : ℕ, n = Fintype.card g.X := ⟨_, rfl⟩
  obtain ⟨c3, hc3⟩ : ∃ c : ℝ, c = (Nat.factorial 8 : ℝ) * (B * Real.exp K₀) * Cs^8 :=
    ⟨_, rfl⟩
  have hc30 : 0 ≤ c3 := by
    rw [hc3]
    positivity
  obtain ⟨c4, hc4⟩ : ∃ c : ℝ, c = (max 1 (n : ℝ))^8 * c3^n := ⟨_, rfl⟩
  have hc40 : 0 ≤ c4 := by
    rw [hc4]
    positivity
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = p + 8 * n := ⟨_, rfl⟩
  refine ⟨2^8 * C * c4 * (m.factorial * Real.exp 1), by positivity,
    fun e he w hw z => ?_⟩
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = coordSq z := ⟨_, rfl⟩
  rw [← hN]
  have hN0 : 0 ≤ N := hN ▸ coordSq_nonneg z
  have hN1 : 1 ≤ 1 + N := by linarith
  have hsite : ∀ x : g.X, JetAt 8 (fun w => e (S.sx w z x)) w
      (c3 * (1 + N)^8 * Real.exp (-(K₀/8) * ‖euclidSite z x‖^2)) := by
    intro x
    have hs := hsx w hw z x
    rw [← hN] at hs
    have h1 := hs.comp (g := e) (he _)
    have h2 : (1 : ℝ) ≤ Cs * (1 + N) := one_le_mul_of_one_le_of_one_le hCs hN1
    refine h1.mono ?_
    rw [max_eq_right h2]
    have h3 := S.sx_lower (Near.good S (hn w hw)) z x
    have h4 : Real.exp (-K₀ * S.sx w z x) ≤
        Real.exp K₀ * Real.exp (-(K₀/8) * ‖euclidSite z x‖^2) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have := mul_le_mul_of_nonneg_left h3 hK00
      linarith
    have h5 := mul_le_mul_of_nonneg_left h4 hB
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5 (by positivity))
      (pow_nonneg (by linarith) 8)).trans_eq ?_
    rw [hc3]
    ring
  have hprod := Tools.jetAt_finset_prod (r := 8) (x := w) Finset.univ fun x _ => hsite x
  have hprodB : (max 1 (Finset.univ.card (α := g.X) : ℝ))^8 *
      ∏ x : g.X, c3 * (1 + N)^8 * Real.exp (-(K₀/8) * ‖euclidSite z x‖^2) =
        c4 * (1 + N)^(8*n) * Real.exp (-(K₀/8) * N) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← hnd, ← Real.exp_sum,
      ← Finset.mul_sum, hN, hc4, mul_pow, ← pow_mul]
    unfold coordSq
    ring
  have hpz := hpre w hw z
  rw [← hN] at hpz
  refine (hpz.mul (hprod.mono hprodB.le)).mono ?_
  have hpow := pow_le_factorial_exp (x := 1 + N) (by linarith) m
  have hexp : Real.exp (1 + N) * Real.exp (Q * N) * Real.exp (-(K₀/8) * N) =
      Real.exp 1 * Real.exp (-N) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, hK₀]
    congr 1
    ring
  have h6 : 0 ≤ 2^8 * C * c4 := by positivity
  calc 2^8 * (C * (1 + N)^p * Real.exp (Q * N)) *
        (c4 * (1 + N)^(8*n) * Real.exp (-(K₀/8) * N))
      = 2^8 * C * c4 * (1 + N)^m * (Real.exp (Q * N) * Real.exp (-(K₀/8) * N)) := by
        rw [hm, pow_add]
        ring
    _ ≤ 2^8 * C * c4 * (m.factorial * Real.exp (1 + N)) *
        (Real.exp (Q * N) * Real.exp (-(K₀/8) * N)) := by
        gcongr
    _ = 2^8 * C * c4 * m.factorial *
        (Real.exp (1 + N) * Real.exp (Q * N) * Real.exp (-(K₀/8) * N)) := by ring
    _ = 2^8 * C * c4 * (m.factorial * Real.exp 1) * Real.exp (-N) := by
        rw [hexp]
        ring

/-- At each coordinate the jets of the integrand are Lipschitz in the jets of the profile. -/
theorem exists_integrand_sub_jets {K : Set (g.Y → Amb (d+1))} (hK : IsCompact K)
    (hn : ∀ w ∈ K, S.Near w) (F : Config g.X (d+1) → ℝ)
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension F) (ambientChart univ))
    {B : ℝ} (hB : 0 ≤ B) {w : g.Y → Amb (d+1)} (hw : w ∈ K) (z : EuclidCoords g.X d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (e e' : ℝ → ℝ) (ε : ℝ), (∀ t, 0 ≤ t → JetAt 8 e t B) →
      (∀ t, 0 ≤ t → JetAt 8 e' t B) → (∀ t, JetAt 8 (fun s => e s - e' s) t ε) →
      JetAt 8 (fun w => S.integrand F e w z - S.integrand F e' w z) w (C * ε) := by
  obtain ⟨Cs, hCs, hsx⟩ := S.exists_sx_jets hK hn
  obtain ⟨C, Q, p, hC, hQ, hpre⟩ := S.exists_pre_jets hK hn F hF
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = coordSq z := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := hN ▸ coordSq_nonneg z
  have h2 : (1 : ℝ) ≤ Cs * (1 + N) :=
    one_le_mul_of_one_le_of_one_le hCs (by linarith)
  obtain ⟨c1, hc1⟩ : ∃ c : ℝ, c = (Nat.factorial 8 : ℝ) * (Cs * (1 + N))^8 := ⟨_, rfl⟩
  have hc10 : 0 ≤ c1 := by
    have : 0 ≤ Cs * (1 + N) := by linarith
    rw [hc1]
    positivity
  obtain ⟨c, hc, hdiff⟩ := exists_jetAt_prod_sub (H := g.Y → Amb (d+1)) 8
    (Finset.univ : Finset g.X) (B := c1 * B) (mul_nonneg hc10 hB)
  obtain ⟨A, hA⟩ : ∃ c : ℝ, c = C * (1 + N)^p * Real.exp (Q * N) := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by
    have : 0 ≤ 1 + N := by linarith
    rw [hA]
    positivity
  refine ⟨2^8 * A * (c * c1), by positivity, fun e e' ε he he' hee => ?_⟩
  have hcomp : ∀ (f : ℝ → ℝ) (E : ℝ) (x : g.X), JetAt 8 f (S.sx w z x) E →
      JetAt 8 (fun w => f (S.sx w z x)) w (c1 * E) := by
    intro f E x hf
    have h1 := (hsx w hw z x).comp (g := f) hf
    refine h1.mono (le_of_eq ?_)
    rw [← hN, max_eq_right h2, hc1]
    ring
  have hs0 := fun x => S.sx_nonneg (Near.good S (hn w hw)) z x
  have hd := hdiff (fun x w => e (S.sx w z x)) (fun x w => e' (S.sx w z x)) w (c1 * ε)
    (fun x _ => hcomp e B x (he _ (hs0 x))) (fun x _ => hcomp e' B x (he' _ (hs0 x)))
    (fun x _ => hcomp (fun s => e s - e' s) ε x (hee _))
  have hpz := hpre w hw z
  rw [← hN, ← hA] at hpz
  refine ((hpz.mul hd).congr (Eventually.of_forall fun w => ?_)).mono (le_of_eq ?_)
  · simp only [integrand]
    ring
  · ring

end Setup

end

end SigmaModel.ConditionalWallLimit
