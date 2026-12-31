module

public import SigmaModel.Proofs.Stiff.RegularPotentialJets.Area
public import SigmaModel.Proofs.Stiff.RegularPotentialJets.Sums
public import SigmaModel.Proofs.Hist.PartitionSmooth.Ambient

/-!
# RegularPotentialJets (p.grad.regular, P2:L2643–2646)

All mixed derivatives through order eight of the regular potential, at every value of the fine
coordinates. The potential is the composition of the incoming energy and the noise term with the
folded spins (`SpinLiftJets` and `RegularFieldControl`), plus the difference of two quadratic
terms in the moving frames and the logarithms of the area.
-/

public section

open Set Filter
open scoped Topology

namespace SigmaModel.RegularPotentialJets

open SigmaModel.Compact SigmaModel.Stiff ConditionalTaylor

variable {K : Consts} {d : ℕ}

/-- The incoming energy with the noise term, as a function of both fields. -/
@[expose] noncomputable def incomingField {g : Grid} (D : ConditionalData g d) :
    Config g.X (d+1) × Config g.Y (d+1) → ℝ :=
  fun r => D.incoming.U r.1 + g.Wzero D.φ r.1 r.2

/-- The composition with the spins, on the space of the mixed derivatives. -/
@[expose] noncomputable def liftTerm (P : Pt K d) (p : P.Par) : ℝ :=
  normalizedExtension (fun V' => P.D.spinLift P.V P.E (incomingField P.D) V' p.2) p.1

private theorem nExt_of_ne {X F : Type*} [Zero F] {n : ℕ} (U : Config X n → F)
    {v : X → Amb n} (hv : ∀ x, v x ≠ 0) :
    normalizedExtension U v = U (fun x => unitSpin (v x) (hv x)) := by
  rw [normalizedExtension, dite_eq_left hv]

private theorem potential_split (P : Pt K d) {p : P.Par} (hp : p ∈ P.Q.U) :
    normalizedExtension (fun V' => P.D.family P.V P.E none V' p.2) p.1 =
      liftTerm P p + quadTerm P p + areaTerm P p := by
  have hv : ∀ Y, p.1 Y ≠ 0 := P.V_ne hp
  unfold liftTerm
  rw [nExt_of_ne _ hv, nExt_of_ne _ hv]
  set V' : Config P.g.Y (d+1) := fun Y => unitSpin (p.1 Y) (hv Y) with hV'
  set F := P.D.localFrame P.V P.E V' with hF
  have hz (x : P.g.X) : F x (euclidSite p.2 x) = zf P x p := by
    change transport (P.D.pred P.V x) (P.D.pred V' x) (P.E x (P.read x p)) = _
    rw [P.E_eq]
    rfl
  have hu (x : P.g.X) :
      F x (cutCoord P.D.trunc P.D.tests.τ (euclidSite p.2 x)) = P.ex x p := by
    change transport (P.D.pred P.V x) (P.D.pred V' x) (P.E x (P.uu x p)) = _
    rw [P.E_eq]
    rfl
  have hq : P.D.quad F (euclidSite p.2) -
      P.D.quad F (fun x => cutCoord P.D.trunc P.D.tests.τ (euclidSite p.2 x)) =
        quadTerm P p := by
    unfold ConditionalData.quad quadTerm pairTerm
    simp only [hz, hu]
    rw [← sub_div, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [← hq]
  change normalizedExtension (fun q => P.D.incoming.U q + P.g.Wzero P.D.φ q V')
        (P.D.q V' F p.2) + P.D.quad F (euclidSite p.2) -
      P.D.quad F (fun x => cutCoord P.D.trunc P.D.tests.τ (euclidSite p.2 x)) + areaTerm P p =
    normalizedExtension (fun q => P.D.incoming.U q + P.g.Wzero P.D.φ q V')
        (P.D.q V' F p.2) +
      (P.D.quad F (euclidSite p.2) -
        P.D.quad F (fun x => cutCoord P.D.trunc P.D.tests.τ (euclidSite p.2 x))) + areaTerm P p
  ring

/-- The folded spins and the coarse field as one configuration. -/
private noncomputable def spinState (P : Pt K d) (p : P.Par) :
    P.g.X ⊕ P.g.Y → Amb (d+1) :=
  Sum.elim (fun x => P.qx x p) p.1

private theorem liftTerm_eq (P : Pt K d) {p : P.Par} (hp : p ∈ P.Q.U) :
    liftTerm P p =
      normalizedExtension (incomingField P.D ∘ splitState) (spinState P p) := by
  have hv : ∀ Y, p.1 Y ≠ 0 := P.V_ne hp
  have hq (x : P.g.X) : P.qx x p ≠ 0 := by
    rw [← norm_ne_zero_iff, P.norm_qx hp]
    exact one_ne_zero
  have hs : ∀ k, spinState P p k ≠ 0 := fun k => by
    rcases k with x | Y
    · exact hq x
    · exact hv Y
  unfold liftTerm
  rw [nExt_of_ne _ hv, nExt_of_ne _ hs]
  set V' : Config P.g.Y (d+1) := fun Y => unitSpin (p.1 Y) (hv Y) with hV'
  have hqeq : P.D.q V' (P.D.localFrame P.V P.E V') p.2 = fun x => P.qx x p := by
    funext x
    change Real.sqrt (1 - ‖P.uu x p‖ ^ 2) • P.D.pred V' x +
      transport (P.D.pred P.V x) (P.D.pred V' x) (P.E x (P.uu x p)) = _
    rw [P.E_eq]
    rfl
  change normalizedExtension (fun q => incomingField P.D (q, V'))
    (P.D.q V' (P.D.localFrame P.V P.E V') p.2) = _
  rw [hqeq, nExt_of_ne _ hq]
  rfl

private theorem liftTerm_smooth (P : Pt K d)
    (hF : Hist.SmoothOn (incomingField P.D) (chart P.D.tests.τ ×ˢ chart (4 * P.D.tests.τ)))
    (m : ℕ) : ContDiffAt ℝ m (liftTerm P) P.p₀ := by
  have htop : ((m : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr le_top
  have hmem : P.p₀ ∈ P.Q.U := P.Q.mem
  have hopen : IsOpen (ambientChart (splitState ⁻¹'
      (chart (n := d+1) (R := P.g.fine) P.D.tests.τ ×ˢ
        chart (n := d+1) (R := P.g.coarse) (4 * P.D.tests.τ)))) :=
    HistoryPartitionSmooth.isOpen_chartSet
      ((CompactLocalCentres.isOpen_chart _).prod (CompactLocalCentres.isOpen_chart _))
  have hq (x : P.g.X) : P.qx x P.p₀ ≠ 0 := by
    rw [← norm_ne_zero_iff, P.norm_qx hmem]
    exact one_ne_zero
  have hv : ∀ Y, P.p₀.1 Y ≠ 0 := P.V_ne hmem
  have hs : ∀ k, spinState P P.p₀ k ≠ 0 := fun k => by
    rcases k with x | Y
    · exact hq x
    · exact hv Y
  have hhat {v : Amb (d+1)} (h : ‖v‖ = 1) : hat v = v := by
    rw [hat, h, inv_one, one_smul]
  have hin : spinState P P.p₀ ∈ ambientChart (splitState ⁻¹'
      (chart P.D.tests.τ ×ˢ chart (4 * P.D.tests.τ))) := by
    refine ⟨hs, ?_, ?_⟩
    · intro e
      change ‖hat (P.qx e.1 P.p₀) - hat (P.qx e.tip P.p₀)‖ < P.D.tests.τ
      rw [hhat (P.norm_qx hmem _), hhat (P.norm_qx hmem _)]
      exact P.qx_chord hmem e.1 e.2
    · intro e
      have h := P.chartV e
      change ‖hat (P.V e.1 : Amb (d+1)) - hat (P.V e.tip : Amb (d+1))‖ < 4 * P.D.tests.τ
      rw [hhat (norm_spin _), hhat (norm_spin _)]
      have hτ : 0 < P.D.tests.τ := P.τ_pos
      unfold chord at h
      linarith
  obtain ⟨F⟩ := funs_exist d K.χ
  obtain ⟨_, _, hqx⟩ := Pt.qx_sub_bd (K := K) F
  have hΦ : ContDiffAt ℝ m (spinState P) P.p₀ := by
    refine contDiffAt_pi.mpr fun k => ?_
    rcases k with x | Y
    · have h : ContDiffOn ℝ (⊤ : ℕ∞) (fun p => P.qx x p) P.Q.U :=
        ((hqx P x).smooth.add (contDiffOn_const (c := P.qx x P.p₀))).congr
          fun p _ => (sub_add_cancel _ _).symm
      exact (h.contDiffAt (P.Q.isOpen.mem_nhds hmem)).of_le htop
    · exact ((contDiff_apply ℝ (Amb (d+1)) Y).comp contDiff_fst).contDiffAt
  have hG : ContDiffAt ℝ m (normalizedExtension (incomingField P.D ∘ splitState))
      (spinState P P.p₀) := (ContDiffOn.contDiffAt hF (hopen.mem_nhds hin)).of_le htop
  refine (hG.comp P.p₀ hΦ).congr_of_eventuallyEq ?_
  filter_upwards [P.Q.isOpen.mem_nhds hmem] with p hp
  exact liftTerm_eq P hp

private theorem conditionalJet_eq (P : Pt K d)
    (F : Config P.g.Y (d+1) → EuclidCoords P.g.X d → ℝ) :
    conditionalJet F P.V P.z P.I P.v =
      iteratedFDeriv ℝ P.m (fun p : P.Par => normalizedExtension (fun V' => F V' p.2) p.1)
        P.p₀ P.dir := by
  unfold conditionalJet
  change iteratedFDeriv ℝ P.m _ P.p₀ _ = iteratedFDeriv ℝ P.m _ P.p₀ _
  congr 1
  funext i
  unfold Pt.dir
  rcases hi : P.I i with y | Y <;> rfl

/-- The derivatives of the potential split into those of its three parts. -/
private theorem jet_split (P : Pt K d) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hF : Hist.SmoothOn (incomingField P.D) (chart P.D.tests.τ ×ˢ chart (4 * P.D.tests.τ)))
    (hquad : ContDiffOn ℝ (⊤ : ℕ∞) (quadTerm P) (scaled P t ht ht1).U) :
    conditionalJet (P.D.family P.V P.E none) P.V P.z P.I P.v =
      conditionalJet (P.D.spinLift P.V P.E (incomingField P.D)) P.V P.z P.I P.v +
        (scaled P t ht ht1).jet (quadTerm P) (a := P.m) (fun i => i) +
        (scaled P t ht ht1).jet (areaTerm P) (a := P.m) (fun i => i) := by
  have htop : ((P.m : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr le_top
  have hmem : P.p₀ ∈ P.Q.U := P.Q.mem
  have h1 := liftTerm_smooth P hF P.m
  have h2 : ContDiffAt ℝ P.m (quadTerm P) P.p₀ :=
    (hquad.contDiffAt (P.Q.isOpen.mem_nhds hmem)).of_le htop
  have h3 : ContDiffAt ℝ P.m (areaTerm P) P.p₀ :=
    ((areaTerm_smooth P).of_le htop).contDiffAt
  have he : (fun p : P.Par => normalizedExtension
        (fun V' => P.D.family P.V P.E none V' p.2) p.1) =ᶠ[𝓝 P.p₀]
      liftTerm P + quadTerm P + areaTerm P := by
    filter_upwards [P.Q.isOpen.mem_nhds hmem] with p hp
    exact potential_split P hp
  have h12 : ContDiffAt ℝ P.m (liftTerm P + quadTerm P) P.p₀ := h1.add h2
  have hsum : iteratedFDeriv ℝ P.m (liftTerm P + quadTerm P + areaTerm P) P.p₀ =
      iteratedFDeriv ℝ P.m (liftTerm P) P.p₀ + iteratedFDeriv ℝ P.m (quadTerm P) P.p₀ +
        iteratedFDeriv ℝ P.m (areaTerm P) P.p₀ := by
    rw [iteratedFDeriv_add_apply h12 h3, iteratedFDeriv_add_apply h1 h2]
  rw [conditionalJet_eq, conditionalJet_eq, (he.iteratedFDeriv ℝ P.m).self_of_nhds, hsum]
  rfl

/-- The quadratic term, P2:L2645: its derivatives are bounded by the squares of the fine
coordinates seen from the block of any label. -/
private theorem quad_bound (P : Pt K d) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    {Cq Kr Kc rate : ℝ} (hCq : 0 ≤ Cq) (hKr : 0 ≤ Kr) (hKc : 0 ≤ Kc)
    (hrate : rate ≤ K.r / 4) (hA : (P.g.A P.D.φ P.D.incoming.K).transpose =
      P.g.A P.D.φ P.D.incoming.K)
    (hjet : ‖(scaled P t ht ht1).jet (quadTerm P) (a := P.m) (fun i => i)‖ ≤
      t ^ ((0 : ℤ) - P.m) * ∑ x, ∑ y, |P.g.A P.D.φ P.D.incoming.K x y / 2| *
        (Cq * (1 + ‖euclidSite P.z x‖) * (1 + ‖euclidSite P.z y‖) *
          Real.exp (K.r * P.dist (P.g.index x) (P.g.index y))) *
        (scaled P t ht ht1).wt (P.g.index x) 0 (a := P.m) (fun i => i))
    (hrow : ∀ x, ∑ y, |P.g.A P.D.φ P.D.incoming.K x y| *
      Real.exp (3 / 2 * K.r * P.dist (P.g.index x) (P.g.index y)) ≤ Kr)
    (hcol : ∀ Y, ∑ x, Real.exp (-(K.r / 2) * P.dist (P.g.index x) Y) ≤ Kc)
    (i : Fin P.m) :
    ‖(scaled P t ht ht1).jet (quadTerm P) (a := P.m) (fun i => i)‖ ≤
      t ^ ((0 : ℤ) - P.m) * (Cq * (Kr * (Kc + 1))) *
        siteWeight rate P.z (blockLabel P.g (P.I i)) *
        Real.exp (-rate * diameter (blockLabel P.g ∘ P.I)) := by
  set A := P.g.A P.D.φ P.D.incoming.K with hAdef
  set R : P.g.X → ℝ := fun x => (scaled P t ht ht1).reach (P.g.index x) (a := P.m) (fun i => i)
    with hR
  set D : ℝ := (diameter (blockLabel P.g ∘ P.I) : ℝ) with hD
  set Y₀ := blockLabel P.g (P.I i) with hY₀
  have hr : 0 ≤ K.r := K.r_nonneg
  have hD0 : 0 ≤ D := Nat.cast_nonneg _
  have hcomm (a b : P.g.Y) : P.dist a b = P.dist b a :=
    congrArg Nat.cast (Bg.PathGeometry.dist_comm _ _)
  have htri (a b c : P.g.Y) : P.dist a c ≤ P.dist a b + P.dist b c := by
    change (siteDist a c : ℝ) ≤ siteDist a b + siteDist b c
    exact_mod_cast Bg.PathGeometry.dist_triangle a b c
  have hR1 (x : P.g.X) : P.dist (P.g.index x) Y₀ ≤ R x :=
    JetData.le_reach (Q := scaled P t ht ht1) (z := P.g.index x) (a := P.m) (fun i => i) i
  have hR2 (x : P.g.X) : D / 2 ≤ R x := by
    have : Nonempty (Fin P.m) := ⟨i⟩
    obtain ⟨⟨u, w⟩, hmax⟩ := Finite.exists_max fun q : Fin P.m × Fin P.m =>
      siteDist (blockLabel P.g (P.I q.1)) (blockLabel P.g (P.I q.2))
    have hdiam : diameter (blockLabel P.g ∘ P.I) ≤
        siteDist (blockLabel P.g (P.I u)) (blockLabel P.g (P.I w)) :=
      ciSup_le fun a => ciSup_le fun b => hmax (a, b)
    have hu : P.dist (P.g.index x) (P.lab u) ≤ R x :=
      JetData.le_reach (Q := scaled P t ht ht1) (z := P.g.index x) (a := P.m) (fun i => i) u
    have hw : P.dist (P.g.index x) (P.lab w) ≤ R x :=
      JetData.le_reach (Q := scaled P t ht ht1) (z := P.g.index x) (a := P.m) (fun i => i) w
    have h : D ≤ P.dist (P.lab u) (P.lab w) := by
      change (diameter (blockLabel P.g ∘ P.I) : ℝ) ≤
        (siteDist (blockLabel P.g (P.I u)) (blockLabel P.g (P.I w)) : ℝ)
      exact_mod_cast hdiam
    have h' := htri (P.lab u) (P.g.index x) (P.lab w)
    rw [hcomm (P.lab u) (P.g.index x)] at h'
    linarith
  have hwt (x : P.g.X) : (scaled P t ht ht1).wt (P.g.index x) 0 (a := P.m) (fun i => i) =
      Real.exp (-K.r * R x) := by
    change Real.exp (-K.r * max 0 (R x)) = _
    have h0 : 0 ≤ R x :=
      JetData.reach_nonneg (Q := scaled P t ht ht1) (z := P.g.index x) (a := P.m) (fun i => i)
    rw [max_eq_right h0]
  have hsym (x y : P.g.X) : |A x y| = |A y x| := by
    have h := congrFun (congrFun hA y) x
    rw [Matrix.transpose_apply] at h
    rw [h]
  have hsum := double_sum_bound P.g.index P.dist hcomm htri (fun x y => |A x y|) hsym
    (fun _ _ => abs_nonneg _) (fun x => ‖euclidSite P.z x‖) R Y₀ hr hR1 hR2 hKr hKc hrow
    (fun _ _ => Nat.cast_nonneg _) (hcol Y₀)
  set W := ∑ x, Real.exp (-(K.r / 2) * P.dist (P.g.index x) Y₀) * ‖euclidSite P.z x‖ ^ 2
    with hW
  have hW0 : 0 ≤ W :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)
  have hweight : 1 + W ≤ siteWeight rate P.z Y₀ := by
    refine add_le_add le_rfl (Finset.sum_le_sum fun x _ => ?_)
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
    rw [hcomm]
    change -(K.r / 2) * P.dist Y₀ (P.g.index x) ≤ -rate * P.dist Y₀ (P.g.index x)
    have h0 : 0 ≤ P.dist Y₀ (P.g.index x) := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right (show rate ≤ K.r / 2 by linarith) h0]
  have hexp : Real.exp (-(K.r / 4) * D) ≤ Real.exp (-rate * D) := by
    refine Real.exp_le_exp.mpr ?_
    nlinarith [mul_le_mul_of_nonneg_right hrate hD0]
  have hT : 0 ≤ t ^ ((0 : ℤ) - P.m) := (zpow_pos ht _).le
  have hsplit : ∑ x, ∑ y, |A x y / 2| *
        (Cq * (1 + ‖euclidSite P.z x‖) * (1 + ‖euclidSite P.z y‖) *
          Real.exp (K.r * P.dist (P.g.index x) (P.g.index y))) *
        (scaled P t ht ht1).wt (P.g.index x) 0 (a := P.m) (fun i => i) =
      Cq / 2 * ∑ x, ∑ y, |A x y| * (1 + ‖euclidSite P.z x‖) * (1 + ‖euclidSite P.z y‖) *
        Real.exp (K.r * P.dist (P.g.index x) (P.g.index y)) * Real.exp (-K.r * R x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hwt, abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
    ring
  rw [hsplit] at hjet
  have hW' : 0 ≤ siteWeight rate P.z Y₀ := le_trans (by linarith) hweight
  have h := mul_le_mul_of_nonneg_left (hsum.trans (mul_le_mul
    (mul_le_mul_of_nonneg_left hexp (by positivity)) hweight (by linarith)
    (by positivity))) (div_nonneg hCq zero_le_two)
  refine hjet.trans ((mul_le_mul_of_nonneg_left h hT).trans_eq ?_)
  ring

/-- The three parts together, at one base point. The scale of the jet data is `τ` when a
fine coordinate at a label lies outside the region where the cutoff is the identity. -/
private theorem point_bound (P : Pt K d) {rs CL Cq Ca Kr Kc : ℝ} (hCL : 0 ≤ CL)
    (hCq : 0 ≤ Cq) (hCa : 0 ≤ Ca) (hKr : 0 ≤ Kr) (hKc : 0 ≤ Kc) (hm1 : 1 ≤ P.m)
    (hm8 : P.m ≤ 8) (hb : (P.D.tests.τ ^ 2)⁻¹ ≤ P.D.b)
    (hA : (P.g.A P.D.φ P.D.incoming.K).transpose = P.g.A P.D.φ P.D.incoming.K)
    (hF : Hist.SmoothOn (incomingField P.D) (chart P.D.tests.τ ×ˢ chart (4 * P.D.tests.τ)))
    (hlift : |conditionalJet (P.D.spinLift P.V P.E (incomingField P.D)) P.V P.z P.I P.v| ≤
      CL * cutLoss P.D.tests.τ P.z P.I *
        Real.exp (-rs * diameter (blockLabel P.g ∘ P.I)))
    (hquad : ∀ (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1),
      (t = P.τ ∨ (t = 1 ∧ ∀ i y, P.I i = .inl y → ‖euclidSite P.z y‖ < P.τ / 32)) →
      ContDiffOn ℝ (⊤ : ℕ∞) (quadTerm P) (scaled P t ht ht1).U ∧
      ∀ a ≤ 8, ∀ J : Fin a → Fin P.m,
        ‖(scaled P t ht ht1).jet (quadTerm P) J‖ ≤ t ^ ((0 : ℤ) - a) *
          ∑ x, ∑ y, |P.g.A P.D.φ P.D.incoming.K x y / 2| *
            (Cq * (1 + ‖euclidSite P.z x‖) * (1 + ‖euclidSite P.z y‖) *
              Real.exp (K.r * P.dist (P.g.index x) (P.g.index y))) *
            (scaled P t ht ht1).wt (P.g.index x) 0 J)
    (harea : ∀ (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1),
      (t = P.τ ∨ (t = 1 ∧ ∀ i y, P.I i = .inl y → ‖euclidSite P.z y‖ < P.τ / 32)) →
      1 ≤ P.D.b → ∀ a, 1 ≤ a → a ≤ 8 → ∀ J : Fin a → Fin P.m,
        ‖(scaled P t ht ht1).jet (areaTerm P) J‖ ≤ Ca * t ^ ((0 : ℤ) - a) ∧
        ((¬ ∃ x, ∀ i, P.I (J i) = .inl x) → (scaled P t ht ht1).jet (areaTerm P) J = 0))
    (hrow : ∀ x, ∑ y, |P.g.A P.D.φ P.D.incoming.K x y| *
      Real.exp (3 / 2 * K.r * P.dist (P.g.index x) (P.g.index y)) ≤ Kr)
    (hcol : ∀ Y, ∑ x, Real.exp (-(K.r / 2) * P.dist (P.g.index x) Y) ≤ Kc)
    (i : Fin P.m) :
    |conditionalJet (P.D.family P.V P.E none) P.V P.z P.I P.v| ≤
      (CL + Cq * (Kr * (Kc + 1)) + Ca) * cutLoss P.D.tests.τ P.z P.I *
        siteWeight (min rs (K.r / 4)) P.z (blockLabel P.g (P.I i)) *
        Real.exp (-min rs (K.r / 4) * diameter (blockLabel P.g ∘ P.I)) := by
  classical
  have hτ : 0 < P.D.tests.τ := P.τ_pos
  have hτ16 : P.D.tests.τ ≤ 1 / 16 := P.τ_le
  have hcase : ∃ t : ℝ, ∃ ht : 0 < t, ∃ ht1 : t ≤ 1,
      (t = P.τ ∨ (t = 1 ∧ ∀ i y, P.I i = .inl y → ‖euclidSite P.z y‖ < P.τ / 32)) ∧
      t ^ ((0 : ℤ) - P.m) = cutLoss P.D.tests.τ P.z P.I := by
    by_cases h : ∃ x, (∃ i, P.I i = .inl x) ∧ P.D.tests.τ / 32 ≤ ‖euclidSite P.z x‖
    · refine ⟨P.D.tests.τ, hτ, hτ16.trans (by norm_num), .inl rfl, ?_⟩
      rw [zero_sub, zpow_neg, zpow_natCast]
      unfold cutLoss
      rw [ite_eq_left h]
    · refine ⟨1, one_pos, le_rfl, .inr ⟨rfl, fun j y hj => ?_⟩, ?_⟩
      · exact lt_of_not_ge fun hle => h ⟨y, ⟨j, hj⟩, hle⟩
      · rw [one_zpow]
        unfold cutLoss
        rw [ite_eq_right h]
  obtain ⟨t, ht, ht1, hcase, hcut⟩ := hcase
  have hb1 : 1 ≤ P.D.b := by
    refine le_trans ?_ hb
    exact (one_le_inv₀ (pow_pos hτ 2)).mpr (pow_le_one₀ hτ.le (hτ16.trans (by norm_num)))
  obtain ⟨hqs, hqj⟩ := hquad t ht ht1 hcase
  have hsplit := jet_split P ht ht1 hF hqs
  have hq := quad_bound P ht ht1 (rate := min rs (K.r / 4)) hCq hKr hKc (min_le_right _ _)
    hA (hqj P.m hm8 fun i => i) hrow hcol i
  obtain ⟨haj, haz⟩ := harea t ht ht1 hcase hb1 P.m hm1 hm8 (fun i => i)
  have hT0 : 0 ≤ cutLoss P.D.tests.τ P.z P.I := by
    rw [← hcut]; exact (zpow_pos ht _).le
  have hW1 : 1 ≤ siteWeight (min rs (K.r / 4)) P.z (blockLabel P.g (P.I i)) :=
    le_add_of_nonneg_right
      (Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))
  have hDm0 : (0 : ℝ) ≤ diameter (blockLabel P.g ∘ P.I) := Nat.cast_nonneg _
  have h1 : |conditionalJet (P.D.spinLift P.V P.E (incomingField P.D)) P.V P.z P.I P.v| ≤
      CL * cutLoss P.D.tests.τ P.z P.I *
        siteWeight (min rs (K.r / 4)) P.z (blockLabel P.g (P.I i)) *
        Real.exp (-min rs (K.r / 4) * diameter (blockLabel P.g ∘ P.I)) := by
    have hexp : Real.exp (-rs * diameter (blockLabel P.g ∘ P.I)) ≤
        Real.exp (-min rs (K.r / 4) * diameter (blockLabel P.g ∘ P.I)) := by
      refine Real.exp_le_exp.mpr ?_
      have h := mul_le_mul_of_nonneg_right (min_le_left rs (K.r / 4)) hDm0
      linarith
    refine hlift.trans (mul_le_mul ?_ hexp (Real.exp_nonneg _)
      (mul_nonneg (mul_nonneg hCL hT0) (zero_le_one.trans hW1)))
    exact le_mul_of_one_le_right (mul_nonneg hCL hT0) hW1
  have h2 : |(scaled P t ht ht1).jet (quadTerm P) (a := P.m) (fun i => i)| ≤
      Cq * (Kr * (Kc + 1)) * cutLoss P.D.tests.τ P.z P.I *
        siteWeight (min rs (K.r / 4)) P.z (blockLabel P.g (P.I i)) *
        Real.exp (-min rs (K.r / 4) * diameter (blockLabel P.g ∘ P.I)) := by
    rw [← Real.norm_eq_abs]
    refine hq.trans_eq ?_
    rw [hcut]
    ring
  have h3 : |(scaled P t ht ht1).jet (areaTerm P) (a := P.m) (fun i => i)| ≤
      Ca * cutLoss P.D.tests.τ P.z P.I *
        siteWeight (min rs (K.r / 4)) P.z (blockLabel P.g (P.I i)) *
        Real.exp (-min rs (K.r / 4) * diameter (blockLabel P.g ∘ P.I)) := by
    rw [← Real.norm_eq_abs]
    by_cases hex : ∃ x, ∀ j, P.I j = .inl x
    · obtain ⟨x, hx⟩ := hex
      have hD0 : diameter (blockLabel P.g ∘ P.I) = 0 := by
        have : Nonempty (Fin P.m) := ⟨i⟩
        refine Nat.le_zero.mp (ciSup_le fun j => ciSup_le fun k => ?_)
        change siteDist (blockLabel P.g (P.I j)) (blockLabel P.g (P.I k)) ≤ 0
        rw [hx j, hx k]
        exact ((Bg.PathGeometry.dist_zero_iff _ _).mpr rfl).le
      rw [hD0, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]
      refine haj.trans ?_
      rw [hcut]
      exact le_mul_of_one_le_right (mul_nonneg hCa hT0) hW1
    · rw [haz hex, norm_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg hCa hT0) (zero_le_one.trans hW1))
        (Real.exp_nonneg _)
  rw [hsplit]
  refine (abs_add_three _ _ _).trans ?_
  refine (add_le_add (add_le_add h1 h2) h3).trans_eq ?_
  ring

end SigmaModel.RegularPotentialJets

namespace SigmaModel

open SigmaModel.Compact SigmaModel.Stiff ConditionalTaylor RegularPotentialJets

/-- All mixed derivatives of the regular potential through order eight, P2:L2643–2646, from the
composition with the spins and the control of the incoming energy. -/
theorem RegularPotentialJets.proof_of (hS : SpinLiftJets.Stmt)
    (hC : RegularFieldControl.Stmt) : RegularPotentialJets.Stmt := by
  intro d hd c B a hc hB ha trunc
  obtain ⟨rs, hrs, L₁, _, hS⟩ := hS d hd c B a hc hB ha trunc 1 one_pos
  set r : ℝ := min (a / 16) (1 / 16) with hr
  have hr0 : 0 < r := lt_min (by positivity) (by norm_num)
  have hra : r ≤ a / 16 := min_le_left _ _
  obtain ⟨S, _, hmom⟩ := CompactForce.radial_moment (a / 2) (by positivity) 2
  obtain ⟨S₁, hS₁0, hS₁⟩ := CompactForce.radial_moment (a / 2) (by positivity) 0
  obtain ⟨S₂, hS₂0, hS₂⟩ := CompactForce.radial_moment (r / 2) (by positivity) 0
  let K : Consts :=
    { B := B
      a := a
      S := max 1 S
      r := r
      χ := trunc
      B_pos := hB
      a_pos := ha
      S_pos := le_max_left _ _
      r_nonneg := hr0.le
      r_le := hra.trans (by linarith)
      r_le' := min_le_right _ _
      moment := fun R _ x => (hmom R x).trans (le_max_right _ _) }
  refine ⟨min rs (r / 4), lt_min hrs (by positivity), fun csp hcsp => ?_⟩
  refine ⟨max L₁ (max 10 ⌈48 * B * max 1 S⌉₊),
    le_trans (le_max_left 10 _) (le_max_right _ _), fun L hL hLc M hM => ?_⟩
  have hL10 : 10 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  obtain ⟨CS, τS, hCS, hτS, hτS1, hS⟩ := hS L (le_trans (le_max_left _ _) hL)
  obtain ⟨CF, τF, hCF, hτF, _, hC⟩ := hC d hd c B csp hc hB hcsp L hL10 hLc M hM
  obtain ⟨Cq, hCq, hquadjet⟩ := quadTerm_jet K d
  obtain ⟨Ca, hCa, harea⟩ := areaTerm_jet K d
  set BS : ℝ := B * max 1 S with hBS
  set Z : ℝ := 16 + 128 * BS + 128 * BS ^ 2 with hZ
  have hBS0 : 0 ≤ BS := mul_nonneg hB.le (zero_le_one.trans (le_max_left _ _))
  have hZ0 : 0 < Z := by positivity
  set Kr : ℝ := (B + 1) * Real.exp (2 * a) * ((L + 1 : ℝ) ^ 2 * S₁) with hKr
  set Kc : ℝ := (L + 1 : ℝ) ^ 2 * S₂ with hKc
  have hKr0 : 0 ≤ Kr := by positivity
  have hKc0 : 0 ≤ Kc := by positivity
  refine ⟨CS * CF + Cq * (Kr * (Kc + 1)) + Ca, min τS (min τF Z⁻¹), by positivity,
    lt_min hτS (lt_min hτF (inv_pos.mpr hZ0)), (min_le_left _ _).trans_lt hτS1, ?_⟩
  intro g hgL hg D hbump htr hτ hτ0 hb hprec hquad M' p hM' hstep V hV E hE z m hm1 hm8 I v hv i
  have hτS' : D.tests.τ ≤ τS := hτ0.trans (min_le_left _ _)
  have hτF' : D.tests.τ ≤ τF := hτ0.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hτZ : D.tests.τ ≤ Z⁻¹ := hτ0.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hfc : FieldControl D.tests.τ (incomingField D) CF (CF * (1 + M')) 1 :=
    hC g hgL hg D hbump hτ hτF' hquad M' p hM' hstep
  have hlift := hS g hgL hg D hbump htr hτ hτS' hprec (incomingField D) CF (CF * (1 + M'))
    hCF.le hfc V hV E hE z m hm1 hm8 I v hv
  have hprec' := hprec
  obtain ⟨hA, _, _, _, hsum, hpred⟩ := hprec'
  have hgL10 : 10 ≤ g.L := by rw [hgL]; exact hL10
  have hgrad : 48 * K.B * K.S ≤ g.L := by
    change 48 * B * max 1 S ≤ g.L
    rw [hgL]
    refine (Nat.le_ceil _).trans ?_
    exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  have hsmall : D.tests.τ * (16 + 128 * (K.B * K.S) + 128 * (K.B * K.S) ^ 2) ≤ 1 := by
    change D.tests.τ * Z ≤ 1
    have h := mul_le_mul_of_nonneg_right hτZ hZ0.le
    rwa [inv_mul_cancel₀ hZ0.ne'] at h
  let G : Geo K d :=
    { g := g
      D := D
      V := V
      E := E
      legal := hg
      L10 := hgL10
      grad := hgrad
      bump := hbump
      trunc := htr
      τ_pos := hτ
      τ_small := hsmall
      sum_one := hsum
      pred := hpred
      chartV := hV
      frame := hE }
  let P : Pt K d :=
    { G with
      z := z
      m := m
      I := I
      v := v
      unit := hv }
  have hrow (x : g.X) : ∑ y, |g.A D.φ D.incoming.K x y| *
      Real.exp (3 / 2 * r * siteDist (g.index x) (g.index y)) ≤ Kr := by
    rw [hKr, ← hgL]
    exact prec_row hg hgL10 D hbump hB ha hprec hquad (by linarith) hS₁ x
  have hcol (Y : g.Y) : ∑ x : g.X, Real.exp (-(r / 2) * siteDist (g.index x) Y) ≤ Kc := by
    rw [hKc, ← hgL]
    refine le_of_eq_of_le (Finset.sum_congr rfl fun x _ => ?_) (col_sum g hg hS₂ Y)
    rw [Bg.PathGeometry.dist_comm]
  exact point_bound P (rs := rs) (mul_nonneg hCS.le hCF.le) hCq hCa hKr0 hKc0 hm1 hm8 hb
    hA hfc.1 hlift (hquadjet P) (harea P) hrow hcol i

end SigmaModel
