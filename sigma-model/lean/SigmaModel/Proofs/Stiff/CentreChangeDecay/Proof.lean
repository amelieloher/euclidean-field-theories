module

public import SigmaModel.Statements.Stiff.MatchedParts
public import SigmaModel.Proofs.Stiff.CentreChangeDecay.Far
public import SigmaModel.Proofs.Stiff.DiskExtension.Main

/-!
# `CentreChangeDecay` (P2:L2842–2846)

`CentreChangeDecay.proof : CentreChangeDecay.Stmt`: a change of the coarse field on `A` changes
the potential in projection coordinates, and the derivative of this change at a fine site decays
in the distance of the site to the blocks near `A`, at a rate `rate / L`.

The difference of the two potentials is the difference of the two energies in the spins at the
centres, since the site terms cancel. Near a site far from the changed blocks the centres, the
spins and the block spin agree, so only far kinetic entries, the agreement clause of the incoming
remainder and that of the history remain.
-/

public section

namespace SigmaModel

namespace CentreChangeDecay

open Compact CentreDiskExtension Stiff Finset
open scoped Topology

variable {g : Grid} {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The tangent coordinates of the fine sites among all coordinates. -/
private noncomputable def sites (emb : g.X ↪ ι) : EuclidCoords ι d →L[ℝ] (g.X → Amb d) :=
  ContinuousLinearMap.pi fun x =>
    (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun a => ContinuousLinearMap.proj (emb x, a))

omit [Fintype ι] [DecidableEq ι] in
private theorem sites_apply (emb : g.X ↪ ι) (z : EuclidCoords ι d) (x : g.X) :
    sites emb z x = euclidSite z (emb x) := rfl

omit [Fintype ι] in
private theorem sites_single (emb : g.X ↪ ι) (x : g.X) (k : Fin d) :
    sites emb (Pi.single (emb x, k) 1) = Pi.single x (EuclideanSpace.single k 1) := by
  funext y
  ext a
  change (Pi.single (emb x, k) (1 : ℝ) : EuclidCoords ι d) (emb y, a) = _
  by_cases h : y = x
  · subst y
    simp [Pi.single_apply]
  · simp [h, emb.injective.eq_iff]

omit [Fintype ι] in
private theorem sites_single_outside (emb : g.X ↪ ι) {y : ι} (hy : y ∉ Set.range emb)
    (k : Fin d) : sites (g := g) emb (Pi.single (y, k) 1) = 0 := by
  funext x
  ext a
  change (Pi.single (y, k) (1 : ℝ) : EuclidCoords ι d) (emb x, a) = 0
  have h : emb x ≠ y := fun h => hy ⟨x, h⟩
  simp [h]

/-- The disk potential as the energy in the spins at the centres plus the site terms, which do
not depend on the coarse field. -/
private theorem diskBase_eq {D : ConditionalData g d} {V : Config g.Y (d+1)}
    {fr : Amb (d+1) → Amb d → Amb (d+1)} {Dat : Data g (d+1) d} {C Km K0 R1 : ℝ}
    {Γ ξ : g.X → g.X → ℝ} (X : AtCentres D V fr Dat C Km K0 R1 Γ ξ) (emb : g.X ↪ ι)
    (z : EuclidCoords ι d) (hz : sites emb z ∈ Data.box (g := g) (d := d) D.tests.τ) :
    diskBase D V (fun x => fr (D.centres V x)) emb z =
      energy Dat (Dat.T.spin (sites emb z)) +
        ((∑ x, Real.log (1 - ‖euclidSite z (emb x)‖ ^ 2)) / (2 * D.b) +
          ∑ y : ι, if y ∈ Set.range emb then (0 : ℝ) else ‖euclidSite z y‖ ^ 2 / 2) := by
  classical
  obtain ⟨q, _, hqe⟩ := Data.exists_config X.bounds hz
  have hspin : (fun x => spinAt (D.centres V x : Amb (d+1)) (fr (D.centres V x))
      (euclidSite z (emb x))) = fun x => (q x : Amb (d+1)) := by
    rw [hqe]
    funext x
    rw [spinAt, CentreFrame.spin, X.S_eq, X.e_eq, root_eq, sites_apply]
  have hmean (Y : g.Y) : meanL g D.φ Y (fun x => (q x : Amb (d+1))) ≠ 0 := by
    rw [hqe, ← X.φ_eq]
    exact Data.mean_ne_zero X.bounds hz Y
  have hZ : historyLog D V (fun x => (q x : Amb (d+1))) = Real.log (D.Z (q, V)) := by
    have h : (Sum.elim (fun x => (q x : Amb (d+1))) fun Y => (V Y : Amb (d+1))) =
        fun i => (joinState (q, V) i : Amb (d+1)) := by
      funext i
      rcases i with x | Y <;> rfl
    have h1 := CompactMinimumComparison.normalizedExtension_coe (D.Z ∘ splitState)
      (joinState (q, V))
    rw [historyLog, h, h1]
    rfl
  have hR : normalizedExtension (remainder D.incoming.K D.incoming.U)
      (fun x => (q x : Amb (d+1))) = D.incoming.U q - spinQuadratic D.incoming.K q :=
    CompactMinimumComparison.normalizedExtension_coe _ _
  have hQ : quadForm D.incoming.K (fun x => (q x : Amb (d+1))) =
      spinQuadratic D.incoming.K q := (rfl)
  have hG := CompactMinimumComparison.normalizedExtension_coe
    (fun q' => D.incoming.U q' + g.Wzero D.φ q' V - Real.log (D.Z (q', V)) / D.b) q
  have hE : energy Dat (Dat.T.spin (sites emb z)) =
      D.incoming.U q + g.Wzero D.φ q V - Real.log (D.Z (q, V)) / D.b := by
    rw [energy, ← hqe, X.K_eq, X.rem_eq, X.φ_eq, X.V_eq, X.lz_eq, X.b_eq, hR, hZ,
      ← Wzero_eq_blockCost D.φ q V hmean, hQ]
    ring
  rw [hE, ← add_assoc]
  unfold diskBase
  dsimp only
  rw [hspin, hG]

omit [DecidableEq ι] in
/-- The derivative of a difference of two functions which, on the disk domain, is a difference
of two functions of the fine tangent coordinates. -/
private theorem fderiv_sub_sites (emb : g.X ↪ ι) {σ : ℝ} {F₁ F₀ : EuclidCoords ι d → ℝ}
    {Φ₁ Φ₀ : (g.X → Amb d) → ℝ}
    (h : ∀ z ∈ diskDomain σ, F₁ z - F₀ z = Φ₁ (sites emb z) - Φ₀ (sites emb z))
    {z : EuclidCoords ι d} (hz : z ∈ diskDomain σ)
    (h₁ : DifferentiableAt ℝ Φ₁ (sites emb z)) (h₀ : DifferentiableAt ℝ Φ₀ (sites emb z))
    (v : EuclidCoords ι d) :
    fderiv ℝ (fun z => F₁ z - F₀ z) z v =
      fderiv ℝ Φ₁ (sites emb z) (sites emb v) - fderiv ℝ Φ₀ (sites emb z) (sites emb v) := by
  have hopen : IsOpen (diskDomain σ : Set (EuclidCoords ι d)) := by
    rw [diskDomain, Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun x => isOpen_lt ?_ continuous_const
    unfold euclidSite
    fun_prop
  have hev : (fun z => F₁ z - F₀ z) =ᶠ[𝓝 z]
      fun z => Φ₁ (sites emb z) - Φ₀ (sites emb z) :=
    Filter.eventually_of_mem (hopen.mem_nhds hz) h
  have hs : HasFDerivAt (fun z => Φ₁ (sites emb z) - Φ₀ (sites emb z))
      ((fderiv ℝ Φ₁ (sites emb z)).comp (sites emb) -
        (fderiv ℝ Φ₀ (sites emb z)).comp (sites emb)) z :=
    (h₁.hasFDerivAt.comp z (sites emb).hasFDerivAt).fun_sub
      (h₀.hasFDerivAt.comp z (sites emb).hasFDerivAt)
  rw [hev.fderiv_eq, hs.fderiv]
  rfl

private theorem norm_le_of_components (v : Amb d) {K : ℝ} (h : ∀ k, |v k| ≤ K) :
    ‖v‖ ≤ d * K := by
  have hv : v = ∑ k, EuclideanSpace.single k (v k) := by
    ext a
    simp
  calc ‖v‖ = ‖∑ k, EuclideanSpace.single k (v k)‖ := congrArg _ hv
    _ ≤ ∑ k, ‖EuclideanSpace.single k (v k)‖ := norm_sum_le _ _
    _ ≤ ∑ _k : Fin d, K := sum_le_sum fun k _ => by
      rw [PiLp.norm_single, Real.norm_eq_abs]
      exact h k
    _ = d * K := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The two exponential rates of the far terms in the common form. -/
private theorem exp_rates {L l rate csp vh : ℝ} (hL : 1 ≤ L) (hl : 0 ≤ l) (hr1 : rate ≤ 1)
    (hrv : rate ≤ vh / 8) (hcsp : 8 ≤ L * csp) (hr0 : 0 ≤ rate) :
    Real.exp (-csp * l) ≤ Real.exp (-4 * rate * l / L) ∧
      Real.exp (-vh * (l / (L + 1))) ≤ Real.exp (-4 * rate * l / L) := by
  have hL0 : 0 < L := by linarith
  constructor
  · refine Real.exp_le_exp.mpr ?_
    rw [le_div_iff₀ hL0]
    have h := mul_le_mul_of_nonneg_right (show 4 * rate ≤ L * csp by linarith) hl
    linarith
  · refine Real.exp_le_exp.mpr ?_
    have h1 : 4 * rate * (L + 1) ≤ vh * L := by
      have h2 := mul_le_mul (show 4 * rate ≤ vh / 2 by linarith)
        (show L + 1 ≤ 2 * L by linarith) (by linarith) (by linarith)
      linarith
    have h3 : 4 * rate * l ≤ vh * (l / (L + 1)) * L := by
      rw [show vh * (l / (L + 1)) * L = vh * L * l / (L + 1) by ring,
        le_div_iff₀ (by linarith)]
      have := mul_le_mul_of_nonneg_right h1 hl
      linarith
    rw [le_div_iff₀ hL0]
    linarith

end CentreChangeDecay

open CentreChangeDecay CentreDiskExtension Compact Stiff Finset in
/-- **`CentreChangeDecay`** (P2:L2842–2846). -/
theorem CentreChangeDecay.proof : CentreChangeDecay.Stmt := by
  intro d hd φ hφ c B a vh hc hB ha hvh
  obtain ⟨rate, hrate⟩ : ∃ rate : ℝ, rate = min (vh / 8) 1 := ⟨_, rfl⟩
  have hr0 : 0 < rate := hrate ▸ lt_min (by positivity) one_pos
  have hr1 : rate ≤ 1 := hrate ▸ min_le_right _ _
  have hrv : rate ≤ vh / 8 := hrate ▸ min_le_left _ _
  refine ⟨rate, hr0, fun csp hcsp => ?_⟩
  obtain ⟨L₀, hL₀, hgeo⟩ := centre_geometry (d+1) (by omega) a B ha hB
  refine ⟨L₀, hL₀, fun L hL hLcsp M M' p Cc ac hM hM' _ hCc hac => ?_⟩
  obtain ⟨C, τg, hC, hτg, hgeom⟩ := hgeo Cc ac hCc hac
  obtain ⟨DR, τR, hDR, hτR, hremb⟩ := remainder_bounds (d+1) (by omega) B csp M M' hB hcsp hM hM'
  have hL10 : 10 ≤ L := hL₀.trans hL
  have hLr : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hrL : (0 : ℝ) < 1 / L := div_pos one_pos hLr
  obtain ⟨S0, hS0, hsum0⟩ := CompactMinimumComparison.graph_exp_mass hrL
  obtain ⟨S2, hS2, hsum2⟩ := torus_sq_exp_mass hrL
  obtain ⟨S1, hS1, hsum1⟩ := CompactMinimumComparison.graph_exp_mass hcsp
  obtain ⟨τ₀, hτ₀0, hτ₀1, hτ₀C, hτ₀g, hτ₀R⟩ : ∃ τ₀ : ℝ, 0 < τ₀ ∧ τ₀ ≤ 1 ∧
      τ₀ ≤ 1 / (10 * (2 * C + 1)) ∧ τ₀ ≤ τg ∧ τ₀ ≤ τR := by
    have h1 : 0 < 1 / (10 * (2 * C + 1)) := by positivity
    refine ⟨min 1 (min (1 / (10 * (2 * C + 1))) (min τg τR)),
      lt_min one_pos (lt_min h1 (lt_min hτg hτR)), ?_⟩
    simp only [min_le_iff, le_refl, true_or, or_true, and_self]
  obtain ⟨size, hsize⟩ : ∃ size : ℝ, size = 2 * (B * S0) + 2 * DR + 4 := ⟨_, rfl⟩
  obtain ⟨far, hfar⟩ : ∃ far : ℝ,
      far = 4 * B * S1 + 2 * (M' * Real.exp csp) + 4 * Real.exp (5 * vh) := ⟨_, rfl⟩
  have hsize0 : 0 ≤ size := by
    rw [hsize]
    positivity
  have hfar0 : 0 ≤ far := by
    rw [hfar]
    positivity
  refine ⟨τ₀, 1 / 128, (d : ℝ) * (2 * size + far) + 1, hτ₀0, by norm_num, by norm_num,
    by positivity, ?_⟩
  intro tests _ hrad j Ader Ch ch hCh hch
  refine ⟨max 1 (Real.log Ch / ch), le_max_left _ _, ?_⟩
  intro g hgL D hDφ hDt hb hin ι _ _ emb fr hfr A V hV hagree G z hz
  obtain ⟨hg, hφD, _, hprec, hquad, hstep, hbτ, ⟨Sstar, hcent⟩, hhist⟩ := hin
  subst tests L φ
  obtain ⟨hτ, hττ, hσ, hστ, _, _⟩ := hrad
  have hτ1 : D.tests.τ ≤ 1 := hττ.trans hτ₀1
  have hτC : (2 * C + 1) * D.tests.τ ≤ 1 / 10 := by
    have h := hττ.trans hτ₀C
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  obtain ⟨_, _, _, hAP, hPsum, hPred⟩ := hprec
  obtain ⟨hKsym, hKrow, _, hKdec⟩ := hquad
  have hb1 : 1 ≤ D.b := (le_max_left _ _).trans hb
  have hR : 3 ≤ g.fine :=
    hg.1.trans (le_trans (Nat.le_mul_of_pos_left _ (lt_of_lt_of_le two_pos hg.2.1)) hg.2.2.1)
  have hV4 (t : Bool) : V t ∈ chart (4 * D.tests.τ) :=
    fun e => (hV t e).trans_le (by linarith)
  have hdata (t : Bool) : ∃ Dat : Data g (d+1) d,
      AtCentres D (V t) fr Dat C (B * (S0 + S2)) (B * S0) DR
        (fun x y => DR * Real.exp (-(2 * 1 / g.L) * siteDist x y))
        (fun x y => Real.exp (-vh * siteDist (g.index x) (g.index y))) := by
    have hcentre (x : g.X) : ‖(D.centres (V t) x : Amb (d+1)) -
        g.T D.φ D.incoming.K (V t) x‖ ≤
          Cc * (D.tests.τ ^ 2 * g.majorant ac (V t) x + g.majorant ac (V t) x ^ 2) :=
      (hcent.2.2.2.2 (V t) (hV4 t) x).2.2
    obtain ⟨hnear, hpred, hstp⟩ := hgeom g hg hL D.φ D.incoming.K hPsum hPred D.tests.τ hτ
      (hττ.trans hτ₀g) (V t) (fun e => (hV t e).le.trans (by linarith))
      (fun x => (D.centres (V t) x : Amb (d+1))) hcentre
    have hrem := hremb g.fine hR D.tests.τ hτ (hττ.trans hτ₀R) hτ1 D.b p D.incoming.U
      D.incoming.K hstep hKdec
    have hframe : Stiff.IsFrame (fun x => (D.centres (V t) x : Amb (d+1)))
        (fun x => fr (D.centres (V t) x)) := fun x => by
      have h1 : ‖(D.centres (V t) x : Amb (d+1))‖ = 1 := norm_eq_of_mem_sphere _
      exact ⟨h1, (hfr _ h1).1, (hfr _ h1).2⟩
    obtain ⟨Dat, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      exists_data D (V t) _ hframe hg hL10 hφD hτ hτ1 hC hτC hB hDR one_pos le_rfl hLcsp
        hvh hch hCh hb hbτ (hV4 t) hAP hKsym hKrow hKdec hhist hnear hpred hstp hrem
        (hsum0 g.fine) (hsum2 g.fine)
    exact ⟨Dat, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩⟩
  choose Dat X using hdata
  have hbox (z' : EuclidCoords ι d) (hz' : z' ∈ diskDomain D.tests.σ) :
      sites emb z' ∈ Data.box (g := g) (d := d) D.tests.τ := by
    intro x
    have h := (hz' (emb x)).le.trans (diskRadius_le_two_mul hσ.le)
    rw [sites_apply]
    linarith
  obtain ⟨u, hu⟩ : ∃ u : g.X → Amb d, u = sites emb z := ⟨_, rfl⟩
  have hub : u ∈ Data.box (g := g) (d := d) D.tests.τ := hu ▸ hbox z hz
  have hspind (t : Bool) : DifferentiableAt ℝ (Dat t).T.spin u :=
    ((Dat t).T.contDiffAt_spin (Data.lt_one_of_box (X t).bounds hub) (m := 1)).differentiableAt
      (by norm_num)
  have hΦd (t : Bool) : DifferentiableAt ℝ (fun v => energy (Dat t) ((Dat t).T.spin v)) u :=
    (differentiableAt_energy (X t).bounds hub).comp u (hspind t)
  have hchain (t : Bool) (x : g.X) (v : Amb d) :
      fderiv ℝ (fun v => energy (Dat t) ((Dat t).T.spin v)) u (Pi.single x v) =
        fderiv ℝ (energy (Dat t)) ((Dat t).T.spin u) (Pi.single x ((Dat t).T.lin u x v)) := by
    rw [← (Dat t).T.fderiv_spin (Data.lt_one_of_box (X t).bounds hub)]
    exact congrArg (fun T : (g.X → Amb d) →L[ℝ] ℝ => T (Pi.single x v))
      (fderiv_comp u (differentiableAt_energy (X t).bounds hub) (hspind t))
  have hfd (v : EuclidCoords ι d) : fderiv ℝ (fun z => G true z - G false z) z v =
      fderiv ℝ (fun v => energy (Dat true) ((Dat true).T.spin v)) u (sites emb v) -
        fderiv ℝ (fun v => energy (Dat false) ((Dat false).T.spin v)) u (sites emb v) := by
    rw [hu]
    refine fderiv_sub_sites emb (σ := D.tests.σ) (fun z' hz' => ?_) hz (hu ▸ hΦd true)
      (hu ▸ hΦd false) v
    simp only [G, diskBase_eq (X true) emb z' (hbox z' hz'),
      diskBase_eq (X false) emb z' (hbox z' hz')]
    ring
  refine ⟨fun y hy => ?_, fun x l hl => ?_⟩
  · ext k
    change fderiv ℝ (fun z => G true z - G false z) z (Pi.single (y, k) 1) = 0
    rw [hfd, sites_single_outside emb hy, map_zero, map_zero, sub_self]
  have hcomp (k : Fin d) : |fderiv ℝ (fun z => G true z - G false z) z
      (Pi.single (emb x, k) 1)| ≤ (2 * size + far) * Real.exp (-4 * rate * l / g.L) := by
    rw [hfd, sites_single, hchain, hchain]
    have ha1 : ‖(EuclideanSpace.single k 1 : Amb d)‖ ≤ 1 := by
      rw [PiLp.norm_single, norm_one]
    rcases Nat.eq_zero_or_pos l with hl0 | hl1
    · subst l
      rw [Nat.cast_zero, mul_zero, zero_div, Real.exp_zero, mul_one]
      have hs (t : Bool) := abs_fderiv_energy_le (X t).bounds ((X t).b_eq ▸ hb1) hDR.le hub x
        ((Dat t).T.norm_lin_le (Data.le_half_of_box (X t).bounds hub x) ha1)
      rw [← hsize] at hs
      exact (abs_sub _ _).trans (by linarith [hs true, hs false])
    refine (abs_endpoint_sub_le X hg hstep hhist hvh.le (history_small hCh hch hb) hb1
      hcent.2.1 hB.le hcsp.le hKdec (hsum1 g.fine) hV4 hagree hub x l hl1 hl ha1).trans ?_
    obtain ⟨h1, h2⟩ := exp_rates (L := g.L) (l := l) (rate := rate) (csp := csp) (vh := vh)
      (by exact_mod_cast (show 1 ≤ g.L by omega)) (Nat.cast_nonneg _) hr1 hrv hLcsp hr0.le
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left
      (mul_nonneg zero_le_two hsize0)) (Real.exp_nonneg _))
    rw [hfar, add_mul, add_mul]
    refine add_le_add (add_le_add ?_ ?_) ?_
    · exact mul_le_mul_of_nonneg_left h1 (by positivity)
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    · exact mul_le_mul_of_nonneg_left h2 (by positivity)
  refine (norm_le_of_components _ (K := (2 * size + far) * Real.exp (-4 * rate * l / g.L))
    hcomp).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.exp_nonneg _)

end SigmaModel
