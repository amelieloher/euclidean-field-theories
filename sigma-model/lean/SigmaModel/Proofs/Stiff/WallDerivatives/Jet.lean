module

public import SigmaModel.Proofs.Stiff.WallDerivatives.Centres
public import SigmaModel.Proofs.Stiff.WallDerivatives.History
public import SigmaModel.Proofs.Stiff.WallDerivatives.Profile

/-!
# ConditionalWallDerivatives: the pointwise bound of the mixed jets

P2:L2559–2562. Near one point the term of the statement is the history logarithm of the spins
plus the site terms of the chords to the centres; both chain rules are applied.
-/

public section

open Set Filter
open scoped Topology

namespace SigmaModel.ConditionalWallDerivatives

open SigmaModel.Compact SigmaModel.Stiff ConditionalTaylor ConditionalConvexity

variable {K : Consts} {d : ℕ}

/-- The function of the statement: the term `J` in the moving frame, extended to ambient
coarse variables. -/
@[expose] noncomputable def jetFun (P : Pt K d) (N : ℕ) (p : P.Par) : ℝ :=
  normalizedExtension (fun V' => P.D.J V' (P.D.localFrame P.V P.E V') N p.2) p.1

/-- The history logarithm on the joint ambient variables. -/
noncomputable def logJoint (P : Pt K d) (w : P.g.X ⊕ P.g.Y → Amb (d+1)) : ℝ :=
  Real.log (normalizedExtension (fun r : Config (P.g.X ⊕ P.g.Y) (d+1) =>
    P.D.Z (splitState r)) w)

/-- The spins and the coarse directions. -/
@[expose] noncomputable def joint (P : Pt K d) (c : P.g.X ⊕ P.g.Y) (p : P.Par) : Amb (d+1) :=
  Sum.elim (fun x => P.qx x p) (fun Y => P.Vh Y p) c

/-- The chord of one site to the moving centre. -/
@[expose] noncomputable def siteChord (P : Pt K d) (x : P.g.X) (p : P.Par) : ℝ :=
  chordFun P.D.radial (centre P P.D.centres x p) (P.read x p)

/-- The term near the base point. -/
noncomputable def nearFun (P : Pt K d) (N : ℕ) (p : P.Par) : ℝ :=
  -(logJoint P (fun c => joint P c p)) / P.D.b +
    ∑ x, siteProfile P.D.tests P.D.penCut P.D.wallCut N P.D.b (siteChord P x p)

theorem jetFun_eq (P : Pt K d) (hD : P.D.tests.Valid) (N : ℕ) {p : P.Par} (hp : p ∈ P.Q.U) :
    jetFun P N p = nearFun P N p := by
  have hV : ∀ Y, p.1 Y ≠ 0 := P.V_ne hp
  let V' : Config P.g.Y (d+1) := fun Y => unitSpin (p.1 Y) (hV Y)
  have h1 : jetFun P N p = P.D.J V' (P.D.localFrame P.V P.E V') N p.2 := by
    unfold jetFun normalizedExtension
    rw [dite_eq_left hV]
  have hlf (x : P.g.X) (u : Amb d) : P.D.localFrame P.V P.E V' x u =
      transport (P.T0 x) (P.Th x p) (P.frameMap x u) := by
    rw [← P.E_eq]
    rfl
  have hq : P.D.q V' (P.D.localFrame P.V P.E V') p.2 = fun x => P.qx x p := by
    funext x
    unfold ConditionalData.q spinAt
    rw [hlf]
    rfl
  have hne (x : P.g.X) : P.qx x p ≠ 0 := norm_pos_iff.mp (by rw [P.norm_qx hp]; norm_num)
  have hjne : ∀ c, joint P c p ≠ 0 := by
    intro c
    rcases c with x | Y
    · exact hne x
    · exact norm_pos_iff.mp (by rw [show joint P (.inr Y) p = P.Vh Y p from rfl, P.norm_Vh hp];
                                norm_num)
  have hZ : normalizedExtension (fun q => P.D.Z (q, V')) (fun x => P.qx x p) =
      normalizedExtension (fun r : Config (P.g.X ⊕ P.g.Y) (d+1) => P.D.Z (splitState r))
        (fun c => joint P c p) := by
    unfold normalizedExtension
    rw [dite_eq_left hne, dite_eq_left hjne]
    refine congrArg P.D.Z (Prod.ext rfl (funext fun Y => Subtype.ext ?_))
    change hat (p.1 Y) = hat (hat (p.1 Y))
    have h : ‖hat (p.1 Y)‖ = 1 := P.norm_Vh hp Y
    rw [hat.eq_def (hat (p.1 Y)), h, inv_one, one_smul]
  have hc (x : P.g.X) : P.D.centreCoord V' (P.D.localFrame P.V P.E V') x =
      centre P P.D.centres x p := by
    ext k
    rw [centre_apply]
    change inner ℝ (P.D.localFrame P.V P.E V' x (WithLp.toLp 2 (Pi.single k 1)))
      (P.D.centres V' x : Amb (d+1)) = _
    rw [hlf, show centreSpin P P.D.centres x p = (P.D.centres V' x : Amb (d+1)) by
      unfold centreSpin normalizedExtension
      rw [dite_eq_left hV]]
    rfl
  rw [h1]
  unfold ConditionalData.J nearFun logJoint
  rw [hq, hZ]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun x _ => ?_)
  rw [siteProfile_eq hD, hc, radialChord_eq]
  rfl

/-- The history logarithm is smooth at the spins of the base point. -/
theorem logJoint_contDiffAt (P : Pt K d) {Ch ch vh : ℝ} (hH : P.D.HistoryControl Ch ch vh)
    (r : Config P.g.X (d+1) × Config P.g.Y (d+1)) (hr : r ∈ P.D.HistoryDomain) :
    ContDiffAt ℝ (⊤ : ℕ∞) (logJoint P) (fun c => (joinState r c : Amb (d+1))) := by
  obtain ⟨_, hsm, hpos, _, _⟩ := hH
  have hopen : IsOpen (splitState ⁻¹' P.D.HistoryDomain :
      Set (Config (P.g.X ⊕ P.g.Y) (d+1))) := by
    refine IsOpen.preimage ?_ ((CompactLocalCentres.isOpen_chart _).prod
      (CompactLocalCentres.isOpen_chart _))
    exact (continuous_pi fun x => continuous_apply (Sum.inl x)).prodMk
      (continuous_pi fun x => continuous_apply (Sum.inr x))
  have hmem : (fun c => (joinState r c : Amb (d+1))) ∈
      ambientChart (splitState ⁻¹' P.D.HistoryDomain) := by
    refine ⟨fun c => ne_zero_of_mem_unit_sphere (joinState r c), ?_⟩
    simp only [CompactLocalCentres.unitSpin_coe]
    exact hr
  have h1 : ContDiffAt ℝ (⊤ : ℕ∞)
      (normalizedExtension (fun r => P.D.Z (splitState r)))
      (fun c => (joinState r c : Amb (d+1))) :=
    hsm.contDiffAt ((CompactLocalCentres.isOpen_ambientChart _ hopen).mem_nhds hmem)
  refine ContDiffAt.log h1 ?_
  rw [CompactLocalCentres.normalizedExtension_coe]
  exact (hpos r hr).ne'

/-- The joint derivatives of the history logarithm. -/
theorem logJoint_jets (P : Pt K d) {Ch ch vh : ℝ} (hH : P.D.HistoryControl Ch ch vh)
    (r : Config P.g.X (d+1) × Config P.g.Y (d+1)) (hr : r ∈ P.D.HistoryDomain)
    (k : ℕ) (hk : 1 ≤ k) (hk8 : k ≤ 8) (s : Fin k → P.g.X ⊕ P.g.Y)
    (u : Fin k → Amb (d+1)) (hu : ∀ j, ‖u j‖ ≤ 1) :
    ‖iteratedFDeriv ℝ k (logJoint P) (fun c => (joinState r c : Amb (d+1)))
      (fun j => Pi.single (s j) (u j))‖ ≤
      Ch * Real.exp (-ch * P.D.b) * Real.exp (-vh * diameter (blockLabel P.g ∘ s)) := by
  have hlog : normalizedExtension ((fun r => Real.log (P.D.Z r)) ∘ splitState) =
      logJoint P := by
    funext w
    unfold logJoint normalizedExtension
    split_ifs with h
    · rfl
    · rw [Real.log_zero]
  have h := (hH.2.2.2.2 r hr k s u ⟨hk, Or.inl hk8⟩ hu).1
  unfold Hist.jointJet jet at h
  rw [hlog] at h
  rw [Real.norm_eq_abs, mul_assoc, ← Real.exp_add]
  refine le_of_le_of_eq h ?_
  congr 2
  ring

/-- The coefficient of one site term: it vanishes below the flat radius. -/
@[expose] noncomputable def siteCoeff (P : Pt K d) (N : ℕ) (A : ℝ) (x : P.g.X) : ℝ :=
  if siteChord P x P.p₀ < min (P.D.tests.kpen * P.D.tests.δ) (P.D.tests.σ^2/4) then 0
  else A * (1 + wallApprox P.D.tests P.D.wallCut N (siteChord P x P.p₀))^9

theorem profile_flat (P : Pt K d) (hD : P.D.tests.Valid) (N : ℕ) (hb : 0 < P.D.b) {s : ℝ}
    (hs : s < min (P.D.tests.kpen * P.D.tests.δ) (P.D.tests.σ^2/4)) {k : ℕ} :
    iteratedDeriv k (siteProfile P.D.tests P.D.penCut P.D.wallCut N P.D.b) s = 0 := by
  have h := site_density hD P.D.penCut P.D.wallCut N hb
  have he : siteProfile P.D.tests P.D.penCut P.D.wallCut N P.D.b =ᶠ[𝓝 s] fun _ => 0 := by
    filter_upwards [Iio_mem_nhds hs] with t ht
    exact h.twice_low (le_of_lt ht)
  rw [he.iteratedDeriv_eq k, iteratedDeriv_const]
  split_ifs <;> rfl

/-- The pointwise bound of the jet of the statement. P2:L2559–2562. -/
theorem jet_bound (P : Pt K d) (hD : P.D.tests.Valid) (N : ℕ) (hb : 1 ≤ P.D.b)
    (O : Set (P.g.Y → Amb (d+1))) (hO : IsOpen O) (hV : P.p₀.1 ∈ O)
    {Ch ch vh κ S Cφ Cs A : ℝ} {n : ℕ} (hCh : 0 < Ch) (hH : P.D.HistoryControl Ch ch vh)
    (hκ0 : 0 ≤ κ) (hκv : κ ≤ vh) (hκr : 4 * κ ≤ K.a/2) (hS0 : 0 ≤ S)
    (hS : ∀ y : P.g.Y, ∑ c : P.g.X ⊕ P.g.Y,
      Real.exp (-(K.a/2/2) * siteDist (blockLabel P.g c) y) ≤ S)
    (hφ : ∀ c, (jets P O hO hV).Bd (blockLabel P.g c) 8 (joint P c) 0 Cφ 0)
    (hch : ∀ x, (jets P O hO hV).Bd (P.g.index x) 8 (siteChord P x) 0
      (Cs * (1 + ‖euclidSite P.z x‖)^n) 0)
    (r : Config P.g.X (d+1) × Config P.g.Y (d+1)) (hr : r ∈ P.D.HistoryDomain)
    (hrb : (fun c => (joinState r c : Amb (d+1))) = fun c => joint P c P.p₀)
    (hA : 0 ≤ A) (hprof : ∀ (s : ℝ) (k : ℕ), 1 ≤ k → k ≤ 8 →
      |iteratedDeriv k (siteProfile P.D.tests P.D.penCut P.D.wallCut N P.D.b) s| ≤
        A * (1 + wallApprox P.D.tests P.D.wallCut N s)^9)
    (hm : 1 ≤ P.m) (hm8 : P.m ≤ 8) :
    ContDiffAt ℝ (⊤ : ℕ∞) (jetFun P N) P.p₀ ∧
    ‖iteratedFDeriv ℝ P.m (jetFun P N) P.p₀ (fun i => P.dir i)‖ ≤
      partitionCount * (Ch * Real.exp (-ch * P.D.b)) * max 1 (Cφ * S)^8 *
        Real.exp (-κ * diameter (blockLabel P.g ∘ P.I)) +
      ∑ x, JetData.compConst 8 (siteCoeff P N A x) (Cs * (1 + ‖euclidSite P.z x‖)^n) *
        Real.exp (-(K.a/2) *
          max 0 ((jets P O hO hV).reach (P.g.index x) (a := P.m) fun i => i)) := by
  set R := jets P O hO hV with hR
  have hb0 : 0 < P.D.b := lt_of_lt_of_le one_pos hb
  set Φ := siteProfile P.D.tests P.D.penCut P.D.wallCut N P.D.b with hΦ
  have hΦs : ContDiff ℝ (⊤ : ℕ∞) Φ :=
    contDiff_twicePrim (site_density hD P.D.penCut P.D.wallCut N hb0).smooth
  set H : P.Par → ℝ := fun p => logJoint P (fun c => joint P c p) with hH'
  have hL : ContDiffAt ℝ (⊤ : ℕ∞) (logJoint P) (fun c => joint P c P.p₀) := by
    rw [← hrb]
    exact logJoint_contDiffAt P hH r hr
  have hφs : ∀ c, ContDiffAt ℝ (⊤ : ℕ∞) (joint P c) P.p₀ := fun c =>
    (hφ c).smooth.contDiffAt (R.isOpen.mem_nhds R.mem)
  have hHs : ContDiffAt ℝ (⊤ : ℕ∞) H P.p₀ :=
    ContDiffAt.comp (g := logJoint P) (f := fun p c => joint P c p) P.p₀ hL
      (contDiffAt_pi.mpr hφs)
  have hsite : ∀ x, ContDiffAt ℝ (⊤ : ℕ∞) (fun p => Φ (siteChord P x p)) P.p₀ := fun x =>
    hΦs.contDiffAt.comp P.p₀ ((hch x).smooth.contDiffAt (R.isOpen.mem_nhds R.mem))
  have hsum : ContDiffAt ℝ (⊤ : ℕ∞) (fun p => ∑ x, Φ (siteChord P x p)) P.p₀ :=
    ContDiffAt.sum fun x _ => hsite x
  have hnear : ContDiffAt ℝ (⊤ : ℕ∞) (nearFun P N) P.p₀ :=
    (hHs.neg.div_const _).add hsum
  have he : jetFun P N =ᶠ[𝓝 P.p₀] nearFun P N := by
    filter_upwards [P.Q.isOpen.mem_nhds P.Q.mem] with p hp
    exact jetFun_eq P hD N hp
  refine ⟨hnear.congr_of_eventuallyEq he, ?_⟩
  have hm' : (P.m : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
    exact_mod_cast le_top (a := (P.m : ℕ∞))
  have hsplit : iteratedFDeriv ℝ P.m (jetFun P N) P.p₀ (fun i => P.dir i) =
      (-(P.D.b)⁻¹) • iteratedFDeriv ℝ P.m H P.p₀ (fun i => P.dir i) +
        ∑ x, iteratedFDeriv ℝ P.m (fun p => Φ (siteChord P x p)) P.p₀ (fun i => P.dir i) := by
    have h1 : nearFun P N = fun p => (-(P.D.b)⁻¹) • H p + ∑ x, Φ (siteChord P x p) := by
      funext p
      change -(H p) / P.D.b + _ = (-(P.D.b)⁻¹) * H p + _
      rw [← hΦ]
      ring
    rw [(he.iteratedFDeriv ℝ P.m).eq_of_nhds, h1]
    have h2 : ContDiffAt ℝ P.m (fun p => (-(P.D.b)⁻¹) • H p) P.p₀ :=
      (hHs.const_smul _).of_le hm'
    rw [show (fun p => (-(P.D.b)⁻¹) • H p + ∑ x, Φ (siteChord P x p)) =
      (fun p => (-(P.D.b)⁻¹) • H p) + fun p => ∑ x, Φ (siteChord P x p) from rfl,
      iteratedFDeriv_add_apply h2 (hsum.of_le hm'), _root_.add_apply,
      iteratedFDeriv_const_smul_apply' (hHs.of_le hm'), _root_.smul_apply,
      iteratedFDeriv_fun_sum_apply (fun x _ => ((hsite x).of_le hm')), _root_.sum_apply]
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun x _ => ?_)))
  · have hbinv : ‖-(P.D.b)⁻¹‖ ≤ 1 := by
      rw [norm_neg, norm_inv, Real.norm_of_nonneg hb0.le]
      exact inv_le_one_of_one_le₀ hb
    rw [norm_smul]
    refine (mul_le_of_le_one_left (norm_nonneg _) hbinv).trans ?_
    have h := chain_blocks (ι := P.g.X ⊕ P.g.Y) (F := Amb (d+1)) R (fun _ _ => rfl) rfl
      (blockLabel P.g) (joint P) (C := Cφ) hφ (logJoint P) hL
      (A := Ch * Real.exp (-ch * P.D.b)) (vh := vh) (κ := κ) (S := S)
      (mul_nonneg hCh.le (Real.exp_nonneg _)) hκ0 hκv hκr hS hS0
      (fun k hk hk8 s u hu => by
        change ‖iteratedFDeriv ℝ k (logJoint P) (fun c => joint P c P.p₀)
          (fun j => Pi.single (s j) (u j))‖ ≤ _
        rw [← hrb]
        exact logJoint_jets P hH r hr k hk hk8 s u hu)
      (a := P.m) hm hm8 (fun i => i)
    exact h
  · have h := dj_profile K d P O hO hV (hch x) hΦs (Γ := siteCoeff P N A x)
      (by
        unfold siteCoeff
        split_ifs
        · exact le_rfl
        · exact mul_nonneg hA (pow_nonneg (by
            have := wall_nonneg hD P.D.wallCut N (siteChord P x P.p₀)
            linarith) _))
      (fun k hk hk8 => by
        unfold siteCoeff
        split_ifs with hs
        · rw [hΦ, profile_flat P hD N hb0 hs, abs_zero]
        · exact hprof _ k hk hk8)
    have h1 := h P.m hm hm8 (fun i => i)
    unfold JetData.env at h1
    have hτ : (jets P O hO hV).τ = 1 := rfl
    rw [hτ, one_zpow, mul_one] at h1
    exact h1

end SigmaModel.ConditionalWallDerivatives
