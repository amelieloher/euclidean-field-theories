module

public import SigmaModel.Proofs.Stiff.WallDerivatives.Jets
public import SigmaModel.Proofs.Stiff.Convexity.Site

/-!
# ConditionalWallDerivatives: jets of the centres, of the chords and of the site terms

P2:L2552–2562. The centres have finite range, so their derivatives in the coarse directions
have decay at any rate. The chord of one site grows polynomially in the site coordinate.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace SigmaModel.ConditionalWallDerivatives

open SigmaModel.Compact SigmaModel.Stiff ConditionalTaylor ConditionalConvexity

variable {K : Consts} {d : ℕ}

/-- A coarse site outside the range does not enter the derivatives of a local function. -/
theorem iteratedFDeriv_far {g : Grid} {j : ℕ} {S : Config g.Y (d+1) → Config g.X (d+1)}
    {τ : ℝ} (hS : g.LocalCentres τ j S) (x : g.X) (V : Config g.Y (d+1))
    (hV : V ∈ chart (4*τ)) (Y₀ : g.Y) (hY : Y₀ ∉ ball (g.index x) j) {a : ℕ}
    (m : Fin a → g.Y → Amb (d+1)) (i : Fin a) (w : Amb (d+1)) (hm : m i = Pi.single Y₀ w) :
    iteratedFDeriv ℝ a (normalizedExtension (fun V' => (S V' x : Amb (d+1))))
      (fun Y => (V Y : Amb (d+1))) m = 0 := by
  set F : (g.Y → Amb (d+1)) → Amb (d+1) :=
    normalizedExtension (fun V' => (S V' x : Amb (d+1))) with hF
  set v : g.Y → Amb (d+1) := fun Y => (V Y : Amb (d+1)) with hv
  have hD : IsOpen (ambientChart (chart (4*τ) : Set (Config g.Y (d+1)))) :=
    CompactLocalCentres.isOpen_ambientChart _ (CompactLocalCentres.isOpen_chart _)
  have hmem : v ∈ ambientChart (chart (4*τ)) := by
    refine ⟨fun Y => ne_zero_of_mem_unit_sphere (V Y), ?_⟩
    simp only [hv, CompactLocalCentres.unitSpin_coe]
    exact hV
  let L : (g.Y → Amb (d+1)) →L[ℝ] (g.Y → Amb (d+1)) := ContinuousLinearMap.id ℝ _ -
    (ContinuousLinearMap.single ℝ (fun _ : g.Y => Amb (d+1)) Y₀).comp
      (ContinuousLinearMap.proj Y₀)
  let c₀ : g.Y → Amb (d+1) := Pi.single Y₀ (v Y₀)
  have hA : ∀ U Y, (c₀ + L U) Y = if Y = Y₀ then v Y₀ else U Y := by
    intro U Y
    change (Pi.single Y₀ (v Y₀) : g.Y → Amb (d+1)) Y +
      (U Y - (Pi.single Y₀ (U Y₀) : g.Y → Amb (d+1)) Y) = _
    by_cases h : Y = Y₀
    · subst h
      simp
    · simp [h]
  have he : F =ᶠ[𝓝 v] fun U => F (c₀ + L U) := by
    have hne : ∀ᶠ U in 𝓝 v, ∀ Y : g.Y, (U : g.Y → Amb (d+1)) Y ≠ 0 := by
      rw [eventually_all]
      intro Y
      exact (continuous_apply Y).continuousAt.eventually_ne (ne_zero_of_mem_unit_sphere (V Y))
    filter_upwards [hne] with U hU
    have hU' : ∀ Y, (c₀ + L U) Y ≠ 0 := by
      intro Y
      rw [hA]
      split_ifs
      · exact ne_zero_of_mem_unit_sphere (V Y₀)
      · exact hU Y
    simp only [hF, normalizedExtension, dite_eq_left hU, dite_eq_left hU']
    refine congrArg Subtype.val (hS.2.1 _ _ x fun Y hYb => ?_)
    have h : Y ≠ Y₀ := fun h => hY (h ▸ hYb)
    apply Subtype.ext
    change ‖U Y‖⁻¹ • U Y = ‖(c₀ + L U) Y‖⁻¹ • (c₀ + L U) Y
    rw [hA, ite_eq_right h]
  have hbase : c₀ + L v = v := by
    funext Y
    rw [hA]
    split_ifs with h
    · rw [h]
    · rfl
  set s : Set (g.Y → Amb (d+1)) := (fun y => c₀ + y) ⁻¹' ambientChart (chart (4*τ)) with hs
  have hso : IsOpen s := hD.preimage (continuous_const.add continuous_id)
  have hG : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => F (c₀ + y)) s :=
    (hS.2.2 x).comp (contDiff_const.add contDiff_id).contDiffOn (mapsTo_preimage _ _)
  have hLv : L v ∈ s := by
    change c₀ + L v ∈ ambientChart (chart (4*τ))
    rw [hbase]
    exact hmem
  have h1 := L.iteratedFDerivWithin_comp_right (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) hG
    hso.uniqueDiffOn (hso.preimage L.continuous).uniqueDiffOn (x := v) hLv (i := a)
    (by exact_mod_cast le_top (a := (a : ℕ∞)))
  rw [iteratedFDerivWithin_of_isOpen a (hso.preimage L.continuous) hLv,
    iteratedFDerivWithin_of_isOpen a hso hLv] at h1
  have h2 : iteratedFDeriv ℝ a F v =
      iteratedFDeriv ℝ a ((fun y => F (c₀ + y)) ∘ L) v :=
    (he.iteratedFDeriv ℝ a).eq_of_nhds
  rw [h2, h1]
  change iteratedFDeriv ℝ a (fun y => F (c₀ + y)) (L v) (fun k => L (m k)) = 0
  refine ContinuousMultilinearMap.map_coord_zero _ i ?_
  change L (m i) = 0
  rw [hm]
  funext Y
  change (Pi.single Y₀ w : g.Y → Amb (d+1)) Y -
    (Pi.single Y₀ ((Pi.single Y₀ w : g.Y → Amb (d+1)) Y₀) : g.Y → Amb (d+1)) Y = 0
  rw [Pi.single_eq_same, sub_self]

/-- The centre of one fine site as a function of the ambient coarse variables. -/
noncomputable def centreSpin (P : Pt K d) (S : Config P.g.Y (d+1) → Config P.g.X (d+1))
    (x : P.g.X) (p : P.Par) : Amb (d+1) :=
  normalizedExtension (fun V' => (S V' x : Amb (d+1))) p.1

/-- The centre in the coordinates of the transported frame. -/
noncomputable def centre (P : Pt K d) (S : Config P.g.Y (d+1) → Config P.g.X (d+1))
    (x : P.g.X) (p : P.Par) : Amb d :=
  ∑ k, (inner ℝ (transport (P.T0 x) (P.Th x p) (P.frameMap x (EuclideanSpace.single k 1)))
    (centreSpin P S x p)) • EuclideanSpace.single k (1 : ℝ)

theorem centre_apply (P : Pt K d) (S : Config P.g.Y (d+1) → Config P.g.X (d+1))
    (x : P.g.X) (p : P.Par) (k : Fin d) :
    centre P S x p k =
      inner ℝ (transport (P.T0 x) (P.Th x p) (P.frameMap x (EuclideanSpace.single k 1)))
        (centreSpin P S x p) := by
  unfold centre
  rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single k]
  · simp
  · intro c _ hc
    simp [hc.symm]
  · simp

/-- The jets of the centre spin. -/
theorem bd_centreSpin (K : Consts) (d j : ℕ) (A : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (P : Pt K d) (S : Config P.g.Y (d+1) → Config P.g.X (d+1)) (η : ℝ), 0 < η →
      P.g.LocalCentres P.τ j S → P.g.CentreJetBound (4*P.τ) A η S 8 →
      ∀ (O : Set (P.g.Y → Amb (d+1))) (hO : IsOpen O) (hV : P.p₀.1 ∈ O),
        O ⊆ ambientChart (chart (4*P.τ)) → ∀ x : P.g.X,
        (jets P O hO hV).Bd (P.g.index x) 8 (centreSpin P S x) 0 C 0 := by
  set C := max 1 (|A| * Real.exp ((K.a/2) * (2*j))) with hC
  have hC1 : 1 ≤ C := le_max_left _ _
  have hC0 : 0 ≤ C := zero_le_one.trans hC1
  refine ⟨C, hC0, fun P S η hη hS hJ O hO hV hOA x => ?_⟩
  set F : (P.g.Y → Amb (d+1)) → Amb (d+1) :=
    normalizedExtension (fun V' => (S V' x : Amb (d+1))) with hF
  have hD : IsOpen (ambientChart (chart (4*P.τ) : Set (Config P.g.Y (d+1)))) :=
    CompactLocalCentres.isOpen_ambientChart _ (CompactLocalCentres.isOpen_chart _)
  have hsm : ContDiffOn ℝ (⊤ : ℕ∞) (centreSpin P S x) (jets P O hO hV).U :=
    (hS.2.2 x).comp contDiff_fst.contDiffOn fun p hp => hOA hp.2
  refine ⟨hsm, hC0, fun a ha J => ?_⟩
  have hbase : P.p₀.1 ∈ ambientChart (chart (4*P.τ)) := hOA hV
  have hV4 : P.V ∈ chart (4*P.τ) := by
    intro e
    have h1 : chord P.V e < 2*P.τ := P.chartV e
    have := P.τ_pos
    linarith
  set L := ContinuousLinearMap.fst ℝ (P.g.Y → Amb (d+1)) (EuclidCoords P.g.X d) with hL
  have hjet : (jets P O hO hV).jet (centreSpin P S x) J =
      iteratedFDeriv ℝ a F P.p₀.1 (fun i => (P.dir (J i)).1) := by
    have h1 := L.iteratedFDerivWithin_comp_right (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) (hS.2.2 x)
      hD.uniqueDiffOn (hD.preimage L.continuous).uniqueDiffOn (x := P.p₀) hbase (i := a)
      (by exact_mod_cast le_top (a := (a : ℕ∞)))
    rw [iteratedFDerivWithin_of_isOpen a (hD.preimage L.continuous) hbase,
      iteratedFDerivWithin_of_isOpen a hD (show L P.p₀ ∈ _ from hbase)] at h1
    change iteratedFDeriv ℝ a (F ∘ L) P.p₀ (fun i => P.dir (J i)) = _
    rw [h1]
    rfl
  change ‖(jets P O hO hV).jet (centreSpin P S x) J‖ ≤ C * (1 : ℝ)^((0 : ℤ) - a) *
    Real.exp (-(K.a/2) * max 0 ((jets P O hO hV).reach (P.g.index x) J))
  rw [one_zpow, mul_one, hjet]
  set R := (jets P O hO hV).reach (P.g.index x) J with hR
  have hR0 : 0 ≤ R := JetData.reach_nonneg J
  rw [max_eq_right hR0]
  have hr : 0 ≤ K.a/2 := (half_pos K.a_pos).le
  rcases Nat.eq_zero_or_pos a with rfl | ha0
  · have hR' : R = 0 := by simp [hR, JetData.reach]
    rw [iteratedFDeriv_zero_apply, hR', mul_zero, Real.exp_zero, mul_one]
    refine le_trans (le_of_eq ?_) hC1
    have hne : ∀ Y, P.p₀.1 Y ≠ 0 := hbase.1
    change ‖F P.p₀.1‖ = 1
    rw [hF, normalizedExtension, dite_eq_left hne]
    exact norm_spin _
  by_cases hnear : ∀ i, ∃ Y, P.I (J i) = .inr Y ∧ siteDist (P.g.index x) Y ≤ 2*j
  · choose Y hIY hdY using hnear
    have hdir : (fun i => (P.dir (J i)).1) = fun i => Pi.single (Y i) (P.v (J i)).2 := by
      funext i
      unfold Pt.dir
      rw [hIY i]
    rw [hdir]
    have h1 := hJ P.V hV4 x a ha0 ha Y (fun i => (P.v (J i)).2) fun i => (P.unit (J i)).2
    have h2 : ‖iteratedFDeriv ℝ a F P.p₀.1 (fun i => Pi.single (Y i) (P.v (J i)).2)‖ ≤ |A| := by
      refine h1.trans ((mul_le_mul_of_nonneg_right (le_abs_self A) (Real.exp_nonneg _)).trans
        (mul_le_of_le_one_right (abs_nonneg _) ?_))
      rw [Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hη.le) (Nat.cast_nonneg _)
    have hR2 : R ≤ 2*j := by
      refine JetData.reach_le J (by positivity) fun i => ?_
      have hlab : (jets P O hO hV).lab (J i) = Y i := by
        change blockLabel P.g (P.I (J i)) = Y i
        rw [hIY i]
        rfl
      rw [hlab]
      change ((siteDist (P.g.index x) (Y i) : ℕ) : ℝ) ≤ 2*(j : ℝ)
      exact_mod_cast hdY i
    refine h2.trans ?_
    have h3 : |A| = |A| * Real.exp ((K.a/2) * (2*j)) * Real.exp (-(K.a/2) * (2*j)) := by
      rw [mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, mul_one]
    rw [h3]
    refine mul_le_mul (le_max_right _ _) ?_ (Real.exp_nonneg _) hC0
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hR2 (neg_nonpos.mpr hr))
  · obtain ⟨i, hi⟩ := not_forall.mp hnear
    have h0 : iteratedFDeriv ℝ a F P.p₀.1 (fun i => (P.dir (J i)).1) = 0 := by
      rcases hI : P.I (J i) with y | Y
      · refine ContinuousMultilinearMap.map_coord_zero _ i ?_
        change (P.dir (J i)).1 = 0
        unfold Pt.dir
        rw [hI]
      · have hd : ¬ siteDist (P.g.index x) Y ≤ 2*j := fun h => hi ⟨Y, hI, h⟩
        have hball : Y ∉ ball (P.g.index x) j := by
          intro h
          refine hd ?_
          unfold ball square at h
          obtain ⟨k, hk, hkY⟩ := Finset.mem_image.mp h
          rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hk
          have key : ∀ (c : ZMod P.g.coarse) (n : ℕ), n < 2*j+1 →
              (c - (c - (j : ZMod P.g.coarse) + (n : ZMod P.g.coarse))).valMinAbs.natAbs ≤ j := by
            intro c n hn
            have he : c - (c - (j : ZMod P.g.coarse) + (n : ZMod P.g.coarse)) =
                (((j : ℤ) - n : ℤ) : ZMod P.g.coarse) := by
              push_cast
              ring
            rw [he]
            have h1 := ZMod.natAbs_min_of_le_div_two P.g.coarse _ ((j : ℤ) - n)
              (ZMod.coe_valMinAbs (((j : ℤ) - n : ℤ) : ZMod P.g.coarse))
              (ZMod.natAbs_valMinAbs_le _)
            exact h1.trans (by omega)
          have h1 := key (P.g.index x).1 k.1 hk.1
          have h2 := key (P.g.index x).2 k.2 hk.2
          subst hkY
          unfold siteDist
          exact le_trans (add_le_add h1 h2) (by omega)
        refine iteratedFDeriv_far hS x P.V hV4 Y hball _ i (P.v (J i)).2 ?_
        unfold Pt.dir
        rw [hI]
    rw [h0, norm_zero]
    exact mul_nonneg hC0 (Real.exp_nonneg _)

/-- The jets of the centre coordinates. -/
theorem bd_centre (K : Consts) (d j : ℕ) (A : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (P : Pt K d) (S : Config P.g.Y (d+1) → Config P.g.X (d+1)) (η : ℝ), 0 < η →
      P.g.LocalCentres P.τ j S → P.g.CentreJetBound (4*P.τ) A η S 8 →
      ∀ (O : Set (P.g.Y → Amb (d+1))) (hO : IsOpen O) (hV : P.p₀.1 ∈ O),
        O ⊆ ambientChart (chart (4*P.τ)) → ∀ x : P.g.X,
        (jets P O hO hV).Bd (P.g.index x) 8 (centre P S x) 0 C 0 := by
  obtain ⟨Cs, hCs, hs⟩ := bd_centreSpin K d j A
  obtain ⟨Ce, hCe, htr⟩ := bd_transport K d zero_le_one
  refine ⟨∑ _k : Fin d, 2^8 * Ce * Cs, Finset.sum_nonneg fun _ _ => by positivity,
    fun P S η hη hS hJ O hO hV hOA x => ?_⟩
  set R := jets P O hO hV
  have h0 : (0 : ℤ) ≤ 0 + 0 := by norm_num
  have hterm : ∀ k : Fin d, R.Bd (P.g.index x) 8 (fun p => (inner ℝ (transport (P.T0 x)
      (P.Th x p) (P.frameMap x (EuclideanSpace.single k 1))) (centreSpin P S x p)) •
      EuclideanSpace.single k (1 : ℝ)) 0 (2^8 * Ce * Cs) 0 := by
    intro k
    have he : R.Bd (P.g.index x) 8 (fun _ => P.frameMap x (EuclideanSpace.single k 1)) 0 1 0 :=
      JetData.Bd.const zero_le_one (by
        rw [zpow_zero, mul_one, P.norm_frameMap]
        simp)
    have h1 := ((htr P O hO hV x _ he).inner (hs P S η hη hS hJ O hO hV hOA x)).mono
      le_rfl h0 le_rfl
    have h2 := h1.clm_comp (ContinuousLinearMap.toSpanSingleton ℝ
      (EuclideanSpace.single k (1 : ℝ)))
    rw [ContinuousLinearMap.norm_toSpanSingleton] at h2
    refine h2.mono le_rfl le_rfl (le_of_eq ?_)
    simp
  exact JetData.Bd.sum (Q := R) Finset.univ fun k _ => hterm k

/-- The jets of the chord of one site, with polynomial growth in the site coordinate. -/
theorem bd_chord (K : Consts) (d : ℕ) (χ : PassProfile (1/4) (1/2)) {Cc : ℝ} (hCc : 0 ≤ Cc) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ n : ℕ,
    ∀ (P : Pt K d) (O : Set (P.g.Y → Amb (d+1))) (hO : IsOpen O) (hV : P.p₀.1 ∈ O) (x : P.g.X)
      (c : P.Par → Amb d), (jets P O hO hV).Bd (P.g.index x) 8 c 0 Cc 0 →
      (∀ p ∈ (jets P O hO hV).U, ‖c p‖ < 1/2) →
      (jets P O hO hV).Bd (P.g.index x) 8 (fun p => chordFun χ (c p) (P.read x p)) 0
        (C * (1 + ‖euclidSite P.z x‖)^n) 0 := by
  have hsub : ContDiffOn ℝ (⊤ : ℕ∞) (fun s : ℝ => Real.sqrt (1 - s)) (Iio 1) := fun s hs =>
    ((contDiffAt_const.sub contDiffAt_id).sqrt
      (by change (1 : ℝ) - s ≠ 0; have : s < 1 := hs; linarith)).contDiffWithinAt
  have hcpt : ∀ s ∈ Icc (0 : ℝ) (1/4), s < 1 := fun s hs => lt_of_le_of_lt hs.2 (by norm_num)
  obtain ⟨Γ, hΓ, hb⟩ := JetData.compact_jets isOpen_Iio (isCompact_Icc (a := (0 : ℝ)) (b := 1/4))
    hcpt hsub 8
  set Ca := max 1 (JetData.compConst 8 Γ (2^8 * Cc * Cc)) with hCa
  have hCa0 : 0 ≤ Ca := zero_le_one.trans (le_max_left _ _)
  have htemp := (radialNorm_temperate χ : Function.HasTemperateGrowth
    (radialNorm χ : Amb d → ℝ)).2
  choose kk M hM using htemp
  set n := ∑ i ∈ Finset.range 9, kk i with hn
  set M₀ := ∑ i ∈ Finset.range 9, |M i| with hM₀
  have hM00 : 0 ≤ M₀ := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hrad : ∀ i ≤ 8, ∀ w : Amb d,
      ‖iteratedFDeriv ℝ i (radialNorm χ : Amb d → ℝ) w‖ ≤ M₀ * (1 + ‖w‖)^n := by
    intro i hi w
    have hmem : i ∈ Finset.range 9 := Finset.mem_range.mpr (by omega)
    refine (hM i w).trans (mul_le_mul ((le_abs_self _).trans ?_)
      (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) ?_) (by positivity) hM00)
    · exact Finset.single_le_sum (f := fun i => |M i|) (fun _ _ => abs_nonneg _) hmem
    · exact Finset.single_le_sum (f := kk) (fun _ _ => Nat.zero_le _) hmem
  set c₀ := JetData.compConst 8 1 1 with hc₀
  have hc₀0 : 0 ≤ c₀ := JetData.compConst_nonneg zero_le_one 1
  have hcc : ∀ Γ' : ℝ, JetData.compConst 8 Γ' 1 = c₀ * Γ' := by
    intro Γ'
    unfold c₀ JetData.compConst
    ring
  set Cr := (1 + c₀) * M₀ with hCr
  have hCr0 : 0 ≤ Cr := mul_nonneg (by linarith) hM00
  refine ⟨(1 + Ca) + 2^8 * Ca * Cr + 2^8 * Cc, by positivity, n+1,
    fun P O hO hV x c hc hsm => ?_⟩
  set R := jets P O hO hV
  have h0 : (0 : ℤ) ≤ 0 + 0 := by norm_num
  set w := euclidSite P.z x with hw
  have hw0 : P.read x P.p₀ = w := rfl
  set B := 1 + ‖w‖ with hB
  have hB1 : 1 ≤ B := le_add_of_nonneg_right (norm_nonneg _)
  have hB0 : 0 ≤ B := zero_le_one.trans hB1
  have hcsq : R.Bd (P.g.index x) 8 (fun p => ‖c p‖ ^ 2) 0 (2^8 * Cc * Cc) 0 := by
    have h := (hc.inner hc).mono le_rfl h0 le_rfl
    simp only [real_inner_self_eq_norm_sq] at h
    exact h
  have hsq : ∀ p ∈ R.U, ‖c p‖ ^ 2 ∈ Icc (0 : ℝ) (1/4) := by
    intro p hp
    refine ⟨sq_nonneg _, ?_⟩
    have := pow_le_pow_left₀ (norm_nonneg _) (hsm p hp).le 2
    exact this.trans (by norm_num)
  have ha : R.Bd (P.g.index x) 8 (fun p => Real.sqrt (1 - ‖c p‖ ^ 2)) 0 Ca 0 := by
    refine bd_outer (R := R) (g := fun s : ℝ => Real.sqrt (1 - s)) isOpen_Iio hsub
      hcsq.smooth (fun p hp => hcpt _ (hsq p hp)) hΓ.le
      (fun k hk => hb _ (hsq _ R.mem) k hk) hcsq.toDJ (by positivity) ?_ zero_le_one
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_one]
    exact sub_le_self _ (sq_nonneg _)
  have hread : R.DJ (P.g.index x) 8 (P.read x) 0 1 0 :=
    dj_read P O hO hV (P.g.index x) (P.read x) fun i => by
      refine ⟨(P.read_dir x i).1, fun h => ?_⟩
      have := (P.read_dir x i).2 h
      unfold Pt.lab
      rw [this]
      rfl
  have hr : R.Bd (P.g.index x) 8 (fun p => radialNorm χ (P.read x p)) 0 (Cr * B^n) 0 := by
    have hΓ0 : 0 ≤ M₀ * B^n := mul_nonneg hM00 (pow_nonneg hB0 _)
    have h := bd_outer (R := R) (g := (radialNorm χ : Amb d → ℝ)) (f := P.read x)
      (z := P.g.index x) (Γ := M₀ * B^n) (C := 1) (V := M₀ * B^n) isOpen_univ
      (radialNorm_contDiff χ).contDiffOn (P.read x).contDiff.contDiffOn (mapsTo_univ _ _) hΓ0
      (fun k hk => hrad k hk _) hread zero_le_one
      (by
        have := hrad 0 (by omega) w
        rw [norm_iteratedFDeriv_zero] at this
        exact this) hΓ0
    refine h.mono le_rfl le_rfl (max_le ?_ ?_)
    · rw [hCr, mul_assoc]
      exact le_mul_of_one_le_left hΓ0 (by linarith)
    · rw [hcc, hCr, mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) hΓ0
  have hrd : R.Bd (P.g.index x) 8 (P.read x) 0 B 0 := by
    refine JetData.bd_of_DJ (P.read x).contDiff.contDiffOn hB0 (hread.mono le_rfl le_rfl
      zero_le_one hB1) ?_
    rw [zpow_zero, mul_one]
    change ‖w‖ ≤ B
    exact le_add_of_nonneg_left zero_le_one
  have hone : R.Bd (P.g.index x) 8 (fun _ => (1 : ℝ)) 0 1 0 :=
    JetData.Bd.const zero_le_one (by rw [zpow_zero, mul_one, norm_one])
  have hin := (hc.inner hrd).mono le_rfl h0 le_rfl
  have hprod := (ha.mul hr).mono le_rfl h0 le_rfl
  have htot := ((hone.sub ha).add hprod).sub hin
  have he : (fun p => chordFun χ (c p) (P.read x p)) = fun p =>
      1 - Real.sqrt (1 - ‖c p‖ ^ 2) + Real.sqrt (1 - ‖c p‖ ^ 2) * radialNorm χ (P.read x p) -
        inner ℝ (c p) (P.read x p) := rfl
  rw [he]
  refine htot.mono le_rfl le_rfl ?_
  have hBn : 1 ≤ B^(n+1) := one_le_pow₀ hB1
  have h1 : 1 + Ca ≤ (1 + Ca) * B^(n+1) := le_mul_of_one_le_right (by positivity) hBn
  have h2 : 2^8 * Ca * (Cr * B^n) ≤ 2^8 * Ca * Cr * B^(n+1) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB1 (Nat.le_succ n)) (by positivity)
  have h3 : 2^8 * Cc * B ≤ 2^8 * Cc * B^(n+1) :=
    mul_le_mul_of_nonneg_left (le_self_pow₀ hB1 (Nat.succ_ne_zero n)) (by positivity)
  refine (add_le_add (add_le_add h1 h2) h3).trans_eq ?_
  ring

/-- Composition of a scalar profile with a function whose jets are bounded. Only the
derivatives of order one to eight of the profile enter. -/
theorem dj_profile (K : Consts) (d : ℕ) (P : Pt K d) (O : Set (P.g.Y → Amb (d+1)))
    (hO : IsOpen O) (hV : P.p₀.1 ∈ O) {z : P.g.Y} {s : P.Par → ℝ} {C : ℝ}
    (hs : (jets P O hO hV).Bd z 8 s 0 C 0) {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) {Γ : ℝ}
    (hΓ : 0 ≤ Γ) (hb : ∀ k, 1 ≤ k → k ≤ 8 → |iteratedDeriv k Φ (s P.p₀)| ≤ Γ) :
    (jets P O hO hV).DJ z 8 (fun p => Φ (s p)) 0 (JetData.compConst 8 Γ C) 0 := by
  set R := jets P O hO hV
  set Ψ : ℝ → ℝ := fun t => Φ t - Φ (s P.p₀) with hΨ
  have hΨs : ContDiff ℝ (⊤ : ℕ∞) Ψ := hΦ.sub contDiff_const
  have h := JetData.DJ_comp (Q := R) (z := z) (N := 8) (f := s) (κ := 0) (g := Ψ)
    isOpen_univ hΨs.contDiffOn hs.smooth (mem_univ _) hΓ (fun k hk => ?_) hs.toDJ hs.nonneg
    le_rfl
  · intro a ha ha8 J
    have h1 := h a ha ha8 J
    have hsm : ContDiffOn ℝ (⊤ : ℕ∞) (fun p => Φ (s p)) R.U := hΦ.comp_contDiffOn hs.smooth
    change ‖R.jet (fun p => Φ (s p) - Φ (s P.p₀)) J‖ ≤ _ at h1
    rwa [JetData.jet_sub_const hsm _ (by omega)] at h1
  · change ‖iteratedFDeriv ℝ k Ψ (s P.p₀)‖ ≤ Γ
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [iteratedDeriv_zero, hΨ]
      simp only [sub_self, abs_zero]
      exact hΓ
    have he : iteratedDeriv k Ψ (s P.p₀) = iteratedDeriv k Φ (s P.p₀) := by
      have h2 : Ψ = fun t => (-Φ (s P.p₀)) + Φ t := by
        funext t
        rw [hΨ]
        ring
      rw [h2, iteratedDeriv_const_add hk0]
    rw [he]
    exact hb k hk0 hk

end SigmaModel.ConditionalWallDerivatives
