module

public import SigmaModel.Statements.Gap.PathParts
public import SigmaModel.Proofs.Prob.Path.Proof
public import SigmaModel.Proofs.Gap.TerminalPathLaw.Rotation
public import SigmaModel.Proofs.Gap.TerminalPathLaw.Arcs
public import SigmaModel.Proofs.Gap.TerminalPathLaw.Terminal

/-!
# `GapTerminalPathLaw`: the random path between the two fields of a pair, P2:L6208–6224

Three arcs join the fields: independent small rotations of the interior spins, the rotated path
of `ProbRectSpinPath` on the four faces, and the rotations back. The order of the constants is:
the path constant for chords `2a₂`, then `d₀ = max (3a₂) (C + 2)`, then `a₃` and `K₀` of
`GapTerminalDensity`; after the mesh, rotations of speed `1/K`.

Open input: `GapTerminalDensity`. The rotations are `exists_small_rotation`; the middle arc
needs them to be isometries of the sphere at time one, which `GapSmallRotation.Stmt` does not
give.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel

open Gap Compact Hist Grad Stiff Del GapTerminalPathLaw

private theorem short_of_admissible {R K n : ℕ} {a₂ : ℝ} (ha₂ : 8 < a₂)
    {q : Config (Site R R) n} (h : Cal.outputAdmissible (K := K) a₂ q) :
    q ∈ short R n (2 * a₂ / K) := by
  intro e
  refine (h e).trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg K))
  split_ifs <;> linarith

/-- The three arcs on one level, with the data of the density, the rectangle, the path of the
rectangle and the rotations given. -/
private theorem path_law {R n K : ℕ} [NeZero R] (hn : 0 < n) (hR : 3 ≤ R) (hK : 2 ≤ K)
    {a b : ℕ} (ha : a + 2 ≤ R) (hb : b + 2 ≤ R) (o₀ : Site R R)
    {I : Finset (Site R R)} (hI : I = box o₀ a b \ Gap.boundary (box o₀ a b))
    {D d : ℝ} {Cp : ℝ≥0} (hCpd : (Cp : ℝ) + 2 ≤ d) (hDd : D + 2 ≤ d)
    {F : (Config (ProbRect a b) n × Config (ProbRect a b) n) × ℝ → Config (ProbRect a b) n}
    (hFm : Measurable F)
    (hF : ∀ q q' : Config (ProbRect a b) n,
      (∀ x y, probRectEdge x y → dist (q x) (q y) ≤ D / K ∧ dist (q' x) (q' y) ≤ D / K) →
      (∀ x, probRectBoundary x → q x = q' x) →
      F ((q, q'), 0) = q ∧ F ((q, q'), 1) = q' ∧
      (∀ x, LipschitzOnWith Cp (fun t => F ((q, q'), t) x) (Set.Icc 0 1)) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (∀ x, probRectBoundary x → F ((q, q'), t) x = q x) ∧
        ∀ x y, probRectEdge x y → dist (F ((q, q'), t) x) (F ((q, q'), t) y) ≤ (Cp : ℝ) / K)
    {O : Type} [MeasurableSpace O] {η : Measure O} [IsProbabilityMeasure η]
    {act : ℝ × (O × Sph n) → Sph n} {B : Set O} (hact : Measurable act) (hB : MeasurableSet B)
    (hB0 : η B ≠ 0) (hact0 : ∀ o q, act (0, (o, q)) = q)
    (hunif : ∀ q, η.map (fun o => act (1, (o, q))) = sphUnif n)
    (hiso : ∀ o q q', dist (act (1, (o, q))) (act (1, (o, q'))) = dist q q')
    (hgood : ∀ o ∈ B, (∀ t ∈ Set.Icc (0 : ℝ) 1,
          MeasurePreserving (fun q => act (t, (o, q))) (sphUnif n) (sphUnif n)) ∧
        ∀ q, LipschitzOnWith (1 / (K : ℝ)).toNNReal (fun t => act (t, (o, q))) (Set.Icc 0 1))
    {ρ σ : Config (Site R R) n → ℝ≥0∞} {C₀ : ℝ≥0∞}
    (hcomp : Comparison I ρ σ (d / K) C₀)
    {U₀ : Set (Config (Site R R) n)} (hU₀ : short R n (d / K) ⊆ U₀)
    (hprob : IsProbabilityMeasure ((productUnif (Site R R) n).withDensity ρ))
    {C : ℝ} (hCp : (Cp : ℝ) ≤ C) (hC1 : 1 ≤ C) (hC₀ : C₀ ≤ ENNReal.ofReal C)
    (hmid : (η B)⁻¹ ^ I.card * C₀ ≤ ENNReal.ofReal C)
    (pair : Measure (Config (Site R R) n × Config (Site R R) n))
    (hfst : pair.map Prod.fst = (productUnif (Site R R) n).withDensity ρ)
    (hsnd : pair.map Prod.snd = (productUnif (Site R R) n).withDensity ρ)
    (hae : ∀ᵐ w ∂pair, w.1 ∈ short R n (D / K) ∧ w.2 ∈ short R n (D / K) ∧
      agreesOff I w.1 w.2) :
    ∃ (S : Type) (_ : MeasurableSpace S) (P : Measure S) (_ : IsProbabilityMeasure P)
      (y : Fin 3 → S × ℝ → Config (Site R R) n),
      (∀ k, Measurable (y k)) ∧
      P.map (fun p => (y 0 (p, 0), y 2 (p, 1))) = pair ∧
      (∀ᵐ p ∂P, y 0 (p, 1) = y 1 (p, 0) ∧ y 1 (p, 1) = y 2 (p, 0)) ∧
      ∀ k, (∀ᵐ p ∂P, (∀ t ∈ Set.Icc (0 : ℝ) 1, y k (p, t) ∈ U₀) ∧
          (∀ x, LipschitzOnWith C.toNNReal (fun t => y k (p, t) x) (Set.Icc 0 1)) ∧
          ∀ x ∉ I, ∀ t ∈ Set.Icc (0 : ℝ) 1, y k (p, t) x = y k (p, 0) x) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, P.map (fun p => y k (p, t)) ≤
          ENNReal.ofReal C • (productUnif (Site R R) n).withDensity σ := by
  have hK0 : (0 : ℝ) < K := Nat.cast_pos.2 (by omega)
  have hε : (0 : ℝ) ≤ 1 / K := by positivity
  have hpair : IsProbabilityMeasure pair := by
    constructor
    have h := congrArg (fun m : Measure (Config (Site R R) n) => m Set.univ) hfst
    simp only [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ,
      measure_univ] at h
    exact h
  have : IsProbabilityMeasure (normalize (η.restrict B)) :=
    isProbabilityMeasure_normalize (by simpa using hB0) (measure_ne_top _ _)
  set M := Measure.pi fun _ : I => normalize (η.restrict B) with hM
  have hMB : ∀ᵐ o ∂M, ∀ i, o i ∈ B := by
    have h1 : ∀ᵐ x ∂normalize (η.restrict B), x ∈ B :=
      Measure.ae_smul_measure (ae_restrict_mem hB) _
    exact ae_all_iff.2 fun i =>
      (measurePreserving_eval (fun _ : I => normalize (η.restrict B)) i).quasiMeasurePreserving.ae
        h1
  let Gt : (Config (Site R R) n × Config (Site R R) n) → ℝ → Config (Site R R) n :=
    fun w t => spread F o₀ w.1 w.2 t
  let y0 : (((Config (Site R R) n × Config (Site R R) n) × (I → O)) × ℝ) →
      Config (Site R R) n := fun p => turn act I p.2 p.1.2 p.1.1.1
  let y1 : (((Config (Site R R) n × Config (Site R R) n) × (I → O)) × ℝ) →
      Config (Site R R) n := fun p => turn act I 1 p.1.2 (Gt p.1.1 p.2)
  let y2 : (((Config (Site R R) n × Config (Site R R) n) × (I → O)) × ℝ) →
      Config (Site R R) n := fun p => turn act I (1 - p.2) p.1.2 p.1.1.2
  have m0 : Measurable y0 := measurable_turn hact I measurable_snd
    (measurable_snd.comp measurable_fst)
    (measurable_fst.comp (measurable_fst.comp measurable_fst))
  have m1 : Measurable y1 := measurable_turn hact I measurable_const
    (measurable_snd.comp measurable_fst)
    (measurable_spread hFm o₀ (measurable_fst.comp (measurable_fst.comp measurable_fst))
      (measurable_snd.comp (measurable_fst.comp measurable_fst)) measurable_snd)
  have m2 : Measurable y2 := measurable_turn hact I (measurable_const.sub measurable_snd)
    (measurable_snd.comp measurable_fst)
    (measurable_snd.comp (measurable_fst.comp measurable_fst))
  have hflip : ∀ t ∈ Set.Icc (0 : ℝ) 1, 1 - t ∈ Set.Icc (0 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hgoodw : ∀ᵐ w ∂pair, w.1 ∈ short R n (D / K) ∧ w.2 ∈ short R n (D / K) ∧
      (Gt w 0 = w.1 ∧ Gt w 1 = w.2 ∧
        (∀ x, LipschitzOnWith Cp (fun t => Gt w t x) (Set.Icc 0 1)) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, (∀ x ∉ I, Gt w t x = w.1 x) ∧
          ∀ e, chord (Gt w t) e ≤ max (Cp : ℝ) D / K) :=
    hae.mono fun w hw => ⟨hw.1, hw.2.1,
      spread_facts ha hb hR o₀ hK0 hF I hI hw.1 hw.2.1 hw.2.2⟩
  have hgoodp : ∀ᵐ p ∂pair.prod M, (p.1.1 ∈ short R n (D / K) ∧ p.1.2 ∈ short R n (D / K) ∧
      (Gt p.1 0 = p.1.1 ∧ Gt p.1 1 = p.1.2 ∧
        (∀ x, LipschitzOnWith Cp (fun t => Gt p.1 t x) (Set.Icc 0 1)) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, (∀ x ∉ I, Gt p.1 t x = p.1.1 x) ∧
          ∀ e, chord (Gt p.1 t) e ≤ max (Cp : ℝ) D / K)) ∧ ∀ i, p.2 i ∈ B :=
    (Measure.quasiMeasurePreserving_fst.ae hgoodw).and
      (Measure.quasiMeasurePreserving_snd.ae hMB)
  -- the chords of the rotated fields
  have hrot (o : I → O) (ho : ∀ i, o i ∈ B) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1)
      (q : Config (Site R R) n) (c : ℝ) (hq : q ∈ short R n (c / K)) (hc : c + 2 ≤ d) :
      turn act I t o q ∈ short R n (d / K) := by
    intro e
    refine (chord_turn_le hε hact0 (fun o ho => (hgood o ho).2) ho ht q e).trans ?_
    have h1 : c / K + 2 * (1 / K) = (c + 2) / K := by ring
    exact (add_le_add (hq e) le_rfl).trans (h1.trans_le (div_le_div_of_nonneg_right hc hK0.le))
  have hmaxd : max (Cp : ℝ) D + 2 ≤ d := by
    rcases max_cases (Cp : ℝ) D with h | h <;> rw [h.1] <;> assumption
  have hDd' : D / K ≤ d / K := div_le_div_of_nonneg_right (by linarith) hK0.le
  have hwiden (f : ℝ → Sph n) (L : ℝ≥0) (hf : LipschitzOnWith L f (Set.Icc 0 1))
      (hL : (L : ℝ) ≤ C) : LipschitzOnWith C.toNNReal f (Set.Icc 0 1) :=
    hf.weaken (by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (zero_le_one.trans hC1)]
      exact hL)
  have hεC : ((1 / (K : ℝ)).toNNReal : ℝ) ≤ C := by
    rw [Real.coe_toNNReal _ hε]
    refine le_trans ?_ hC1
    rw [div_le_one hK0]
    exact_mod_cast (by omega : 1 ≤ K)
  have end0 (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (f : _ → Config (Site R R) n)
      (hf : Measurable f) (hlaw : pair.map f = (productUnif (Site R R) n).withDensity ρ)
      (hadm : ∀ᵐ w ∂pair, f w ∈ short R n (D / K)) :
      (pair.prod M).map (fun s => turn act I t s.2 (f s.1)) ≤
        ENNReal.ofReal C • (productUnif (Site R R) n).withDensity σ := by
    refine (end_arc hn hact hcomp hDd' hMB (fun o ho => (hgood o ho).1 t ht)
      (fun o ho q hq => hrot o ho t ht q D hq hDd) hf hlaw hadm).trans ?_
    exact Measure.le_iff'.2 fun E => by
      rw [Measure.smul_apply, Measure.smul_apply]
      exact mul_le_mul_left hC₀ _
  refine ⟨_, inferInstance, pair.prod M, inferInstance, ![y0, y1, y2], ?_, ?_, ?_, ?_⟩
  · intro k
    fin_cases k
    exacts [m0, m1, m2]
  · have h : (fun p => (y0 (p, 0), y2 (p, 1))) = Prod.fst := by
      funext p
      change (turn act I 0 p.2 p.1.1, turn act I (1 - 1) p.2 p.1.2) = p.1
      rw [sub_self, turn_zero hact0, turn_zero hact0]
    change (pair.prod M).map (fun p => (y0 (p, 0), y2 (p, 1))) = pair
    rw [h, Measure.map_fst_prod, measure_univ, one_smul]
  · refine hgoodp.mono fun p hp => ?_
    constructor
    · change turn act I 1 p.2 p.1.1 = turn act I 1 p.2 (Gt p.1 0)
      rw [hp.1.2.2.1]
    · change turn act I 1 p.2 (Gt p.1 1) = turn act I (1 - 0) p.2 p.1.2
      rw [hp.1.2.2.2.1, sub_zero]
  · intro k
    fin_cases k
    · refine ⟨hgoodp.mono fun p hp => ⟨fun t ht => ?_, fun x => ?_, fun x hx t _ => ?_⟩,
        fun t ht => end0 t ht Prod.fst measurable_fst hfst (hae.mono fun w hw => hw.1)⟩
      · exact hU₀ (hrot p.2 hp.2 t ht p.1.1 D hp.1.1 hDd)
      · change LipschitzOnWith C.toNNReal (fun t => turn act I t p.2 p.1.1 x) (Set.Icc 0 1)
        unfold turn
        split_ifs with h
        · exact hwiden _ _ ((hgood _ (hp.2 ⟨x, h⟩)).2 (p.1.1 x)) hεC
        · exact (LipschitzWith.const' (p.1.1 x)).lipschitzOnWith
      · change turn act I t p.2 p.1.1 x = turn act I 0 p.2 p.1.1 x
        rw [turn_of_notMem _ _ _ _ hx, turn_of_notMem _ _ _ _ hx]
    · refine ⟨hgoodp.mono fun p hp => ⟨fun t ht => ?_, fun x => ?_, fun x hx t ht => ?_⟩,
        fun t ht => ?_⟩
      · refine hU₀ (hrot p.2 hp.2 1 (Set.right_mem_Icc.2 zero_le_one) _ (max (Cp : ℝ) D) ?_
          hmaxd)
        exact (hp.1.2.2.2.2.2 t ht).2
      · change LipschitzOnWith C.toNNReal (fun t => turn act I 1 p.2 (Gt p.1 t) x)
          (Set.Icc 0 1)
        have hG := hp.1.2.2.2.2.1 x
        unfold turn
        split_ifs with h
        · refine hwiden _ Cp (LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_) hCp
          rw [hiso]
          exact hG.dist_le_mul s hs t ht
        · exact hwiden _ Cp hG hCp
      · change turn act I 1 p.2 (Gt p.1 t) x = turn act I 1 p.2 (Gt p.1 0) x
        rw [turn_of_notMem _ _ _ _ hx, turn_of_notMem _ _ _ _ hx,
          (hp.1.2.2.2.2.2 t ht).1 x hx,
          (hp.1.2.2.2.2.2 0 (Set.left_mem_Icc.2 zero_le_one)).1 x hx]
      · have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.right_mem_Icc.2 zero_le_one
        refine (middle_arc hn hact hB hB0 hunif hcomp hDd' (P := pair) (f := Prod.fst)
          (G := fun w => Gt w t) measurable_fst
          (measurable_spread hFm o₀ measurable_fst measurable_snd measurable_const)
          hfst (hae.mono fun w hw => hw.1)
          (hgoodw.mono fun w hw => (hw.2.2.2.2.2 t ht).1)
          (hgoodp.mono fun p hp => hrot p.2 hp.2 1 h1 _ (max (Cp : ℝ) D)
            (hp.1.2.2.2.2.2 t ht).2 hmaxd)).trans ?_
        exact Measure.le_iff'.2 fun E => by
          rw [Measure.smul_apply, Measure.smul_apply]
          exact mul_le_mul_left hmid _
    · refine ⟨hgoodp.mono fun p hp => ⟨fun t ht => ?_, fun x => ?_, fun x hx t _ => ?_⟩,
        fun t ht => end0 (1 - t) (hflip t ht) Prod.snd measurable_snd hsnd
          (hae.mono fun w hw => hw.2.1)⟩
      · exact hU₀ (hrot p.2 hp.2 (1 - t) (hflip t ht) p.1.2 D hp.1.2.1 hDd)
      · change LipschitzOnWith C.toNNReal (fun t => turn act I (1 - t) p.2 p.1.2 x)
          (Set.Icc 0 1)
        unfold turn
        split_ifs with h
        · refine hwiden _ _ (LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_) hεC
          refine (((hgood _ (hp.2 ⟨x, h⟩)).2 (p.1.2 x)).dist_le_mul _ (hflip s hs) _
            (hflip t ht)).trans_eq ?_
          rw [dist_sub_left]
        · exact (LipschitzWith.const' (p.1.2 x)).lipschitzOnWith
      · change turn act I (1 - t) p.2 p.1.2 x = turn act I (1 - 0) p.2 p.1.2 x
        rw [turn_of_notMem _ _ _ _ hx, turn_of_notMem _ _ _ _ hx]

/-- The random path of P2:L6209–6224, from the energy comparison `GapTerminalDensity`. -/
theorem GapTerminalPathLaw.proof_of (hden : GapTerminalDensity.Stmt) :
    GapTerminalPathLaw.Stmt := by
  intro n hn a₂ ha₂
  obtain ⟨Cp, K₁, -, -, hpath⟩ :=
    ProbRectSpinPath.proof n (by omega) (2 * a₂) (by linarith)
  set d₀ := max (3 * a₂) ((Cp : ℝ) + 2) with hd₀
  obtain ⟨a₃, K₂, hda, hK₂, hden⟩ := hden n hn a₂ ha₂ d₀ (le_max_left _ _)
  refine ⟨a₃, max K₁ K₂, (le_max_left _ _).trans hda, hK₂.trans (le_max_right _ _),
    fun L r hr hra hK _ _ => ?_⟩
  obtain ⟨H₀, hH₀, hden⟩ := hden L r hr hra ((le_max_right _ _).trans hK)
  refine ⟨H₀, hH₀, fun H hH => ?_⟩
  obtain ⟨C₀, hC₀, hden⟩ := hden H hH
  set K := r.t.mesh with hKdef
  have hK1 : K₁ ≤ K := (le_max_left _ _).trans hK
  have hK2 : 2 ≤ K := hK₂.trans ((le_max_right _ _).trans hK)
  obtain ⟨O, _, η, _, act, B, hact, hB, hB0, hact0, hunif, hiso, hgood⟩ :=
    exists_small_rotation n (by omega) (1 / (K : ℝ)) (by
      have : (0 : ℝ) < K := Nat.cast_pos.2 (by omega)
      positivity)
  set m := (η B)⁻¹ ^ (25 * K ^ 2) with hm
  have hmtop : m ≠ ∞ := ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 hB0)
  set C := C₀ + C₀ * m.toReal + 25 * (K : ℝ) ^ 2 + Cp + 1 with hC
  have hCp0 : (0 : ℝ) ≤ Cp := Cp.2
  have hm0 : 0 ≤ C₀ * m.toReal := mul_nonneg hC₀.le ENNReal.toReal_nonneg
  have hK0 : (0 : ℝ) ≤ 25 * (K : ℝ) ^ 2 := by positivity
  have hCpos : 0 < C := by linarith
  refine ⟨C, H, hCpos, le_rfl, fun β _ R _ hs D hD hmar => ?_⟩
  intro s i ν U₀
  have : NeZero (s.sideAt false i) := s.levelNeZero hs false i
  obtain ⟨hlaw, hcomp⟩ := hden β R hs D hD hmar
  obtain ⟨-, hmargin⟩ := hmar
  obtain ⟨hsize, hchart⟩ := hmargin false
  have hU₀ : short (s.sideAt false i) n (d₀ / K) ⊆ U₀ := by
    intro q hq
    have h := hchart q fun e => (hq e).trans
      (div_le_div_of_nonneg_right hda (Nat.cast_nonneg _))
    have hT : 0 < r.t.T := hr.2.2.2.2.1.2.2.2.2.2.2.2.1
    exact ⟨h.1, h.2.trans (half_lt_self hT)⟩
  refine ⟨(CompactLaws.isOpen_chart _).inter (CompactLaws.isOpen_ecut_lt _ _), fun z => ?_⟩
  intro I Bd
  change 2000 * (10 * K + r.s₀ + 1) < s.sideAt false i at hsize
  have hw : 5 ≤ s.sideAt false i / K := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    omega
  have : NeZero (s.sideAt false i / K) := ⟨by omega⟩
  obtain ⟨a, b, o₀, haK, ha4, hbK, hb4, ha, hb, hbox⟩ :=
    incident_eq_box (R := s.sideAt false i) (K := K) hK2 hw z
  have hI : I = box o₀ a b \ Gap.boundary (box o₀ a b) := by
    change incidentInterior z = _
    unfold incidentInterior
    rw [hbox]
  have hIcard : I.card ≤ 25 * K ^ 2 := by
    have h1 : I.card ≤ (a + 1) * (b + 1) := by
      rw [hI]
      refine (Finset.card_le_card Finset.sdiff_subset).trans (Finset.card_image_le.trans ?_)
      simp [ProbRect]
    refine h1.trans ((Nat.mul_le_mul (by omega : a + 1 ≤ 5 * K) (by omega : b + 1 ≤ 5 * K)).trans
      (le_of_eq (by ring)))
  refine ⟨?_, fun pair hfst hsnd hae => ?_⟩
  · have : (I.card : ℝ) ≤ 25 * (K : ℝ) ^ 2 := by exact_mod_cast hIcard
    linarith
  obtain ⟨F, hFm, hF⟩ := hpath K a b hK1 haK ha4 hbK hb4
  have hn3 : 3 ≤ s.n := by change 3 ≤ n; omega
  have hR3 : 3 ≤ s.sideAt false (Fin.last s.J) := by
    change 3 ≤ s.sideAt false i
    omega
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    hCmove, hcDrop, hcPath, -⟩ := hr
  obtain ⟨hprob, hmeas⟩ := terminal_facts (D := D) hD.1 hn3 hCmove hcDrop hcPath hR3
    (hD.2.2.2.2.1 false (Fin.last _)).1
  have hν : ∀ B', ν B' = (productUnif (s.LevelSite false i) n).withDensity
      (finalDensity D r.t r.a₂ r.cut B') := fun B' => congrFun hlaw B'
  have hm1 : (η B)⁻¹ ^ I.card ≤ m :=
    pow_le_pow_right₀ (ENNReal.one_le_inv.2 prob_le_one) hIcard
  have hmid : (η B)⁻¹ ^ I.card * ENNReal.ofReal C₀ ≤ ENNReal.ofReal C := by
    refine (mul_le_mul_left hm1 _).trans ?_
    rw [← ENNReal.ofReal_toReal hmtop, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, mul_comm]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hd3 : 3 * a₂ ≤ d₀ := le_max_left _ _
  have hdCp : (Cp : ℝ) + 2 ≤ d₀ := le_max_right _ _
  have h := path_law (R := s.sideAt false i) (n := n) (K := K) (by omega) hR3 hK2 ha hb o₀ hI
    (D := 2 * a₂) (d := d₀) hdCp (by linarith) hFm (fun q q' h1 h2 => hF q q' h1 h2) hact hB hB0
    hact0 hunif hiso hgood (ρ := finalDensity D r.t r.a₂ r.cut ∅)
    (σ := finalDensity D r.t r.a₂ r.cut Bd) (C₀ := ENNReal.ofReal C₀)
    ⟨hmeas _, hmeas _, fun q hq v hv hqv => hcomp z q v hq hv hqv⟩ hU₀
    (by rw [← hν ∅]; exact hprob) (C := C) (by linarith) (by linarith)
    (ENNReal.ofReal_le_ofReal (by linarith)) hmid pair (hfst.trans (hν ∅))
    (hsnd.trans (hν ∅))
    (hae.mono fun w hw => ⟨short_of_admissible ha₂ (hra ▸ hw.1),
      short_of_admissible ha₂ (hra ▸ hw.2.1), hw.2.2⟩)
  rw [hν Bd]
  exact h

end SigmaModel
