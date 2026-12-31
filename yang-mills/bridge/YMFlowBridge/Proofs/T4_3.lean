/-
Uses OpenAI's library (`YM`, Apache License 2.0, commit 3456e5e7); the argument follows
`Work.F04.prediction_germ` and `Push.prediction_cont`.
-/
import YMFlowBridge.Statements.Local
import YM.Work.F04.Choices

/-!
# Proof of T4.3

The cover field is periodized to a torus of side `f = 2 (R + L) L` on which the box
`B_i` lies in the window. T4.0 and the locality of T4.1 give `q_i(U; l, r, z) = S.prediction (Ψ U) k (0, i)`;
OpenAI's germ of the prediction at the flat field and its smoothness give the claim.
-/

noncomputable section

namespace Bridge.T4_3

open YM YM.Lattice YM.RG YM.Wilson Filter Topology

section torus

variable (P : Patch)

/-- The coarse side of the auxiliary torus. -/
def cSide : Side := ⟨2 * (P.radius + P.L.val), by
  have := P.L.pos; have : 0 < P.radius := Nat.mul_pos (by have := P.coarse; omega) P.L.pos
  omega⟩

/-- The fine side of the auxiliary torus. -/
def fSide : Side := cSide P * P.L

theorem fSide_val : (fSide P).val = (cSide P).val * P.L.val := rfl

theorem two_le_fSide : 2 * (P.radius + P.L.val) ≤ (fSide P).val := by
  rw [fSide_val]
  have := P.L.pos
  have : (cSide P).val = 2 * (P.radius + P.L.val) := rfl
  nlinarith

variable (C : KernelChoices)

/-- The step data of the auxiliary torus. -/
def sd : StepData (cSide P) (fSide P) := ⟨P, C, fSide_val P⟩

theorem cSide_val : (cSide P).val = 2 * (P.radius + P.L.val) := rfl

theorem step_ne_zero (i : Axis) : (step i : Site (cSide P)) ≠ 0 := by
  intro h
  have h1 := congr_fun h i
  simp only [step_apply, if_true, Pi.zero_apply] at h1
  have h2 : ((1 : ℕ) : ZMod (cSide P).val) = 0 := by simpa using h1
  rw [ZMod.natCast_eq_zero_iff] at h2
  have := Nat.le_of_dvd one_pos h2
  have := P.coarse
  have : 0 < P.radius := Nat.mul_pos (by omega) P.L.pos
  rw [cSide_val] at *
  omega

theorem embed_zero : (sd P C).ratio.embed 0 = 0 := by
  have : lift (0 : Lattice.Site (cSide P)) = 0 := lift_eq_iff.mpr ⟨(map_zero _).symm, fun i => by simp⟩
  simp [Ratio.embed, this]

end torus

section transfer

open scoped Classical

variable {G : Gauge} (P : Patch) (C : KernelChoices) (i : Axis)

theorem mem_window {x : Cover} (hx : x ∈ boxSites P i) (a : Axis) :
    -((fSide P).val : ℤ) < 2 * x a ∧ 2 * x a ≤ (fSide P).val := by
  have h := Finset.mem_Icc.mp hx
  have h1 := h.1 a
  have h2 := h.2 a
  have h3 := two_le_fSide P
  have h4 : (2 * (P.radius + P.L.val) : ℤ) ≤ (fSide P).val := by exact_mod_cast h3
  have h5 : (0 : ℤ) < P.L.val := by exact_mod_cast P.L.pos
  have h6 : (0 : ℤ) ≤ P.radius := by positivity
  simp only at h1 h2
  split_ifs at h2 <;> constructor <;> omega

theorem lift_wrap {x : Cover} (hx : x ∈ boxSites P i) : lift (wrap (fSide P) x) = x :=
  lift_eq_iff.mpr ⟨rfl, mem_window P i hx⟩

/-- The periodization of a cover field to the auxiliary torus: the links of the box, and `1` elsewhere. -/
def Psi (U : CoverConfig G) : Config G (fSide P) := fun e =>
  if (lift e.1, e.2) ∈ boxLinks P i then U (lift e.1, e.2) else 1

theorem Psi_expand (U : CoverConfig G) (e : Edge Cover) (he : e ∈ boxLinks P i) :
    expandAt ((sd P C).ratio.embed 0) (Psi P i U) e = U e := by
  have h1 : e.1 ∈ boxSites P i := by
    unfold boxLinks at he
    simp only [Finset.mem_filter, Finset.mem_product] at he
    exact he.1.1
  rw [embed_zero]
  simp only [expandAt, add_zero, Psi, lift_wrap P i h1, if_pos he]

/-- The tags of one link `(0, i)` of the torus. -/
def kTag (l r : P.FrameTag) (z : P.Points) : (sd P C).Choices :=
  (fun y => if y = 0 then l else r, fun _ => z)

theorem coverPred_eq (h40 : T4_0.Stmt) (h41 : T4_1.Stmt) (hbr : P.Branches C G) (U : CoverConfig G)
    (l r : P.FrameTag) (z : P.Points) :
    coverPred C P i U l r z = (sd P C).prediction (Psi P i U) (kTag P C l r z) (0, i) := by
  have h := (h40 (G := G) (sd P C) (Psi P i U) (kTag P C l r z) 0 i).2
  have hl := ((h41 C P hbr i).2 l r z).1
  have hk : (kTag P C l r z).1 (0 + step i) = r := by
    simp only [kTag, zero_add, if_neg (step_ne_zero P i)]
  have hk0 : (kTag P C l r z).1 0 = l := by simp only [kTag, if_true]
  have he : ∀ e ∈ boxLinks P i, expandAt 0 (Psi P i U) e = U e := fun e he => by
    have := Psi_expand P C i U e he
    rwa [embed_zero] at this
  have h2 : coverPred C P i (expandAt 0 (Psi P i U)) l r z = coverPred C P i U l r z :=
    (hl (expandAt 0 (Psi P i U)) U (fun e h1 h2 => by
      refine he e ?_
      unfold boxLinks
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
      exact ⟨h1, h2⟩))
  refine h2.symm.trans ?_
  have h3 : (sd P C).ratio.embed 0 = (0 : Site (fSide P)) := embed_zero P C
  have h4 : (kTag P C l r z).2 (0, i) = z := rfl
  rw [h, h3, hk, hk0, h4]
  rfl

end transfer

section small

open scoped Matrix.Norms.Frobenius

variable {G : Gauge}

theorem eq_one_of_chord {g : G.El} (h : G.chord g = 0) : g = 1 := by
  unfold Gauge.chord at h
  have hd : 0 < Real.sqrt (G.repDim : ℝ) := by
    apply Real.sqrt_pos.mpr
    exact_mod_cast Nat.succ_pos _
  rw [div_eq_zero_iff] at h
  rcases h with h | h
  · apply G.mat_injective
    rw [Gauge.mat_one]
    exact sub_eq_zero.mp (norm_eq_zero.mp h)
  · exact absurd h hd.ne'

/-- Every neighbourhood of `1` contains a chord ball. -/
theorem chord_nhds {N : Set G.El} (hN : N ∈ 𝓝 (1 : G.El)) : ∃ s : ℝ, 0 < s ∧ ∀ g : G.El, G.chord g < s → g ∈ N := by
  have hK : IsCompact (interior N)ᶜ := (isOpen_interior (s := N)).isClosed_compl.isCompact
  by_cases hne : (interior N)ᶜ.Nonempty
  · obtain ⟨g0, hg0, hmin⟩ := hK.exists_isMinOn hne G.continuous_chord.continuousOn
    have h1 : g0 ≠ 1 := fun h => hg0 (h ▸ mem_interior_iff_mem_nhds.mpr hN)
    have hpos : 0 < G.chord g0 :=
      lt_of_le_of_ne (G.chord_nonneg g0) (fun h => h1 (eq_one_of_chord h.symm))
    refine ⟨G.chord g0, hpos, fun g hg => ?_⟩
    by_contra hgN
    have : g ∈ (interior N)ᶜ := fun hh => hgN (interior_subset hh)
    exact absurd (hmin this) (not_le.mpr hg)
  · refine ⟨1, one_pos, fun g _ => ?_⟩
    by_contra hgN
    exact hne ⟨g, fun hh => hgN (interior_subset hh)⟩

/-- A property of fields near `1` holds for all fields of small chord. -/
theorem chord_pi {ι : Type*} [Finite ι] {p : (ι → G.El) → Prop} (h : ∀ᶠ V in 𝓝 (1 : ι → G.El), p V) :
    ∃ s : ℝ, 0 < s ∧ ∀ V : ι → G.El, (∀ e, G.chord (V e) < s) → p V := by
  rw [nhds_pi, Filter.eventually_iff, Filter.mem_pi] at h
  obtain ⟨I, -, t, ht, hI⟩ := h
  have hs : ∀ e, ∃ s : ℝ, 0 < s ∧ ∀ g : G.El, G.chord g < s → g ∈ t e := fun e =>
    chord_nhds (by simpa using ht e)
  choose se hse hse' using hs
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s ∧ ∀ e, s < se e := by
    rw [Filter.eventually_and]
    refine ⟨self_mem_nhdsWithin, Filter.eventually_all.2 fun e => ?_⟩
    exact Filter.eventually_of_mem (show Set.Ioo 0 (se e) ∈ 𝓝[>] (0 : ℝ) from Ioo_mem_nhdsGT (hse e)) fun s hs => hs.2
  obtain ⟨s, hs0, hs1⟩ := hev.exists
  exact ⟨s, hs0, fun V hV => hI fun e _ => hse' e _ ((hV e).trans (hs1 e))⟩

end small

section tags

open scoped Classical

variable {G : Gauge} (P : Patch) (C : KernelChoices) (i : Axis)

theorem Psi_chord {U : CoverConfig G} {s : ℝ} (hs : 0 < s) (hU : LinkSmall P i s U) (e : Edge (Site (fSide P))) :
    G.chord (Psi P i U e) < s := by
  unfold Psi
  split_ifs with h
  · exact hU _ h
  · simpa using hs

/-- The tags give the same value near the flat field of the torus. -/
theorem tags_eventually (hbr : P.Branches C G) :
    ∀ᶠ V in 𝓝 (1 : Config G (fSide P)), ∀ (l r : P.FrameTag) (z : P.Points),
      (sd P C).prediction V (kTag P C l r z) (0, i) =
        (sd P C).prediction V (kTag P C (defaultTag P) (defaultTag P) P.center) (0, i) := by
  rw [Filter.eventually_all]; intro l
  rw [Filter.eventually_all]; intro r
  rw [Filter.eventually_all]; intro z
  filter_upwards [Work.F04.prediction_germ (S := sd P C) hbr (kTag P C l r z)
    (kTag P C (defaultTag P) (defaultTag P) P.center)] with V hV
  exact congr_fun hV (0, i)

theorem tag_indep (h40 : T4_0.Stmt) (h41 : T4_1.Stmt) (hbr : P.Branches C G) :
    ∃ s : ℝ, 0 < s ∧ ∀ U : CoverConfig G, LinkSmall P i s U → ∀ (l r : P.FrameTag) (z : P.Points),
      coverPred C P i U l r z = coverPred₀ C P i U := by
  obtain ⟨s, hs, h⟩ := chord_pi (tags_eventually P C i hbr)
  refine ⟨s, hs, fun U hU l r z => ?_⟩
  rw [coverPred₀, coverPred_eq P C i h40 h41 hbr, coverPred_eq P C i h40 h41 hbr]
  exact h (Psi P i U) (Psi_chord P i hs hU) l r z

end tags

section logs

open scoped Matrix.Norms.Frobenius ContDiff

open YM.Exterior YM.Gauge YM.Push YM.Precision

variable {G : Gauge} {f : Side}

/-- The logarithm field of a link field near `1`. -/
def Lam (V : Config G f) : In G f := fun b => G.plog (G.mat (V (b.1, axisEquiv.symm b.2)))

theorem Lam_one : Lam (1 : Config G f) = 0 := by
  ext1 b; simp [Lam]

theorem Lam_tendsto : Tendsto (Lam : Config G f → In G f) (𝓝 1) (𝓝 0) := by
  have hc : ContinuousAt (Lam : Config G f → In G f) 1 := by
    apply continuousAt_pi.mpr
    intro b
    let g := fun U : Config G f => G.mat (U (b.1, axisEquiv.symm b.2))
    have hh : Continuous g := by unfold g; fun_prop
    have he : ContinuousAt G.plog (g 1) := by
      rw [show g 1 = 1 from G.mat_one]; exact G.plog_diff.continuousAt
    exact he.comp hh.continuousAt
  simpa only [Lam_one] using hc.tendsto

theorem represent_Lam : ∀ᶠ V in 𝓝 (1 : Config G f), represent (Lam V) = V := by
  have he (b : Edge (Site f)) : ∀ᶠ U : Config G f in 𝓝 1, G.lieExp (G.plog (G.mat (U b))) = U b :=
    ((continuous_apply b).tendsto (1 : Config G f)).eventually G.plog_right
  filter_upwards [eventually_all.mpr he] with U hu
  funext b
  simpa only [Lam, represent, increment, collect,
    show axisEquiv.symm (coord b.2) = b.2 from axisEquiv.symm_apply_apply b.2,
    Pi.one_apply, mul_one] using! hu b

theorem continuous_lieExp : Continuous (G.lieExp : G.Color → G.El) := by
  have hemb := (G.continuous_mat.isClosedEmbedding G.mat_injective).isEmbedding
  rw [hemb.continuous_iff]
  exact G.exp_jet.continuous

end logs

section chart

open scoped Classical Matrix.Norms.Frobenius ContDiff

open YM.Exterior YM.Gauge YM.Push YM.Precision

variable {G : Gauge} (P : Patch) (i : Axis)

/-- The left increment of a cover field on the links of the box. -/
def upd (U : CoverConfig G) (v : boxLinks P i → G.Color) : CoverConfig G :=
  fun e => if h : e ∈ boxLinks P i then G.lieExp (v ⟨e, h⟩) * U e else U e

theorem upd_zero (U : CoverConfig G) : upd P i U 0 = U := by
  funext e; simp [upd]

theorem Psi_upd_continuous (U : CoverConfig G) : Continuous fun v => Psi P i (upd P i U v) := by
  refine continuous_pi fun e => ?_
  unfold Psi
  split_ifs with h
  · simp only [upd, dif_pos h]
    exact Continuous.mul (continuous_lieExp.comp (continuous_apply (⟨_, h⟩ : boxLinks P i))) continuous_const
  · exact continuous_const

theorem Lam_Psi_upd (U : CoverConfig G)
    (hU : ∀ e : Edge (Site (fSide P)), ContDiffAt ℝ ω G.plog (G.mat (Psi P i U e))) :
    ContDiffAt ℝ ω (fun v => Lam (Psi P i (upd P i U v))) 0 := by
  refine contDiffAt_pi.2 fun b => ?_
  have hb := hU (b.1, axisEquiv.symm b.2)
  unfold Lam
  unfold Psi at hb ⊢
  by_cases h : (lift (b.1, axisEquiv.symm b.2).1, (b.1, axisEquiv.symm b.2).2) ∈ boxLinks P i
  · simp only [if_pos h] at hb ⊢
    simp only [upd, dif_pos h, Gauge.mat_mul]
    have h1 : ContDiffAt ℝ ω (fun v : boxLinks P i → G.Color => G.mat (G.lieExp (v ⟨_, h⟩)) *
        G.mat (U (lift (b.1, axisEquiv.symm b.2).1, (b.1, axisEquiv.symm b.2).2))) 0 :=
      ((G.exp_jet.comp (contDiff_apply ℝ G.Color (⟨_, h⟩ : boxLinks P i))).mul contDiff_const).contDiffAt
    refine ContDiffAt.comp (g := G.plog) (f := fun v : boxLinks P i → G.Color =>
      G.mat (G.lieExp (v ⟨_, h⟩)) * G.mat (U (lift (b.1, axisEquiv.symm b.2).1,
        (b.1, axisEquiv.symm b.2).2))) 0 ?_ h1
    simpa using hb
  · simp only [if_neg h, Gauge.mat_one, G.plog_one]
    exact contDiffAt_const

end chart

section smooth

open scoped Classical Matrix.Norms.Frobenius ContDiff

open YM.Exterior YM.Gauge YM.Push YM.Precision

variable {G : Gauge} (P : Patch) (C : KernelChoices) (i : Axis)

/-- OpenAI's smooth map `x ↦ q(represent x)` at the default tags. -/
def Phi (x : In G (fSide P)) : G.Mat :=
  G.mat ((sd P C).prediction (represent x) (kTag P C (defaultTag P) (defaultTag P) P.center) (0, i))

theorem Phi_diff (hbr : P.Branches C G) : ContDiffAt ℝ ω (Phi (G := G) P C i) 0 :=
  Push.prediction_cont (sd P C) hbr (0, i) (kTag P C (defaultTag P) (defaultTag P) P.center)

/-- The three smallness conditions of the smoothness argument, on a torus field. -/
theorem smallness (hbr : P.Branches C G) :
    ∃ W : Set (Config G (fSide P)), IsOpen W ∧ (1 : Config G (fSide P)) ∈ W ∧
      (∀ V ∈ W, represent (Lam V) = V) ∧
      ∃ s : ℝ, 0 < s ∧ ∀ V : Config G (fSide P), (∀ e, G.chord (V e) < s) →
        V ∈ W ∧ ContDiffAt ℝ ω (Phi (G := G) P C i) (Lam V) ∧
          ∀ e, ContDiffAt ℝ ω G.plog (G.mat (V e)) := by
  obtain ⟨W, hWsub, hWopen, hW1⟩ := mem_nhds_iff.mp (represent_Lam (G := G) (f := fSide P))
  refine ⟨W, hWopen, hW1, hWsub, ?_⟩
  have h1 : ∀ᶠ V in 𝓝 (1 : Config G (fSide P)), V ∈ W := hWopen.mem_nhds hW1
  have h2 : ∀ᶠ V in 𝓝 (1 : Config G (fSide P)), ContDiffAt ℝ ω (Phi (G := G) P C i) (Lam V) :=
    Lam_tendsto.eventually ((Phi_diff P C i hbr).eventually (by simp))
  have h3 : ∀ᶠ V in 𝓝 (1 : Config G (fSide P)), ∀ e, ContDiffAt ℝ ω G.plog (G.mat (V e)) := by
    rw [Filter.eventually_all]
    intro e
    have hm : Tendsto (fun V : Config G (fSide P) => G.mat (V e)) (𝓝 1) (𝓝 1) := by
      have := (G.continuous_mat.comp (continuous_apply e)).tendsto (1 : Config G (fSide P))
      exact this
    exact hm.eventually (G.plog_diff.eventually (by simp))
  exact chord_pi (h1.and (h2.and h3))

theorem smooth_chart (h40 : T4_0.Stmt) (h41 : T4_1.Stmt) (hbr : P.Branches C G) :
    ∃ s : ℝ, 0 < s ∧ ∀ U : CoverConfig G, LinkSmall P i s U →
      ContDiffAt ℝ ω (fun v => Phi (G := G) P C i (Lam (Psi P i (upd P i U v)))) 0 ∧
      ∀ᶠ v in 𝓝 (0 : boxLinks P i → G.Color),
        Phi (G := G) P C i (Lam (Psi P i (upd P i U v))) = G.mat (coverPred₀ C P i (upd P i U v)) := by
  obtain ⟨W, hWo, -, hWr, s, hs, h⟩ := smallness P C i hbr
  refine ⟨s, hs, fun U hU => ?_⟩
  obtain ⟨hW, hP, hl⟩ := h _ (Psi_chord P i hs hU)
  refine ⟨?_, ?_⟩
  · have h1 := Lam_Psi_upd P i U hl
    have e0 : upd P i U 0 = U := upd_zero P i U
    refine ContDiffAt.comp (g := Phi (G := G) P C i) (f := fun v => Lam (Psi P i (upd P i U v))) 0 ?_ h1
    simpa only [e0] using hP
  · have hc : Tendsto (fun v => Psi P i (upd P i U v)) (𝓝 0) (𝓝 (Psi P i U)) := by
      have := (Psi_upd_continuous P i U).continuousAt (x := 0)
      rw [ContinuousAt, upd_zero] at this
      exact this
    filter_upwards [hc.eventually (hWo.mem_nhds hW)] with v hv
    unfold Phi
    rw [hWr _ hv, coverPred₀, coverPred_eq P C i h40 h41 hbr]

end smooth

section final

open scoped Classical Matrix.Norms.Frobenius ContDiff

variable {G : Gauge}

/-- Smoothness of a matrix function in the Frobenius norm gives smoothness of its entries (sup norm). -/
theorem entries_smooth {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (F : X → G.Mat) (x : X)
    (h : ContDiffAt ℝ ω F x) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun v : X => fun s t : Fin G.repDim => F v s t) x := by
  refine contDiffAt_pi.2 fun s => contDiffAt_pi.2 fun t => ?_
  let L : G.Mat →L[ℝ] ℂ := LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ s t)
  exact (L.contDiff.contDiffAt.comp x (h.of_le le_top))

theorem proof (h40 : T4_0.Stmt) (h41 : T4_1.Stmt) : T4_3.Stmt := by
  intro G C P hbr i
  obtain ⟨s₁, hs₁, h₁⟩ := tag_indep P C i h40 h41 hbr
  obtain ⟨s₂, hs₂, h₂⟩ := smooth_chart P C i h40 h41 hbr
  have hmono : ∀ U : CoverConfig G, LinkSmall P i (min s₁ s₂) U → LinkSmall P i s₁ U ∧ LinkSmall P i s₂ U :=
    fun U hU => ⟨fun e he => (hU e he).trans_le (min_le_left _ _), fun e he => (hU e he).trans_le (min_le_right _ _)⟩
  refine ⟨min s₁ s₂, lt_min hs₁ hs₂, fun U hU => h₁ U (hmono U hU).1, fun U hU => ?_⟩
  obtain ⟨hd, he⟩ := h₂ U (hmono U hU).2
  have hd' : ContDiffAt ℝ ω (fun v => G.mat (coverPred₀ C P i (upd P i U v))) 0 :=
    hd.congr_of_eventuallyEq (he.mono fun v hv => hv.symm)
  exact entries_smooth _ _ hd'

end final

end Bridge.T4_3
