module

public import SigmaModel.Statements.Stiff.MatchedParts
public import SigmaModel.Proofs.Stiff.MatchedChangeValue.Geometry
public import SigmaModel.Proofs.Moves.FineMatch.Means
public import SigmaModel.Proofs.Compact.MinimumMatch.Smooth

/-!
# `MatchedChangeValue` (Paper 2, P2:L2829–2841)

The changed set and the second difference of the values of the four potentials. The site terms
cancel on each grid. The noise terms of the two grids are equal, because the bump is even and the
matched blocks are isometric. The energies are compared with `ClusterIncrement`, the histories with
`HistoryIncrement` for the match of half the margin about the changed sets, and the spins are those
of `DiskFieldMatch`.
-/

public section

open SigmaModel.Compact SigmaModel.Stiff

namespace SigmaModel.MatchedChangeValue

variable {g g' : Grid} {d n : ℕ}

/-- The part of the endpoint potential which is not a sum of site terms. -/
@[expose] noncomputable def core (D : ConditionalData g d) (q : Config g.X (d + 1))
    (V : Config g.Y (d + 1)) : ℝ :=
  D.incoming.U q + g.Wzero D.φ q V - Real.log (D.Z (q, V)) / D.b

/-- The site terms cancel in a difference of two endpoints on one grid. -/
theorem diskBase_sub {ι : Type} [Fintype ι] [DecidableEq ι] (D : ConditionalData g d)
    (V₀ V₁ : Config g.Y (d + 1)) (E₀ E₁ : Frame d g.X) (emb : g.X ↪ ι)
    (z : EuclidCoords ι d) (q₀ q₁ : Config g.X (d + 1))
    (h₀ : ∀ x, (q₀ x : Amb (d + 1)) =
      spinAt (D.centres V₀ x : Amb (d + 1)) (E₀ x) (euclidSite z (emb x)))
    (h₁ : ∀ x, (q₁ x : Amb (d + 1)) =
      spinAt (D.centres V₁ x : Amb (d + 1)) (E₁ x) (euclidSite z (emb x))) :
    diskBase D V₁ E₁ emb z - diskBase D V₀ E₀ emb z = core D q₁ V₁ - core D q₀ V₀ := by
  unfold diskBase core
  simp only [← h₀, ← h₁]
  rw [CompactMinimumComparison.normalizedExtension_coe,
    CompactMinimumComparison.normalizedExtension_coe]
  ring

/-- The noise chord of a block reads only the spins and the coarse spin of that block. -/
theorem noiseChord_congr (φ : ℝ → ℝ) (q₀ q₁ : Config g.X n) (V₀ V₁ : Config g.Y n) (Y : g.Y)
    (hq : ∀ x, g.index x = Y → q₁ x = q₀ x) (hV : V₁ Y = V₀ Y) :
    g.noiseChord φ q₁ V₁ Y = g.noiseChord φ q₀ V₀ Y := by
  have h : g.mean φ q₁ Y = g.mean φ q₀ Y := by
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : g.index x = Y
    · rw [hq x hx]
    · have h0 : g.Q φ Y x = 0 := by simp [Grid.Q, Grid.raw, hx]
      rw [h0, zero_smul, zero_smul]
  unfold Grid.noiseChord
  rw [h, hV]

/-- A change of the noise cost is a sum over the blocks where something changes. -/
theorem Wzero_sub (φ : ℝ → ℝ) (q₀ q₁ : Config g.X n) (V₀ V₁ : Config g.Y n) (B : Finset g.Y)
    (h : ∀ Y ∉ B, V₁ Y = V₀ Y ∧ ∀ x, g.index x = Y → q₁ x = q₀ x) :
    g.Wzero φ q₁ V₁ - g.Wzero φ q₀ V₀ =
      ∑ Y ∈ B, ((g.noiseChord φ q₁ V₁ Y) ^ 2 / 2 - (g.noiseChord φ q₀ V₀ Y) ^ 2 / 2) := by
  unfold Grid.Wzero
  rw [← Finset.sum_sub_distrib]
  refine (Finset.sum_subset (Finset.subset_univ B) fun Y _ hY => ?_).symm
  rw [noiseChord_congr φ q₀ q₁ V₀ V₁ Y (h Y hY).2 (h Y hY).1, sub_self]

/-- The changes of the noise cost on the two grids are equal. -/
theorem noise_increment (hg : g.Legal) (hg' : g'.Legal) {A : Finset g.Y} {A' : Finset g'.Y}
    {s r : ℕ} (m : Match A A' s) (P : RulePatchMap g.index id g'.index id m)
    (hP : P.GridOffsets) {φ : ℝ → ℝ} (hφ : IsBump φ) (hr : r ≤ s)
    (q : Bool → Config g.X n) (q' : Bool → Config g'.X n)
    (V : Bool → Config g.Y n) (V' : Bool → Config g'.Y n)
    (hV : ∀ t, m.agree (V t) (V' t))
    (hq : ∀ (t : Bool) (x : {x : g.X // g.index x ∈ neighbourhood A s}),
      g.index x.val ∈ neighbourhood A r → q t x.val = q' t (P.fine x).val)
    (hoff : ∀ Y ∉ neighbourhood A r,
      V true Y = V false Y ∧ ∀ x, g.index x = Y → q true x = q false x)
    (hoff' : ∀ Y ∉ neighbourhood A' r,
      V' true Y = V' false Y ∧ ∀ x, g'.index x = Y → q' true x = q' false x) :
    g.Wzero φ (q true) (V true) - g.Wzero φ (q false) (V false) =
      g'.Wzero φ (q' true) (V' true) - g'.Wzero φ (q' false) (V' false) := by
  rw [Wzero_sub φ _ _ _ _ _ hoff, Wzero_sub φ _ _ _ _ _ hoff',
    ← HistoryMatchedIncrement.image_nbhd m hr,
    Finset.sum_image ((HistoryMatchedIncrement.siteMap_injOn m).mono (nbhd_mono hr))]
  refine Finset.sum_congr rfl fun Y hY => ?_
  have hYs : Y ∈ neighbourhood A s := nbhd_mono hr hY
  have key (t : Bool) : g.noiseChord φ (q t) (V t) Y =
      g'.noiseChord φ (q' t) (V' t) (m.equiv ⟨Y, hYs⟩).val :=
    FineMatch.match_noiseChord (P := P) hg hg' hP hφ ⟨Y, hYs⟩ (q t) (q' t) (V t) (V' t)
      (fun x hx => hq t x (by rw [hx]; exact hY)) (hV t ⟨Y, hYs⟩)
  rw [HistoryMatchedIncrement.siteMap_coe m ⟨Y, hYs⟩, key true, key false]

/-- The changes of the logarithm of the history partition on the two grids, for spins and coarse
spins which change only over the neighbourhoods of radius `r ≤ s/4` of the matched sets. -/
theorem history_increment {D : ConditionalData g d} {D' : ConditionalData g' d} {same : Bool}
    {Ch ch vh : ℝ} (hH : HistoryIncrement D D' same Ch ch vh)
    {A : Finset g.Y} {A' : Finset g'.Y} {s r : ℕ} (m : Match A A' s) (hm : m.sameGrid = same)
    (P : RulePatchMap g.index id g'.index id m) (hP : P.GridOffsets) (hr : 4 * r ≤ s)
    (q : Bool → Config g.X (d + 1)) (q' : Bool → Config g'.X (d + 1))
    (V : Bool → Config g.Y (d + 1)) (V' : Bool → Config g'.Y (d + 1))
    (hdom : ∀ t, (q t, V t) ∈ D.HistoryDomain) (hdom' : ∀ t, (q' t, V' t) ∈ D'.HistoryDomain)
    (hV : ∀ t, m.agree (V t) (V' t))
    (hq : ∀ (t : Bool) (x : {x : g.X // g.index x ∈ neighbourhood A s}),
      g.index x.val ∈ neighbourhood A (3 * s / 4) → q t x.val = q' t (P.fine x).val)
    (hoff : ∀ x, g.index x ∉ neighbourhood A r → q false x = q true x)
    (hoffV : ∀ Y ∉ neighbourhood A r, V false Y = V true Y)
    (hoff' : ∀ x, g'.index x ∉ neighbourhood A' r → q' false x = q' true x)
    (hoffV' : ∀ Y ∉ neighbourhood A' r, V' false Y = V' true Y) :
    |(Real.log (D.Z (q true, V true)) - Real.log (D.Z (q false, V false))) -
        (Real.log (D'.Z (q' true, V' true)) - Real.log (D'.Z (q' false, V' false)))| ≤
      Ch * (neighbourhood A r).card * Real.exp (-ch * D.b - vh * ((s / 2 : ℕ) : ℝ)) := by
  obtain ⟨m', P', hsame, hP', hfine, hobs⟩ := restrict_match m P hP hr
  have hagree (t : Bool) : P'.agree (q t, V t) (q' t, V' t) := by
    constructor
    · intro x
      obtain ⟨hx, h34, he⟩ := hfine x
      rw [he]
      exact hq t ⟨x.val, hx⟩ h34
    · intro y
      obtain ⟨hy, he⟩ := hobs y
      rw [he]
      exact (hV t ⟨y.val, hy⟩).trans (congrArg (V' t) (P.obs_block ⟨y.val, hy⟩).symm)
  exact hH _ _ (s / 2) m' (hsame.trans hm) P' hP' _ (hdom false) _ (hdom true) _ (hdom' false)
    _ (hdom' true) hoff hoffV hoff' hoffV' (hagree false) (hagree true)

/-- The factor of the energy term is at most the required exponential. -/
theorem energy_exp {L s : ℕ} {η rate : ℝ} (hs : 1 ≤ s) (hη : 0 < η) (hηr : η < rate)
    (hrate : rate ≤ 1 / 4) (hLη : 8 ≤ (L : ℝ) * η) :
    Real.exp (-η * ((L * s / 4 : ℕ) : ℝ)) ≤ Real.exp (-4 * rate * s) := by
  refine Real.exp_le_exp.mpr ?_
  have hdiv : L * s ≤ 4 * (L * s / 4) + 3 := by omega
  have hcast : (L : ℝ) * s ≤ 4 * ((L * s / 4 : ℕ) : ℝ) + 3 := by exact_mod_cast hdiv
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have h1 : 4 * rate * (s : ℝ) ≤ s := by nlinarith
  have h2 : 8 * (s : ℝ) ≤ (L : ℝ) * η * s :=
    mul_le_mul_of_nonneg_right hLη (by positivity)
  have h3 : η * ((L : ℝ) * s) ≤ η * (4 * ((L * s / 4 : ℕ) : ℝ) + 3) :=
    mul_le_mul_of_nonneg_left hcast hη.le
  nlinarith

/-- The factor of the history term is at most the required exponential; the prefactor `Ch` is
absorbed by the threshold of the strength. -/
theorem history_exp {s : ℕ} {Ch ch vh rate b : ℝ} (hs : 2 ≤ s) (hCh : 0 < Ch) (hch : 0 < ch)
    (hrate : 0 < rate) (hle : rate ≤ vh / 16) (hb : max 1 (Ch / ch) ≤ b) :
    Ch * Real.exp (-ch * b - vh * ((s / 2 : ℕ) : ℝ)) / b ≤ Real.exp (-4 * rate * s) := by
  have hb1 : 1 ≤ b := le_trans (le_max_left _ _) hb
  have hCb : Ch ≤ ch * b := by
    have := (div_le_iff₀ hch).mp (le_trans (le_max_right _ _) hb)
    linarith
  have h1 : Ch * Real.exp (-ch * b) ≤ 1 := by
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    have := Real.add_one_le_exp (ch * b)
    linarith
  have h2 : Real.exp (-(vh * ((s / 2 : ℕ) : ℝ))) ≤ Real.exp (-4 * rate * s) := by
    refine Real.exp_le_exp.mpr ?_
    have hdiv : s ≤ 4 * (s / 2) := by omega
    have hcast : (s : ℝ) ≤ 4 * ((s / 2 : ℕ) : ℝ) := by exact_mod_cast hdiv
    have h3 : 16 * rate * (s : ℝ) ≤ vh * s :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h4 : vh * (s : ℝ) ≤ vh * (4 * ((s / 2 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left hcast (by linarith)
    nlinarith
  have h5 : Ch * Real.exp (-ch * b - vh * ((s / 2 : ℕ) : ℝ)) ≤ Real.exp (-4 * rate * s) := by
    rw [sub_eq_add_neg, Real.exp_add, ← mul_assoc]
    exact (mul_le_mul h1 h2 (Real.exp_pos _).le zero_le_one).trans_eq (one_mul _)
  exact (div_le_self (mul_nonneg hCh.le (Real.exp_pos _).le) hb1).trans h5

/-- The changed set is nonempty and has at most a constant times `(1+j)² |A|` sites. -/
theorem change_card (hg : g.Legal) {A : Finset g.Y} {A' : Finset g'.Y} {s : ℕ}
    {m : Match A A' s} (P : RulePatchMap g.index id g'.index id m) (i : g.X ↪ Glued P)
    (hi : ∀ t x, i x = Stiff.glue P (.inl (t, x))) (hA : A.Nonempty) (j : ℕ) :
    (gluedChange P j).card =
        (Finset.univ.filter fun x : g.X => g.index x ∈ neighbourhood A (2 * j + 1)).card ∧
      (gluedChange P j).Nonempty ∧
      (neighbourhood A (2 * j + 1)).card ≤ (gluedChange P j).card ∧
      ((gluedChange P j).card : ℝ) ≤ 16 * ((g.L : ℝ) + 1) ^ 2 * (1 + j) ^ 2 * A.card := by
  have himage : gluedChange P j =
      (Finset.univ.filter fun x : g.X => g.index x ∈ neighbourhood A (2 * j + 1)).image i := by
    ext y
    simp [gluedChange, ← hi false]
  have hcard : (gluedChange P j).card =
      (Finset.univ.filter fun x : g.X => g.index x ∈ neighbourhood A (2 * j + 1)).card := by
    rw [himage, Finset.card_image_of_injective _ i.injective]
  have hlow : (neighbourhood A (2 * j + 1)).card ≤ (gluedChange P j).card :=
    hcard ▸ card_le_card_fine g hg _
  have hne : (neighbourhood A (2 * j + 1)).Nonempty := hA.mono (subset_nbhd _ _)
  refine ⟨hcard, Finset.card_pos.mp (lt_of_lt_of_le hne.card_pos hlow), hlow, ?_⟩
  have h1 : (gluedChange P j).card ≤
      A.card * (2 * (2 * j + 1) + 1) ^ 2 * (g.L + 1) ^ 2 :=
    hcard.le.trans ((card_fine_le g hg _).trans
      (Nat.mul_le_mul_right _ (HistoryMatchedIncrement.card_nbhd_le A _)))
  have h2 : (2 * (2 * j + 1) + 1) ^ 2 ≤ 16 * (1 + j) ^ 2 := by
    calc (2 * (2 * j + 1) + 1) ^ 2 ≤ (4 * (1 + j)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = 16 * (1 + j) ^ 2 := by ring
  have h3 : (gluedChange P j).card ≤ 16 * (g.L + 1) ^ 2 * (1 + j) ^ 2 * A.card := by
    refine h1.trans ?_
    calc A.card * (2 * (2 * j + 1) + 1) ^ 2 * (g.L + 1) ^ 2
        ≤ A.card * (16 * (1 + j) ^ 2) * (g.L + 1) ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2)
      _ = 16 * (g.L + 1) ^ 2 * (1 + j) ^ 2 * A.card := by ring
  exact_mod_cast h3

end SigmaModel.MatchedChangeValue

namespace SigmaModel

open MatchedChangeValue

/-- The first half of `MatchedChangeField` (P2:L2829–2841), from the spins of `DiskFieldMatch`
and the energies of `ClusterIncrement`. -/
theorem MatchedChangeValue.proof_of (h₁ : DiskFieldMatch.Stmt) (h₂ : ClusterIncrement.Stmt) :
    MatchedChangeValue.Stmt := by
  intro d hd φ hφ c B a vh hc hB ha hvh trunc
  refine ⟨min (1 / 4) (vh / 16), lt_min (by norm_num) (by positivity),
    fun rate hrate hle η csp hη hηr hcsp => ?_⟩
  have hle4 : rate ≤ 1 / 4 := hle.trans (min_le_left _ _)
  have hlevh : rate ≤ vh / 16 := hle.trans (min_le_right _ _)
  obtain ⟨L₀, hL₀, h⟩ := h₁ d hd φ hφ c B a vh hc hB ha hvh trunc η csp hη hcsp
  refine ⟨L₀, hL₀, fun L hL h8 M M' p Cc ac hM hM' hp hCc hac => ?_⟩
  obtain ⟨τ₀, σ₀, hτ₀, hσ₀, hσ, hfield⟩ := h L hL h8 M M' p Cc ac hM hM' hp hCc hac
  refine ⟨τ₀, σ₀, 16 * ((L : ℝ) + 1) ^ 2 + 2, hτ₀, hσ₀, hσ, by positivity,
    fun tests htests hrad j Ader Ch ch hCh hch => ?_⟩
  refine ⟨max 1 (Ch / ch), le_max_left _ _,
    fun g g' D D' s₀ same hb hs₀ hpair A A' s m hA hs hm P hP i i' hglue fr hfr V V' hMF => ?_⟩
  intro G X
  have hspins := hfield tests htests hrad j Ader Ch ch hCh hch g g' D D' s₀ same hs₀ hpair
    A A' s m hA hs hm P hP i i' hglue fr hfr V V' hMF
  obtain ⟨hgL, hgL', -, hφD, hφD', htD, htD', -, -, hbb, hI, hI', hsame, hcross, hinc, -,
    hhist⟩ := hpair
  have hg : g.Legal := hI.1
  have hg' : g'.Legal := hI'.1
  -- sizes of the margins
  have hLbig : 1000000 < L := lt_of_lt_of_le hL₀ hL
  have hs1 : 1 ≤ s := by omega
  have h16 : 16 ≤ s := by omega
  have h4r : 4 * (2 * j + 1) ≤ s := by omega
  have hrs : 2 * j + 1 ≤ s := by omega
  have hs₀L : s₀ ≤ g.L * s / 4 := by
    have : 1000000 * s ≤ L * s := Nat.mul_le_mul_right s hLbig.le
    rw [hgL]
    omega
  -- the changed set
  obtain ⟨hXcard, hXne, hXlow, hXup⟩ := change_card hg P i hglue.1 hA j
  have hXA : (X.card : ℝ) ≤ (16 * ((L : ℝ) + 1) ^ 2 + 2) * (1 + j) ^ 2 * A.card := by
    refine (hgL ▸ hXup).trans ?_
    gcongr
    linarith
  refine ⟨hXne, hXA, fun z hz => ?_⟩
  obtain ⟨q, q', hq, hag, hoff, hoff'⟩ := hspins z hz
  -- the second difference of the values is that of the cores
  have hval : G true true z - G true false z - G false true z + G false false z =
      (core D' (q' true) (V' true) - core D' (q' false) (V' false)) -
        (core D (q true) (V true) - core D (q false) (V false)) := by
    have e := diskBase_sub D (V false) (V true) _ _ i z (q false) (q true)
      (hq false).1 (hq true).1
    have e' := diskBase_sub D' (V' false) (V' true) _ _ i' z (q' false) (q' true)
      (hq false).2.2.1 (hq true).2.2.1
    rw [← e, ← e']
    simp only [G, gluedPotential, ite_true, Bool.false_eq_true, ite_false]
    ring
  have hτ : 0 < tests.τ := htests.2.2.2.2.1
  have hchart {N R : ℕ} {q : Config (Site R R) N} {a b : ℝ} (h : q ∈ chart a) (hab : a ≤ b) :
      q ∈ chart b := fun e => lt_of_lt_of_le (h e) hab
  have hnear : 2 * j + 1 ≤ 3 * s / 4 := by omega
  -- the noise terms are equal
  have hN := noise_increment hg hg' m P hP hφ hrs q q' V V' (fun t => (hMF.1 t).2.2)
    (fun t x hx => (hag t x (nbhd_mono hnear hx)).2)
    (fun Y hY => ⟨(hMF.2.1 Y fun h => hY (subset_nbhd _ _ h)).symm,
      fun x hx => (hoff x (hx ▸ hY)).2⟩)
    (fun Y hY => ⟨(hMF.2.2 Y fun h => hY (subset_nbhd _ _ h)).symm,
      fun x hx => (hoff' x (hx ▸ hY)).2⟩)
  -- the energies
  have hU := h₂ (d + 1) g g' hg hg' (hgL.trans hgL'.symm) tests.τ η s₀ same D.incoming.U
    D'.incoming.U hτ hη hinc A A' s (2 * j + 1) m hm h16 h4r hs₀L hsame
    (fun h => by
      obtain ⟨h1, h2, h3⟩ := hcross h
      exact ⟨by omega, by omega, h3⟩)
    P hP q q'
    (fun t => ⟨hchart (hq t).2.1 (by linarith), hchart (hq t).2.2.2 (by linarith)⟩)
    (fun x hx => (hoff x hx).2) (fun x hx => (hoff' x hx).2)
    (fun t x hx => (hag t x hx).2)
  -- the histories
  have hZ := history_increment hhist m hm P hP h4r q q' V V'
    (fun t => by
      rw [ConditionalData.HistoryDomain, htD]
      exact ⟨hchart (hq t).2.1 (by linarith), hchart (hMF.1 t).1 (by linarith)⟩)
    (fun t => by
      rw [ConditionalData.HistoryDomain, htD']
      exact ⟨hchart (hq t).2.2.2 (by linarith), hchart (hMF.1 t).2.1 (by linarith)⟩)
    (fun t => (hMF.1 t).2.2) (fun t x hx => (hag t x hx).2)
    (fun x hx => (hoff x hx).2.symm)
    (fun Y hY => hMF.2.1 Y fun h => hY (subset_nbhd _ _ h))
    (fun x hx => (hoff' x hx).2.symm)
    (fun Y hY => hMF.2.2 Y fun h => hY (subset_nbhd _ _ h))
  -- assembly
  set e := Real.exp (-4 * rate * s) with he
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  have hLη : 8 ≤ (L : ℝ) * η :=
    h8.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg _))
  have hUe : |(D.incoming.U (q true) - D.incoming.U (q false)) -
      (D'.incoming.U (q' true) - D'.incoming.U (q' false))| ≤ X.card * e := by
    refine hU.trans ?_
    rw [← hXcard, hgL]
    exact mul_le_mul_of_nonneg_left (energy_exp hs1 hη hηr hle4 hLη) (Nat.cast_nonneg _)
  have hbpos : 0 < D.b := by
    have := le_trans (le_max_left _ _) hb
    linarith
  have hZe : |(Real.log (D.Z (q true, V true)) - Real.log (D.Z (q false, V false))) -
      (Real.log (D'.Z (q' true, V' true)) - Real.log (D'.Z (q' false, V' false)))| / D.b ≤
        X.card * e := by
    refine (div_le_div_of_nonneg_right hZ hbpos.le).trans ?_
    rw [mul_right_comm, mul_div_right_comm]
    rw [mul_comm (X.card : ℝ)]
    exact mul_le_mul (history_exp (by omega) hCh hch hrate hlevh hb)
      (by exact_mod_cast hXlow) (Nat.cast_nonneg _) he0
  have hsplit : G true true z - G true false z - G false true z + G false false z =
      ((Real.log (D.Z (q true, V true)) - Real.log (D.Z (q false, V false))) -
        (Real.log (D'.Z (q' true, V' true)) - Real.log (D'.Z (q' false, V' false)))) / D.b -
      ((D.incoming.U (q true) - D.incoming.U (q false)) -
        (D'.incoming.U (q' true) - D'.incoming.U (q' false))) := by
    rw [hval]
    rw [← hφD] at hN
    have hφ' : D'.φ = D.φ := hφD'.trans hφD.symm
    unfold core
    rw [← hbb, hφ']
    linear_combination -hN
  have hsum : |G true true z - G true false z - G false true z + G false false z| ≤
      2 * (X.card * e) := by
    rw [hsplit]
    refine (abs_sub _ _).trans ?_
    rw [abs_div, abs_of_pos hbpos]
    linarith
  refine hsum.trans ?_
  have hXe : 0 ≤ (X.card : ℝ) * e := mul_nonneg (Nat.cast_nonneg _) he0
  calc 2 * ((X.card : ℝ) * e) ≤ (16 * ((L : ℝ) + 1) ^ 2 + 2) * (X.card * e) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hXe
    _ = (16 * ((L : ℝ) + 1) ^ 2 + 2) * X.card * e := by ring

end SigmaModel
