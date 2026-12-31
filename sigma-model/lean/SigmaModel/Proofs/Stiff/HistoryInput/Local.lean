module

public import SigmaModel.Proofs.Stiff.HistoryInput.Templates
public import SigmaModel.Proofs.Stiff.HistoryInput.Geometry
public import SigmaModel.Proofs.Compact.LocalCentres.Pullback
public import SigmaModel.Defs.Compact.Moves
public import SigmaModel.Defs.Hist.Weights

/-!
# The local terms of the observation energy for `CompactHistoryInput`
(P2:L1809–1815, L2440–2463)

On the chart the observation energy is the incoming energy plus one term for
each fine bond and one for each block. Here are their jets: size, support and
locality.
-/

public section

namespace SigmaModel.CompactHistoryInput

open Compact LiftFlatScore Hist

variable {n : ℕ} {g : Grid}

/-- The ambient coordinates of a state. -/
@[expose] def coords {X Y : Type} (r : State X Y n) : X ⊕ Y → Amb n :=
  fun z => (joinState r z : Amb n)

/-- The directions of a joint jet. -/
@[expose] def dirs {Z : Type*} [DecidableEq Z] {m : ℕ} (I : Fin m → Z) (v : Fin m → Amb n) :
    Fin m → Z → Amb n := fun j => Pi.single (I j) (v j)

theorem norm_coords {X Y : Type} (r : State X Y n) (z : X ⊕ Y) : ‖coords r z‖ = 1 :=
  CompactMinimumTools.norm_unitSpin _

theorem coords_ne {X Y : Type} (r : State X Y n) (z : X ⊕ Y) : coords r z ≠ 0 :=
  CompactMinimumTools.spin_ne_zero _

theorem norm_dirs {Z : Type*} [Fintype Z] [DecidableEq Z] {m : ℕ} (I : Fin m → Z)
    {v : Fin m → Amb n} (hv : ∀ j, ‖v j‖ ≤ 1) (j : Fin m) : ‖dirs I v j‖ ≤ 1 := by
  rw [dirs, Pi.norm_single]; exact hv j

/-! ### Bonds -/

/-- The bond penalty as a function of the cosine. -/
@[expose] noncomputable def bondFn (t : Tests) (c : ℝ) : ℝ := t.ζ * profile t t.δ (1 - c)

theorem bondFn_contDiff (t : Tests) : ContDiff ℝ (↑(⊤ : ℕ∞)) (bondFn t) :=
  contDiff_const.mul ((profile_contDiff t _).comp (contDiff_const.sub contDiff_id))

/-- The two fine spins of a bond. -/
@[expose] noncomputable def bondMap (e : Bond g.fine) :
    (g.X ⊕ g.Y → Amb n) →L[ℝ] Amb n × Amb n :=
  (ContinuousLinearMap.proj (Sum.inl e.1)).prod (ContinuousLinearMap.proj (Sum.inl e.tip))

@[expose] noncomputable def bondTerm (t : Tests) (e : Bond g.fine) :
    (g.X ⊕ g.Y → Amb n) → ℝ := angle (bondFn t) ∘ bondMap e

theorem bondTerm_contDiffAt (t : Tests) (e : Bond g.fine) {w : g.X ⊕ g.Y → Amb n}
    (hw : ∀ z, w z ≠ 0) : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (bondTerm t e) w :=
  (angle_contDiffAt (bondFn_contDiff t) (z := bondMap e w) (hw _) (hw _)).comp w
    (bondMap (n := n) e).contDiff.contDiffAt

private theorem bondTerm_jet (t : Tests) (e : Bond g.fine) (r : State g.X g.Y n) (m : ℕ)
    (h : Fin m → g.X ⊕ g.Y → Amb n) :
    iteratedFDeriv ℝ m (bondTerm t e) (coords r) h =
      iteratedFDeriv ℝ m (angle (bondFn t)) (bondMap e (coords r))
        (fun j => bondMap e (h j)) :=
  angle_linear (w := coords r) (bondFn_contDiff t) (bondMap e)
    (coords_ne r (Sum.inl e.1)) (coords_ne r (Sum.inl e.tip)) m h

theorem bond_bound (t : Tests) (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (g : Grid) (e : Bond g.fine) (r : State g.X g.Y n) (m : ℕ) (I : Fin m → g.X ⊕ g.Y)
      (v : Fin m → Amb n), m ≤ 9 → (∀ j, ‖v j‖ ≤ 1) →
      |iteratedFDeriv ℝ m (bondTerm t e) (coords r) (dirs I v)| ≤ C := by
  obtain ⟨C, hC, h⟩ := angle_jets (bondFn_contDiff t) n
  refine ⟨C, zero_le_one.trans hC, fun g e r m I v hm hv => ?_⟩
  rw [bondTerm_jet]
  have h1 : ‖(bondMap (n := n) e (coords r)).1‖ = 1 := norm_coords r (Sum.inl e.1)
  have h2 : ‖(bondMap (n := n) e (coords r)).2‖ = 1 := norm_coords r (Sum.inl e.tip)
  have hj := h (bondMap e (coords r)) h1 (by rw [h2]; norm_num) h2.le
  refine abs_apply_le hj hm (fun j => bondMap e (dirs I v j)) fun j => ?_
  have ha : ‖dirs I v j (Sum.inl e.1)‖ ≤ 1 :=
    (norm_le_pi_norm (dirs I v j) _).trans (norm_dirs I hv j)
  have hb : ‖dirs I v j (Sum.inl e.tip)‖ ≤ 1 :=
    (norm_le_pi_norm (dirs I v j) _).trans (norm_dirs I hv j)
  exact max_le ha hb

theorem bond_zero (t : Tests) (e : Bond g.fine) (r : State g.X g.Y n) {m : ℕ}
    (I : Fin m → g.X ⊕ g.Y) (v : Fin m → Amb n) {j : Fin m}
    (h1 : I j ≠ Sum.inl e.1) (h2 : I j ≠ Sum.inl e.tip) :
    iteratedFDeriv ℝ m (bondTerm t e) (coords r) (dirs I v) = 0 := by
  rw [bondTerm_jet]
  refine (iteratedFDeriv ℝ m _ _).map_coord_zero j ?_
  exact Prod.ext (Pi.single_eq_of_ne (Ne.symm h1) _) (Pi.single_eq_of_ne (Ne.symm h2) _)

theorem bond_congr (t : Tests) (e : Bond g.fine) {r r' : State g.X g.Y n}
    (h1 : r.1 e.1 = r'.1 e.1) (h2 : r.1 e.tip = r'.1 e.tip) (m : ℕ)
    (d : Fin m → g.X ⊕ g.Y → Amb n) :
    iteratedFDeriv ℝ m (bondTerm t e) (coords r) d =
      iteratedFDeriv ℝ m (bondTerm t e) (coords r') d := by
  have h : bondMap e (coords r) = bondMap e (coords r') :=
    Prod.ext (congrArg Subtype.val h1) (congrArg Subtype.val h2)
  rw [bondTerm_jet, bondTerm_jet, h]

/-! ### Blocks -/

/-- The observation cost of one block as a function of the cosine. -/
@[expose] noncomputable def blockFn (t : Tests) (c : ℝ) : ℝ :=
  (1 - c) + t.ζ * profile t (t.h * t.δ) (1 - c)

theorem blockFn_contDiff (t : Tests) : ContDiff ℝ (↑(⊤ : ℕ∞)) (blockFn t) :=
  (contDiff_const.sub contDiff_id).add
    (contDiff_const.mul ((profile_contDiff t _).comp (contDiff_const.sub contDiff_id)))

@[expose] noncomputable def blockTerm (φ : ℝ → ℝ) (t : Tests) (Y : g.Y) :
    (g.X ⊕ g.Y → Amb n) → ℝ :=
  angle (blockFn t) ∘ meanMap (Sum.inr Y) Sum.inl (g.Q φ Y)

/-- At a state the mean map reads the observation and the block mean. -/
theorem meanMap_coords (φ : ℝ → ℝ) (Y : g.Y) (r : State g.X g.Y n) :
    meanMap (Sum.inr Y) Sum.inl (g.Q φ Y) (coords r) = ((r.2 Y : Amb n), g.mean φ r.1 Y) := by
  refine Prod.ext rfl (Finset.sum_congr rfl fun x _ => ?_)
  exact congrArg (g.Q φ Y x • ·) (CompactMinimumTools.hat_coe (r.1 x))

theorem coords_mem (φ : ℝ → ℝ) (Y : g.Y) (r : State g.X g.Y n) (hm : g.mean φ r.1 Y ≠ 0) :
    coords r ∈ meanDomain (Sum.inr Y) Sum.inl (g.Q φ Y) := by
  refine ⟨⟨coords_ne r _, fun x _ => coords_ne r _⟩, ?_⟩
  rw [meanMap_coords]; exact hm

theorem blockTerm_contDiffAt (φ : ℝ → ℝ) (t : Tests) (Y : g.Y) (r : State g.X g.Y n)
    (hm : g.mean φ r.1 Y ≠ 0) :
    ContDiffAt ℝ (↑(⊤ : ℕ∞)) (blockTerm φ t Y) (coords r) :=
  (block_contDiffOn (Sum.inr Y) Sum.inl (g.Q φ Y) (blockFn_contDiff t)).contDiffAt
    ((isOpen_meanDomain _ _ _).mem_nhds (coords_mem φ Y r hm))

theorem block_bound (t : Tests) (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (g : Grid), g.Legal → 10 ≤ g.L → ∀ φ, IsBump φ → ∀ (Y : g.Y) (r : State g.X g.Y n),
      1 / 2 < ‖g.mean φ r.1 Y‖ → ∀ (m : ℕ) (I : Fin m → g.X ⊕ g.Y)
      (v : Fin m → Amb n), m ≤ 9 → (∀ j, ‖v j‖ ≤ 1) →
      |iteratedFDeriv ℝ m (blockTerm φ t Y) (coords r) (dirs I v)| ≤ C := by
  obtain ⟨A, hA, hmean⟩ := meanMap_jets n
  obtain ⟨B, hB, hangle⟩ := angle_jets (blockFn_contDiff t) n
  refine ⟨(Nat.factorial 9 : ℕ) * B * (max 1 A) ^ 9, ?_, ?_⟩
  · have : 0 ≤ B := zero_le_one.trans hB
    positivity
  intro g hg hL φ hφ Y r hr m I v hm hv
  have hs := CompactMargins.Q_sum g hg hL hφ Y
  have hmean' := hmean (Sum.inr Y) Sum.inl (g.Q φ Y)
    (fun x => CompactMargins.Q_nonneg g hφ Y x) hs (coords r) (norm_coords r)
  have hle : ‖g.mean φ r.1 Y‖ ≤ 1 := by
    have h := CompactMargins.mean_sub_le hg hL hφ r.1 Y 0 (u := 1) fun x _ => by
      rw [sub_zero]; exact (CompactMinimumTools.norm_unitSpin (r.1 x)).le
    rwa [sub_zero] at h
  have hjet := hmean'.comp (g := angle (blockFn t)) (B := B) (by
    rw [meanMap_coords]
    exact hangle _ (CompactMinimumTools.norm_unitSpin (r.2 Y)) hr.le hle)
  exact abs_apply_le hjet hm _ fun j => norm_dirs I hv j

theorem block_jet_zero (φ : ℝ → ℝ) (t : Tests) (Y : g.Y) (r : State g.X g.Y n)
    (hm : g.mean φ r.1 Y ≠ 0) {m : ℕ} (I : Fin m → g.X ⊕ g.Y) (v : Fin m → Amb n)
    {j : Fin m} (hj : Sum.elim g.index id (I j) ≠ Y) :
    iteratedFDeriv ℝ m (blockTerm φ t Y) (coords r) (dirs I v) = 0 := by
  refine block_eq_zero (Sum.inr Y) Sum.inl (g.Q φ Y) (blockFn_contDiff t)
    (coords_mem φ Y r hm) I v (j := j) ?_
  rintro (h | ⟨x, hx, h⟩)
  · rw [h] at hj; exact hj rfl
  · rw [← h] at hj
    exact hj (by_contra fun hne => hx (CompactMargins.Q_zero_of_outside g φ Y x hne))

theorem block_jet_congr (φ : ℝ → ℝ) (t : Tests) (Y : g.Y) {r r' : State g.X g.Y n}
    (hm : g.mean φ r.1 Y ≠ 0) (hm' : g.mean φ r'.1 Y ≠ 0)
    (h : ∀ z, Sum.elim g.index id z = Y → joinState r z = joinState r' z) (m : ℕ)
    (d : Fin m → g.X ⊕ g.Y → Amb n) :
    iteratedFDeriv ℝ m (blockTerm φ t Y) (coords r) d =
      iteratedFDeriv ℝ m (blockTerm φ t Y) (coords r') d := by
  refine block_congr (Sum.inr Y) Sum.inl (g.Q φ Y) (blockFn_contDiff t)
    (coords_mem φ Y r hm) (coords_mem φ Y r' hm') (fun k hk => ?_) m d
  refine congrArg Subtype.val (h k ?_)
  rcases hk with rfl | ⟨x, hx, rfl⟩
  · rfl
  · exact by_contra fun hne => hx (CompactMargins.Q_zero_of_outside g φ Y x hne)

/-! ### The split of the energy -/

/-- The bond term at a state. -/
theorem bondTerm_value (t : Tests) (e : Bond g.fine) (w : g.X ⊕ g.Y → Amb n)
    (hw : ∀ z, w z ≠ 0) (q : Config g.X n) (hq : ∀ x, (q x : Amb n) = hat (w (Sum.inl x))) :
    bondTerm t e w = t.ζ * t.B t.δ (chord q e) := by
  change t.ζ * profile t t.δ
    (1 - inner ℝ (hat (w (Sum.inl e.1))) (hat (w (Sum.inl e.tip)))) = _
  rw [B_eq_profile, chord, hq, hq,
    half_sq_chord (CompactMinimumTools.hat_norm (hw _)) (CompactMinimumTools.hat_norm (hw _))]

/-- The block term at a state. -/
theorem blockTerm_value (φ : ℝ → ℝ) (t : Tests) (Y : g.Y) (w : g.X ⊕ g.Y → Amb n)
    (hw : ∀ z, w z ≠ 0) (q : Config g.X n) (V : Config g.Y n)
    (hq : ∀ x, (q x : Amb n) = hat (w (Sum.inl x))) (hV : (V Y : Amb n) = hat (w (Sum.inr Y)))
    (hm : g.mean φ q Y ≠ 0) :
    blockTerm φ t Y w =
      g.noiseChord φ q V Y ^ 2 / 2 + t.ζ * t.B (t.h * t.δ) (g.noiseChord φ q V Y) := by
  have hmean : ∑ x, g.Q φ Y x • hat (w (Sum.inl x)) = g.mean φ q Y :=
    Finset.sum_congr rfl fun x _ => by rw [hq]
  have hc : g.noiseChord φ q V Y ^ 2 / 2 =
      1 - inner ℝ (hat (w (Sum.inr Y))) (hat (g.mean φ q Y)) := by
    rw [Grid.noiseChord, hV]
    exact half_sq_chord (CompactMinimumTools.hat_norm (hw _)) (CompactMinimumTools.hat_norm hm)
  change blockFn t (inner ℝ (hat (w (Sum.inr Y)))
    (hat (∑ x, g.Q φ Y x • hat (w (Sum.inl x))))) = _
  rw [hmean, B_eq_profile, hc, blockFn]

/-- The observation energy in ambient coordinates on its chart. -/
theorem energy_split (φ : ℝ → ℝ) (t : Tests) (U : Config g.X n → ℝ)
    (E : State g.X g.Y n → ℝ)
    (hE : ∀ r : State g.X g.Y n, r.1 ∈ chart t.τ → E r = g.Aincoming φ t U r)
    (hmean : ∀ q : Config g.X n, q ∈ chart t.τ → ∀ Y, g.mean φ q Y ≠ 0)
    (w : g.X ⊕ g.Y → Amb n)
    (hw : w ∈ ambientChart (splitState ⁻¹' {r : State g.X g.Y n | r.1 ∈ chart t.τ})) :
    normalizedExtension (E ∘ splitState) w =
      normalizedExtension U (fun x => w (Sum.inl x)) + ∑ e : Bond g.fine, bondTerm t e w +
        ∑ Y : g.Y, blockTerm φ t Y w := by
  obtain ⟨hne, hc⟩ := hw
  let q : Config g.X n := fun x => unitSpin (w (Sum.inl x)) (hne _)
  let V : Config g.Y n := fun Y => unitSpin (w (Sum.inr Y)) (hne _)
  have hq : q ∈ chart t.τ := hc
  rw [CompactMinimumTools.normalizedExtension_apply _ w hne,
    CompactMinimumTools.normalizedExtension_apply U (fun x => w (Sum.inl x)) fun x => hne _]
  change E (q, V) = U q + _ + _
  rw [hE (q, V) hq, Grid.Aincoming,
    Finset.sum_congr rfl fun e _ => bondTerm_value t e w hne q fun _ => rfl,
    Finset.sum_congr rfl fun Y _ =>
      blockTerm_value φ t Y w hne q V (fun _ => rfl) rfl (hmean q hq Y),
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  change U q + t.V q + g.Wzero φ q V + g.Nzero φ t q V = U q + t.V q +
    (g.Wzero φ q V + g.Nzero φ t q V)
  ring

end SigmaModel.CompactHistoryInput
