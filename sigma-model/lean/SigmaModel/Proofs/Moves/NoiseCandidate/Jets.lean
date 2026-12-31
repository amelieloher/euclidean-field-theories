module

public import SigmaModel.Proofs.Moves.NoiseCandidate.Rule
public import SigmaModel.Proofs.Moves.InitialSelectors.MixtureSitewise

/-!
# CompactNoiseCandidate: derivative bounds of the maps and of the weight (P2:L1722)

Each component of the map, and the weight, is one smooth function of at most `(L+1)²` fine
spins, their weights in the block mean, and one observation. So their jets are bounded uniformly
in the grid.
-/

public section

open MeasureTheory SigmaModel.Compact Set

namespace SigmaModel.CompactNoiseCandidate

open SigmaModel.MovesMixture

variable {n : ℕ}

/-! ### The block mean on a fixed number of coordinates -/

theorem exists_block_coords {φ : ℝ → ℝ} (hφ : IsBump φ) {g : Grid} (hg : g.Legal)
    (hL : 10 ≤ g.L) (Z : g.Y) :
    ∃ (e : Fin ((g.L + 1) ^ 2) → g.X) (c : Fin ((g.L + 1) ^ 2) → ℝ),
      (∀ i, c i ∈ Icc (0 : ℝ) 1) ∧
      ∀ f : g.X → Amb n, ∑ i, c i • f (e i) = ∑ x, g.Q φ Z x • f x := by
  classical
  have hcard : Fintype.card {x // x ∈ g.block Z} ≤ Fintype.card (Fin ((g.L + 1) ^ 2)) := by
    rw [Fintype.card_coe, Fintype.card_fin]
    exact CompactMargins.block_card g hg Z
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hcard
  refine ⟨Function.extend emb Subtype.val (fun _ => (0 : g.X)),
    Function.extend emb (fun x => g.Q φ Z x.val) 0, fun i => ?_, fun f => ?_⟩
  · by_cases h : ∃ x, emb x = i
    · obtain ⟨x, rfl⟩ := h
      rw [emb.injective.extend_apply]
      refine ⟨CompactMargins.Q_nonneg g hφ _ _, ?_⟩
      rw [← CompactMargins.Q_sum g hg hL hφ Z]
      exact Finset.single_le_sum (fun y _ => CompactMargins.Q_nonneg g hφ Z y)
        (Finset.mem_univ _)
    · rw [Function.extend_apply' _ _ _ h]
      exact ⟨le_rfl, zero_le_one⟩
  · have h1 : ∑ x, g.Q φ Z x • f x = ∑ x ∈ g.block Z, g.Q φ Z x • f x := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_).symm
      have h : g.index x ≠ Z := fun h => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      rw [CompactMargins.Q_zero_of_outside g φ Z x h, zero_smul]
    rw [h1, ← Finset.sum_coe_sort (g.block Z) fun x => g.Q φ Z x • f x]
    symm
    refine Fintype.sum_of_injective emb emb.injective _ _ (fun i hi => ?_) fun x => ?_
    · rw [Function.extend_apply' _ _ _ hi, Pi.zero_apply, zero_smul]
    · rw [emb.injective.extend_apply, emb.injective.extend_apply]

theorem norm_mean_le {φ : ℝ → ℝ} (hφ : IsBump φ) {g : Grid} (hg : g.Legal) (hL : 10 ≤ g.L)
    (q : Config g.X n) (Z : g.Y) : ‖g.mean φ q Z‖ ≤ 1 := by
  have h := CompactMargins.mean_sub_le hg hL hφ q Z 0 (u := 1) fun x _ => by
    rw [sub_zero, norm_eq_of_mem_sphere]
  rwa [sub_zero] at h

/-! ### The local functions -/

/-- The variables: the weights and the time, then the fine spins and the observation. -/
abbrev LocalVar (N n : ℕ) := ((Fin N → ℝ) × ℝ) × ((Fin N → Amb n) × Amb n)

/-- The mean read from the fine coordinates. -/
noncomputable def localMean {N : ℕ} (x : LocalVar N n) : Amb n :=
  ∑ i, x.1.1 i • hat (x.2.1 i)

/-- One component of the map. -/
noncomputable def localMap {N : ℕ} (x : LocalVar N n) : Amb n :=
  flowForm x.1.2 (localMean x) (hat x.2.2)

/-- The weight. -/
noncomputable def localWeight {N : ℕ} (δ ν : ℝ) (x : LocalVar N n) : ℝ :=
  weightForm δ ν (localMean x) (hat x.2.2)

/-- All spins are nonzero. -/
def localDomain (N n : ℕ) : Set (LocalVar N n) := {x | (∀ i, x.2.1 i ≠ 0) ∧ x.2.2 ≠ 0}

/-- Weights in `[0,1]`, times up to `t₀`, unit spins. -/
def localCompact (N n : ℕ) : Set (LocalVar N n) :=
  ((univ.pi fun _ => Icc (0 : ℝ) 1) ×ˢ Icc (-t₀) t₀) ×ˢ
    ((univ.pi fun _ => Metric.sphere (0 : Amb n) 1) ×ˢ Metric.sphere (0 : Amb n) 1)

theorem isOpen_localDomain (N : ℕ) : IsOpen (localDomain N n) := by
  have h1 : IsOpen (⋂ i : Fin N, {x : LocalVar N n | x.2.1 i ≠ 0}) :=
    isOpen_iInter_of_finite fun i => isOpen_ne_fun
      ((continuous_apply i).comp (continuous_fst.comp continuous_snd)) continuous_const
  have h2 : IsOpen {x : LocalVar N n | x.2.2 ≠ 0} :=
    isOpen_ne_fun (continuous_snd.comp continuous_snd) continuous_const
  have he : localDomain N n = (⋂ i : Fin N, {x | x.2.1 i ≠ 0}) ∩ {x | x.2.2 ≠ 0} := by
    ext x
    simp [localDomain]
  rw [he]
  exact h1.inter h2

theorem isCompact_localCompact (N : ℕ) : IsCompact (localCompact N n) :=
  ((isCompact_univ_pi fun _ => isCompact_Icc).prod isCompact_Icc).prod
    ((isCompact_univ_pi fun _ => isCompact_sphere _ _).prod (isCompact_sphere _ _))

theorem localCompact_subset (N : ℕ) : localCompact N n ⊆ localDomain N n := by
  intro x hx
  have hne : ∀ v : Amb n, v ∈ Metric.sphere (0 : Amb n) 1 → v ≠ 0 := fun v hv =>
    spin_ne ⟨v, hv⟩
  exact ⟨fun i => hne _ (hx.2.1 i (mem_univ _)), hne _ hx.2.2⟩

theorem contDiffAt_localMean {N : ℕ} {x : LocalVar N n} (hx : x ∈ localDomain N n) :
    ContDiffAt ℝ (⊤ : ℕ∞) (localMean : LocalVar N n → Amb n) x := by
  refine ContDiffAt.sum fun i _ => ?_
  have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : LocalVar N n => y.1.1 i) x :=
    ((contDiff_apply ℝ ℝ i).comp (contDiff_fst.comp contDiff_fst)).contDiffAt
  have h2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : LocalVar N n => hat (y.2.1 i)) x :=
    ContDiffAt.comp (g := (hat : Amb n → Amb n)) (f := fun y : LocalVar N n => y.2.1 i) x
      (contDiffAt_hat (hx.1 i))
      ((contDiff_apply ℝ (Amb n) i).comp (contDiff_fst.comp contDiff_snd)).contDiffAt
  exact h1.smul h2

theorem contDiffAt_localObs {N : ℕ} {x : LocalVar N n} (hx : x ∈ localDomain N n) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun y : LocalVar N n => hat y.2.2) x :=
  ContDiffAt.comp (g := (hat : Amb n → Amb n)) (f := fun y : LocalVar N n => y.2.2) x
    (contDiffAt_hat hx.2) (contDiff_snd.comp contDiff_snd).contDiffAt

theorem contDiffOn_localMap (N : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (localMap : LocalVar N n → Amb n) (localDomain N n) := by
  intro x hx
  apply ContDiffAt.contDiffWithinAt
  have hη : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : LocalVar N n => y.1.2) x :=
    (contDiff_snd.comp contDiff_fst).contDiffAt
  have h : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun y : LocalVar N n => ((y.1.2, localMean y), hat y.2.2)) x :=
    (hη.prodMk (contDiffAt_localMean hx)).prodMk (contDiffAt_localObs hx)
  have hmem : ((x.1.2, localMean x), hat x.2.2) ∈ flowDomain n :=
    mem_flowDomain _ _ ⟨hat x.2.2, mem_sphere_zero_iff_norm.mpr (norm_hat hx.2)⟩
  exact ContDiffAt.comp (f := fun y : LocalVar N n => ((y.1.2, localMean y), hat y.2.2)) x
    (contDiffOn_flowForm.contDiffAt (isOpen_flowDomain.mem_nhds hmem)) h

theorem contDiffOn_localWeight (N : ℕ) (δ ν : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (localWeight δ ν : LocalVar N n → ℝ) (localDomain N n) := by
  intro x hx
  apply ContDiffAt.contDiffWithinAt
  exact ContDiffAt.comp (f := fun y : LocalVar N n => (localMean y, hat y.2.2)) x
    (contDiff_weightForm δ ν).contDiffAt
    ((contDiffAt_localMean hx).prodMk (contDiffAt_localObs hx))

/-! ### Jets of a local function of the two fields -/

/-- The coordinates read by one component. -/
noncomputable def readMap {Z : Type*} [Fintype Z] {N : ℕ} (s : Fin N → Z) (w : Z) :
    (Z → Amb n) →L[ℝ] (Fin N → Amb n) × Amb n :=
  (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (R := ℝ) (s i)).prod
    (ContinuousLinearMap.proj (R := ℝ) w)

theorem norm_readMap_le {Z : Type*} [Fintype Z] {N : ℕ} (s : Fin N → Z) (w : Z) :
    ‖(readMap s w : (Z → Amb n) →L[ℝ] (Fin N → Amb n) × Amb n)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul]
  change max ‖fun i => v (s i)‖ ‖v w‖ ≤ ‖v‖
  exact max_le ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_le_pi_norm v _)
    (norm_le_pi_norm v w)

theorem exists_local_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}
    {ψ : LocalVar N n → E} (hψ : ContDiffOn ℝ (⊤ : ℕ∞) ψ (localDomain N n)) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Z : Type*) [Fintype Z] (s : Fin N → Z) (w : Z) (c : Fin N → ℝ) (η : ℝ),
      (∀ i, c i ∈ Icc (0 : ℝ) 1) → |η| ≤ t₀ → ∀ f : Config Z n → E,
      (∀ v ∈ ambientChart (Set.univ : Set (Config Z n)),
        normalizedExtension f v = ψ ((c, η), (fun i => v (s i), v w))) →
      smoothBound f m C := by
  obtain ⟨C, hC, h⟩ := smoothBound_of_local (isOpen_localDomain N) hψ
    (isCompact_localCompact N) (localCompact_subset N) m
  refine ⟨C, hC, fun Z _ s w c η hc hη f hf => ?_⟩
  refine h Z n (readMap s w) (norm_readMap_le s w) (c, η) f (fun q => ?_) fun v hv => ?_
  · exact ⟨⟨fun i _ => hc i, abs_le.mp hη⟩, fun i _ => (q (s i)).2, (q w).2⟩
  · refine ⟨?_, hf v hv⟩
    obtain ⟨h0, -⟩ := hv
    exact ⟨fun i => h0 (s i), h0 w⟩

theorem normalizedExtension_eq {Z E : Type*} [Zero E] (f : Config Z n → E) {v : Z → Amb n}
    (h : ∀ z, v z ≠ 0) : normalizedExtension f v = f fun z => unitSpin (v z) (h z) := by
  rw [normalizedExtension, dite_eq_left h]

theorem unitSpin_coe (u : Amb n) (hu : u ≠ 0) : (unitSpin u hu : Amb n) = hat u := rfl

variable (hn : 3 ≤ n)

include hn in
/-- Every component of the flow, read on the normalised extension. -/
theorem exists_component {φ : ℝ → ℝ} (hφ : IsBump φ) {g : Grid} (hg : g.Legal) (hL : 10 ≤ g.L)
    (Y : g.Y) {η : ℝ} (hη : |η| ≤ t₀) (w : g.X ⊕ g.Y) :
    ∃ (s : Fin ((g.L + 1) ^ 2) → g.X ⊕ g.Y) (c : Fin ((g.L + 1) ^ 2) → ℝ) (η' : ℝ),
      (∀ i, c i ∈ Icc (0 : ℝ) 1) ∧ |η'| ≤ t₀ ∧
      ∀ v ∈ ambientChart (Set.univ : Set (Config (g.X ⊕ g.Y) n)),
        normalizedExtension (fun r => (stateMap (tri hn g φ Y η) r w : Amb n)) v =
          localMap ((c, η'), (fun i => v (s i), v w)) := by
  cases w with
  | inl x =>
    refine ⟨fun _ => .inl x, 0, 0, fun _ => ⟨le_rfl, zero_le_one⟩, ?_, fun v hv => ?_⟩
    · rw [abs_zero]
      exact t₀_pos.le
    obtain ⟨h0, -⟩ := hv
    rw [normalizedExtension_eq _ h0]
    have h : flowForm 0 (localMean (((0 : Fin ((g.L + 1) ^ 2) → ℝ), (0 : ℝ)),
        (fun _ => v (.inl x), v (.inl x)))) (hat (v (.inl x))) = hat (v (.inl x)) :=
      flowForm_of_time_zero (zero_mul _) _
    exact h.symm
  | inr Z =>
    obtain ⟨e, c, hc, hs⟩ := exists_block_coords (n := n) hφ hg hL Z
    refine ⟨fun i => .inl (e i), c, timeAt g Y η Z, hc, ?_, fun v hv => ?_⟩
    · unfold timeAt
      split_ifs
      · exact hη
      · rw [abs_zero]
        exact t₀_pos.le
    obtain ⟨h0, -⟩ := hv
    rw [normalizedExtension_eq _ h0]
    change (spinMap hn (timeAt g Y η Z)
      (g.mean φ (fun x => unitSpin (v (.inl x)) (h0 (.inl x))) Z)
      (unitSpin (v (.inr Z)) (h0 (.inr Z))) : Amb n) = _
    rw [spinMap_coe]
    have hm : g.mean φ (fun x => unitSpin (v (.inl x)) (h0 (.inl x))) Z =
        ∑ i, c i • hat (v (.inl (e i))) :=
      (hs fun x => hat (v (.inl x))).symm
    rw [hm]
    rfl

include hn in
theorem exists_jets {φ : ℝ → ℝ} (hφ : IsBump φ) {L : ℕ} (hL : 10 ≤ L) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : Grid), g.Legal → g.L = L → ∀ (Y : g.Y) (η : ℝ), |η| ≤ t₀ →
      smoothBound (fun r x => (stateMap (tri hn g φ Y η) r x : Amb n)) m C := by
  obtain ⟨C, hC, h⟩ := exists_local_bound (n := n)
    (contDiffOn_localMap ((L + 1) ^ 2)) m
  refine ⟨C, hC, fun g hg hgL Y η hη => smoothBound_pi hC fun w => ?_⟩
  subst hgL
  obtain ⟨s, c, η', hc, hη', he⟩ := exists_component hn hφ hg hL Y hη w
  exact h (g.X ⊕ g.Y) s w c η' hc hη' _ he

theorem exists_weight_jets {φ : ℝ → ℝ} (hφ : IsBump φ) {L : ℕ} (hL : 10 ≤ L) (δ ν : ℝ)
    (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : Grid), g.Legal → g.L = L → ∀ Y : g.Y,
      smoothBound (fun r : Config (g.X ⊕ g.Y) n => weight g φ δ ν Y (splitState r)) m C := by
  obtain ⟨C, hC, h⟩ := exists_local_bound (n := n)
    (contDiffOn_localWeight ((L + 1) ^ 2) δ ν) m
  refine ⟨C, hC, fun g hg hgL Y => ?_⟩
  subst hgL
  obtain ⟨e, c, hc, hs⟩ := exists_block_coords (n := n) hφ hg hL Y
  refine h (g.X ⊕ g.Y) (fun i => .inl (e i)) (.inr Y) c 0 hc
    (by rw [abs_zero]; exact t₀_pos.le) _ fun v hv => ?_
  obtain ⟨h0, -⟩ := hv
  rw [normalizedExtension_eq _ h0]
  have hm : g.mean φ (fun x => unitSpin (v (.inl x)) (h0 (.inl x))) Y =
      ∑ i, c i • hat (v (.inl (e i))) :=
    (hs fun x => hat (v (.inl x))).symm
  change weightForm δ ν (g.mean φ (fun x => unitSpin (v (.inl x)) (h0 (.inl x))) Y)
    (hat (v (.inr Y))) = _
  rw [hm]
  rfl

end SigmaModel.CompactNoiseCandidate
