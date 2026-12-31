module

public import SigmaModel.Proofs.Ends.ObservedReplacement.Cutoffs
public import SigmaModel.Proofs.Ends.ObservedReplacement.Map
public import SigmaModel.Proofs.Ends.ObservedReplacement.Jacobian
public import SigmaModel.Proofs.Moves.InitialSelectors.MixtureSmooth
public import SigmaModel.Proofs.Compact.Margins.Grid

/-!
# Jet bounds and area Jacobians of `CompactObservedReplacement` (P2:L1710, L1722)

Every component of the map, of its inverse and of the observation weight is one fixed smooth
function of the spins of one block, with parameters in a compact set. So the jet bounds depend
only on the number of sites of a block, not on the grid.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact Set SigmaModel.MovesMixture

namespace SigmaModel.CompactObservedReplacement

noncomputable section

/-- The weights of an average over `K` points. -/
def simplex (K : ℕ) : Set (Fin K → ℝ) := {lam | (∀ i, 0 ≤ lam i) ∧ ∑ i, lam i = 1}

theorem isCompact_simplex (K : ℕ) : IsCompact (simplex K) := by
  have h : simplex K ⊆ univ.pi fun _ => Icc (0 : ℝ) 1 := fun lam h i _ =>
    ⟨h.1 i, h.2 ▸ Finset.single_le_sum (fun j _ => h.1 j) (Finset.mem_univ i)⟩
  refine (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset ?_ h
  have he : simplex K = (⋂ i, {lam | 0 ≤ lam i}) ∩ {lam | ∑ i, lam i = 1} := by
    ext lam
    simp [simplex]
  rw [he]
  exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)

/-- The mean of one block, read on a fixed number of sites. -/
structure BlockParam (g : Grid) (φ : ℝ → ℝ) (Y : g.Y) (K : ℕ) where
  site : Fin K → g.X
  lam : Fin K → ℝ
  mem : lam ∈ simplex K
  mean : ∀ q : Config g.X 3, g.mean φ q Y = ∑ i, lam i • (q (site i) : E)

theorem nonempty_blockParam {g : Grid} (hg : g.Legal) (hL : 10 ≤ g.L) {φ : ℝ → ℝ}
    (hφ : IsBump φ) (Y : g.Y) {K : ℕ} (hK : (g.L + 1) ^ 2 ≤ K) :
    Nonempty (BlockParam g φ Y K) := by
  classical
  have hsum := CompactMargins.Q_sum g hg hL hφ Y
  have hne : (g.block Y).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    have h0 : ∑ x, g.Q φ Y x = 0 := Finset.sum_eq_zero fun x _ => by
      refine CompactMargins.Q_zero_of_outside g φ Y x fun hx => ?_
      have : x ∈ g.block Y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
      rw [h] at this
      simp at this
    rw [h0] at hsum
    exact zero_ne_one hsum
  obtain ⟨x0, _⟩ := hne
  have hcard : Fintype.card (g.block Y) ≤ Fintype.card (Fin K) := by
    rw [Fintype.card_coe, Fintype.card_fin]
    exact (CompactMargins.block_card g hg Y).trans hK
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le hcard
  let site : Fin K → g.X := Function.extend j (fun x => x.val) fun _ => x0
  let lam : Fin K → ℝ := Function.extend j (fun x => g.Q φ Y x.val) fun _ => 0
  have hsite : ∀ x, site (j x) = x.val := fun x => j.injective.extend_apply _ _ x
  have hlam : ∀ x, lam (j x) = g.Q φ Y x.val := fun x => j.injective.extend_apply _ _ x
  have key : ∀ (M : Type) [AddCommMonoid M] [Module ℝ M] (v : g.X → M),
      ∑ i, lam i • v (site i) = ∑ x, g.Q φ Y x • v x := by
    intro M _ _ v
    have h1 : ∑ x, g.Q φ Y x • v x = ∑ x : g.block Y, g.Q φ Y x.val • v x.val := by
      rw [Finset.sum_coe_sort (g.block Y) fun x => g.Q φ Y x • v x]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
      rw [CompactMargins.Q_zero_of_outside g φ Y x fun h =>
        hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩), zero_smul]
    rw [h1]
    symm
    refine Fintype.sum_of_injective j j.injective _ _ (fun i hi => ?_) fun x => by
      rw [hlam, hsite]
    have : lam i = 0 := Function.extend_apply' _ _ _ fun h => hi h
    rw [this, zero_smul]
  refine ⟨⟨site, lam, ⟨fun i => ?_, ?_⟩, fun q => ?_⟩⟩
  · by_cases h : ∃ x, j x = i
    · obtain ⟨x, rfl⟩ := h
      rw [hlam]
      exact CompactMargins.Q_nonneg g hφ Y _
    · rw [show lam i = 0 from Function.extend_apply' _ _ _ h]
  · have h := key ℝ fun _ => 1
    simp only [smul_eq_mul, mul_one] at h
    rw [h, hsum]
  · exact (key E fun x => (q x : E)).symm

/-! ### The universal functions -/

/-- Parameters of one block: weights, site rotations, the observation rotation and its
inverse. -/
abbrev Par (K : ℕ) := (Fin K → ℝ) × (Fin K → E →L[ℝ] E) × (E →L[ℝ] E) × (E →L[ℝ] E)

/-- The spins of one block and one observation. -/
abbrev Spins (K : ℕ) := (Fin K → E) × E

variable {K : ℕ}

def mean0 (z : Par K × Spins K) : E := ∑ i, z.1.1 i • hat (z.2.1 i)

def mean1 (z : Par K × Spins K) : E := ∑ i, z.1.1 i • z.1.2.1 i (hat (z.2.1 i))

def mapF (z : Par K × Spins K) : E :=
  transport.T (z.1.2.2.1 (mean0 z), mean1 z) (z.1.2.2.1 (hat z.2.2))

def invF (z : Par K × Spins K) : E :=
  z.1.2.2.2 (transport.T (mean0 z, z.1.2.2.1 (mean1 z)) (hat z.2.2))

def weightF (z : Par K × Spins K) : ℝ := phiOp (mean0 z) (mean1 z) z.1.2.2.1

/-- All arguments are nonzero. -/
def good (K : ℕ) : Set (Par K × Spins K) := {z | (∀ i, z.2.1 i ≠ 0) ∧ z.2.2 ≠ 0}

/-- The parameters which occur. -/
def parMap (w : (Fin K → ℝ) × (Fin K → G) × G) : Par K :=
  (w.1, fun i => op (w.2.1 i), op w.2.2, op w.2.2⁻¹)

def compactSet (K : ℕ) : Set (Par K × Spins K) :=
  (parMap '' (simplex K ×ˢ (univ : Set ((Fin K → G) × G)))) ×ˢ
    ((univ.pi fun _ => Metric.sphere (0 : E) 1) ×ˢ Metric.sphere (0 : E) 1)

theorem isOpen_good : IsOpen (good K) := by
  have h : good K = (⋂ i, {z : Par K × Spins K | z.2.1 i ≠ 0}) ∩ {z | z.2.2 ≠ 0} := by
    ext z
    simp [good]
  rw [h]
  refine (isOpen_iInter_of_finite fun i => ?_).inter ?_
  · exact isOpen_ne_fun ((continuous_apply i).comp (continuous_fst.comp continuous_snd))
      continuous_const
  · exact isOpen_ne_fun (continuous_snd.comp continuous_snd) continuous_const

theorem isCompact_compactSet : IsCompact (compactSet K) := by
  have h : Continuous (parMap : (Fin K → ℝ) × (Fin K → G) × G → Par K) := by
    unfold parMap
    refine continuous_fst.prodMk (Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_))
    · exact continuous_pi fun i => continuous_op.comp
        ((continuous_apply i).comp (continuous_fst.comp continuous_snd))
    · exact continuous_op.comp (continuous_snd.comp continuous_snd)
    · exact continuous_op.comp (continuous_snd.comp continuous_snd).inv
  exact (((isCompact_simplex K).prod isCompact_univ).image h).prod
    ((isCompact_univ_pi fun _ => isCompact_sphere _ _).prod (isCompact_sphere _ _))

theorem compactSet_subset : compactSet K ⊆ good K := by
  rintro z ⟨-, h1, h2⟩
  refine ⟨fun i h => ?_, fun h => ?_⟩
  · have := h1 i (mem_univ _)
    rw [h] at this
    simp at this
  · rw [h] at h2
    simp at h2

theorem contDiffOn_hat_block (i : Fin K) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Par K × Spins K => hat (z.2.1 i)) (good K) := fun _ hz =>
  (contDiffAt_hat_comp (hz.1 i) (f := fun z : Par K × Spins K => z.2.1 i)
    ((contDiff_apply ℝ E i).comp (contDiff_fst.comp contDiff_snd)).contDiffAt).contDiffWithinAt

theorem contDiffOn_hat_obs :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Par K × Spins K => hat z.2.2) (good K) := fun _ hz =>
  (contDiffAt_hat_comp hz.2 (f := fun z : Par K × Spins K => z.2.2)
    (contDiff_snd.comp contDiff_snd).contDiffAt).contDiffWithinAt

theorem contDiffOn_mean0 : ContDiffOn ℝ (⊤ : ℕ∞) (mean0 : Par K × Spins K → E) (good K) :=
  ContDiffOn.sum fun i _ => ((contDiff_apply ℝ ℝ i).comp
    (contDiff_fst.comp contDiff_fst)).contDiffOn.smul (contDiffOn_hat_block i)

theorem contDiffOn_mean1 : ContDiffOn ℝ (⊤ : ℕ∞) (mean1 : Par K × Spins K → E) (good K) :=
  ContDiffOn.sum fun i _ => ((contDiff_apply ℝ ℝ i).comp
    (contDiff_fst.comp contDiff_fst)).contDiffOn.smul
      ((((contDiff_apply ℝ (E →L[ℝ] E) i).comp (contDiff_fst.comp
        (contDiff_snd.comp contDiff_fst))).contDiffOn).clm_apply (contDiffOn_hat_block i))

theorem contDiff_obsOp : ContDiff ℝ (⊤ : ℕ∞) fun z : Par K × Spins K => z.1.2.2.1 :=
  contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))

theorem contDiff_obsOpInv : ContDiff ℝ (⊤ : ℕ∞) fun z : Par K × Spins K => z.1.2.2.2 :=
  contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))

theorem contDiffOn_transport {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m m' v : X → E} {U : Set X} (hm : ContDiffOn ℝ (⊤ : ℕ∞) m U)
    (hm' : ContDiffOn ℝ (⊤ : ℕ∞) m' U) (hv : ContDiffOn ℝ (⊤ : ℕ∞) v U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => transport.T (m x, m' x) (v x)) U :=
  (transport.smooth.comp_contDiffOn (hm.prodMk hm')).clm_apply hv

theorem contDiffOn_mapF : ContDiffOn ℝ (⊤ : ℕ∞) (mapF : Par K × Spins K → E) (good K) :=
  contDiffOn_transport (contDiff_obsOp.contDiffOn.clm_apply contDiffOn_mean0)
    contDiffOn_mean1 (contDiff_obsOp.contDiffOn.clm_apply contDiffOn_hat_obs)

theorem contDiffOn_invF : ContDiffOn ℝ (⊤ : ℕ∞) (invF : Par K × Spins K → E) (good K) :=
  contDiff_obsOpInv.contDiffOn.clm_apply (contDiffOn_transport contDiffOn_mean0
    (contDiff_obsOp.contDiffOn.clm_apply contDiffOn_mean1) contDiffOn_hat_obs)

theorem contDiffOn_weightF :
    ContDiffOn ℝ (⊤ : ℕ∞) (weightF : Par K × Spins K → ℝ) (good K) := by
  intro z hz
  refine ContDiffAt.contDiffWithinAt ?_
  have h0 := (contDiffOn_mean0 (K := K)).contDiffAt (isOpen_good.mem_nhds hz)
  have h1 := (contDiffOn_mean1 (K := K)).contDiffAt (isOpen_good.mem_nhds hz)
  exact contDiffAt_phiOp_comp (m := mean0) (m' := mean1)
    (B := fun z : Par K × Spins K => z.1.2.2.1) z h0 h1 contDiff_obsOp.contDiffAt

/-! ### Jets of the components -/

variable {g : Grid} {φ : ℝ → ℝ} {Y : g.Y}

/-- The spins which one component reads. -/
def readL (P : BlockParam g φ Y K) : (g.X ⊕ g.Y → E) →L[ℝ] Spins K :=
  (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (R := ℝ) (Sum.inl (P.site i))).prod
    (ContinuousLinearMap.proj (R := ℝ) (Sum.inr Y))

theorem norm_readL (P : BlockParam g φ Y K) : ‖readL P‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul]
  refine max_le ?_ (norm_le_pi_norm v _)
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun i => norm_le_pi_norm v _

theorem exists_jet_block {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Φ : Par K × Spins K → F} (hΦ : ContDiffOn ℝ (⊤ : ℕ∞) Φ (good K)) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : Grid) (φ : ℝ → ℝ) (Y : g.Y) (P : BlockParam g φ Y K)
      (a : Fin K → G) (b : G) (f : Config (g.X ⊕ g.Y) 3 → F),
      (∀ v ∈ ambientChart (Set.univ : Set (Config (g.X ⊕ g.Y) 3)),
        normalizedExtension f v = Φ (parMap (P.lam, a, b), readL P v)) →
      smoothBound f m C := by
  obtain ⟨C, hC, h⟩ := smoothBound_of_local isOpen_good hΦ isCompact_compactSet
    compactSet_subset m
  refine ⟨C, hC, fun g φ Y P a b f hf => ?_⟩
  have hmem : parMap (P.lam, a, b) ∈
      parMap '' (simplex K ×ˢ (univ : Set ((Fin K → G) × G))) :=
    mem_image_of_mem _ ⟨P.mem, mem_univ _⟩
  refine h (g.X ⊕ g.Y) 3 (readL P) (norm_readL P) (parMap (P.lam, a, b)) f
    (fun q => ⟨hmem, ?_, ?_⟩) fun v hv => ⟨?_, hf v hv⟩
  · exact fun i _ => mem_sphere_zero_iff_norm.mpr (norm_eq_of_mem_sphere (q (.inl (P.site i))))
  · exact mem_sphere_zero_iff_norm.mpr (norm_eq_of_mem_sphere (q (.inr Y)))
  · exact ⟨fun i => hv.1 (.inl (P.site i)), hv.1 (.inr Y)⟩

theorem normalizedExtension_of_mem {X F : Type*} [Zero F] (f : Config X 3 → F) {v : X → E}
    (hv : v ∈ ambientChart (Set.univ : Set (Config X 3))) :
    ∃ q : Config X 3, (∀ x, (q x : E) = hat (v x)) ∧ normalizedExtension f v = f q := by
  obtain ⟨h, -⟩ := hv
  exact ⟨fun x => unitSpin (v x) (h x), fun _ => rfl, dite_eq_left h⟩

/-- The block mean of a configuration with the spins `hat (v x)`. -/
theorem mean_eq_mean0 (P : BlockParam g φ Y K) (p : Par K) (hp : p.1 = P.lam)
    (v : g.X ⊕ g.Y → E) (q : Config g.X 3) (hq : ∀ x, (q x : E) = hat (v (.inl x))) :
    g.mean φ q Y = mean0 (p, readL P v) := by
  rw [P.mean, mean0, hp]
  exact Finset.sum_congr rfl fun i _ => by
    rw [hq]
    rfl

theorem mean_eq_mean1 (P : BlockParam g φ Y K) (p : Par K) (hp : p.1 = P.lam)
    (a : g.X → G) (ha : ∀ i, p.2.1 i = op (a (P.site i)))
    (v : g.X ⊕ g.Y → E) (q : Config g.X 3) (hq : ∀ x, (q x : E) = hat (v (.inl x))) :
    g.mean φ (fineRot a q) Y = mean1 (p, readL P v) := by
  rw [P.mean, mean1, hp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fineRot_apply, turnSpin_val, hq, ha]
  rfl

/-- Jets of the observation components of the map, uniformly in the grid. -/
theorem exists_jet_map (K m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : Grid) (φ : ℝ → ℝ) (Y : g.Y), Nonempty (BlockParam g φ Y K) →
      ∀ (a : g.X → G) (b : g.Y → G),
      smoothBound (fun r : Config (g.X ⊕ g.Y) 3 =>
        (obsRot φ a b (splitState r).1 (splitState r).2 Y : E)) m C := by
  obtain ⟨C, hC, h⟩ := exists_jet_block (contDiffOn_mapF (K := K)) m
  refine ⟨C, hC, fun g φ Y ⟨P⟩ a b => ?_⟩
  refine h g φ Y P (fun i => a (P.site i)) (b Y) _ fun v hv => ?_
  obtain ⟨q, hq, he⟩ := normalizedExtension_of_mem (fun r : Config (g.X ⊕ g.Y) 3 =>
    (obsRot φ a b (splitState r).1 (splitState r).2 Y : E)) hv
  rw [he, obsRot_val, mapF,
    mean_eq_mean0 P (parMap (P.lam, _, b Y)) rfl v (splitState q).1 fun x => hq _,
    mean_eq_mean1 P (parMap (P.lam, _, b Y)) rfl a (fun _ => rfl) v (splitState q).1
      fun x => hq _]
  change transport.T _ (op (b Y) (q (.inr Y) : E)) = _
  rw [hq]
  rfl

/-- Jets of the observation components of the inverse map. -/
theorem exists_jet_inv (K m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : Grid) (φ : ℝ → ℝ) (Y : g.Y), Nonempty (BlockParam g φ Y K) →
      ∀ (a : g.X → G) (b : g.Y → G),
      smoothBound (fun r : Config (g.X ⊕ g.Y) 3 =>
        (((jointRot φ a b).symm (splitState r)).2 Y : E)) m C := by
  obtain ⟨C, hC, h⟩ := exists_jet_block (contDiffOn_invF (K := K)) m
  refine ⟨C, hC, fun g φ Y ⟨P⟩ a b => ?_⟩
  refine h g φ Y P (fun i => (a (P.site i))⁻¹) (b Y) _ fun v hv => ?_
  obtain ⟨q, hq, he⟩ := normalizedExtension_of_mem (fun r : Config (g.X ⊕ g.Y) 3 =>
    (((jointRot φ a b).symm (splitState r)).2 Y : E)) hv
  have hback : fineRot a (fineRot (fun x => (a x)⁻¹) (splitState q).1) = (splitState q).1 := by
    rw [← fineRot_symm, Equiv.apply_symm_apply]
  rw [he, jointRot_symm_apply]
  dsimp only
  rw [obsRot_symm_val, hback, invF,
    mean_eq_mean0 P (parMap (P.lam, _, b Y)) rfl v (splitState q).1 fun x => hq _,
    mean_eq_mean1 P (parMap (P.lam, _, b Y)) rfl (fun x => (a x)⁻¹) (fun _ => rfl) v
      (splitState q).1 fun x => hq _]
  change op (b Y)⁻¹ (transport.T _ (q (.inr Y) : E)) = _
  rw [hq]
  rfl

/-- Jets of the weight of one observation. -/
theorem exists_jet_weight (K m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : Grid) (φ : ℝ → ℝ) (Y : g.Y), Nonempty (BlockParam g φ Y K) →
      ∀ (a : g.X → G) (b : G),
      smoothBound (fun r : Config (g.X ⊕ g.Y) 3 =>
        phi (g.mean φ (splitState r).1 Y) (g.mean φ (fineRot a (splitState r).1) Y) b) m C := by
  obtain ⟨C, hC, h⟩ := exists_jet_block (contDiffOn_weightF (K := K)) m
  refine ⟨C, hC, fun g φ Y ⟨P⟩ a b => ?_⟩
  refine h g φ Y P (fun i => a (P.site i)) b _ fun v hv => ?_
  obtain ⟨q, hq, he⟩ := normalizedExtension_of_mem (fun r : Config (g.X ⊕ g.Y) 3 =>
    phi (g.mean φ (splitState r).1 Y) (g.mean φ (fineRot a (splitState r).1) Y) b) hv
  rw [he, phi, weightF,
    mean_eq_mean0 P (parMap (P.lam, _, b)) rfl v (splitState q).1 fun x => hq _,
    mean_eq_mean1 P (parMap (P.lam, _, b)) rfl a (fun _ => rfl) v (splitState q).1
      fun x => hq _]
  rfl

/-- Jets of the fine components. -/
theorem exists_jet_fine (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (X : Type) [Fintype X] (x : X) (a : G),
      smoothBound (fun r : Config X 3 => (turnSpin a (r x) : E)) m C := by
  let V : Set ((E →L[ℝ] E) × E) := {z | z.2 ≠ 0}
  have hV : IsOpen V := isOpen_ne_fun continuous_snd continuous_const
  have hΦ : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : (E →L[ℝ] E) × E => z.1 (hat z.2)) V := fun z hz =>
    (contDiffAt_fst.clm_apply (contDiffAt_hat_comp hz (f := fun z : (E →L[ℝ] E) × E => z.2)
      contDiffAt_snd)).contDiffWithinAt
  have hK : IsCompact (range op ×ˢ Metric.sphere (0 : E) 1) :=
    (isCompact_range continuous_op).prod (isCompact_sphere _ _)
  have hKV : range op ×ˢ Metric.sphere (0 : E) 1 ⊆ V := fun z hz h => by
    have h2 := hz.2
    rw [h] at h2
    simp at h2
  obtain ⟨C, hC, h⟩ := smoothBound_of_local hV hΦ hK hKV m
  refine ⟨C, hC, fun X _ x a => ?_⟩
  refine h X 3 (ContinuousLinearMap.proj x) (ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    fun v => by rw [one_mul]; exact norm_le_pi_norm v x) (op a) _
    (fun q => ⟨mem_range_self a,
      mem_sphere_zero_iff_norm.mpr (norm_eq_of_mem_sphere (q x))⟩) fun v hv =>
      ⟨hv.1 x, ?_⟩
  obtain ⟨q, hq, he⟩ := normalizedExtension_of_mem (fun r : Config X 3 =>
    (turnSpin a (r x) : E)) hv
  rw [he, turnSpin_val, hq]
  rfl

/-! ### The weight of the fine fields, and products -/

/-- A weight of the two fine fields, read after the rotation, keeps its jets. -/
theorem smoothBound_rot {w : Config (g.X ⊕ g.X) 3 → ℝ} {m : ℕ} {C : ℝ} (hw : smoothBound w m C)
    (a : g.X → G) :
    smoothBound (fun r : Config (g.X ⊕ g.Y) 3 =>
      w (joinState ((splitState r).1, fineRot a (splitState r).1))) m C := by
  let L : (g.X ⊕ g.Y → E) →L[ℝ] (g.X ⊕ g.X → E) :=
    ContinuousLinearMap.pi fun z => Sum.elim
      (fun x => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : g.X ⊕ g.Y => E) (.inl x))
      (fun x => (op (a x)).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : g.X ⊕ g.Y => E) (.inl x))) z
  have hL : ‖L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    rw [one_mul]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun z => ?_
    rcases z with x | x
    · exact norm_le_pi_norm v _
    · change ‖op (a x) (v (.inl x))‖ ≤ ‖v‖
      rw [norm_op]
      exact norm_le_pi_norm v _
  have hs : IsOpen (ambientChart (Set.univ : Set (Config (g.X ⊕ g.Y) 3))) :=
    isOpen_ambientChart_univ'
  have ht : IsOpen (ambientChart (Set.univ : Set (Config (g.X ⊕ g.X) 3))) :=
    isOpen_ambientChart_univ'
  have hmaps : ∀ v ∈ ambientChart (Set.univ : Set (Config (g.X ⊕ g.Y) 3)),
      L v ∈ ambientChart (Set.univ : Set (Config (g.X ⊕ g.X) 3)) := by
    intro v hv
    refine ⟨fun z => ?_, trivial⟩
    rcases z with x | x
    · exact hv.1 (.inl x)
    · change op (a x) (v (.inl x)) ≠ 0
      rw [← norm_ne_zero_iff, norm_op, norm_ne_zero_iff]
      exact hv.1 (.inl x)
  have he : EqOn (normalizedExtension fun r : Config (g.X ⊕ g.Y) 3 =>
      w (joinState ((splitState r).1, fineRot a (splitState r).1)))
      (normalizedExtension w ∘ L) (ambientChart Set.univ) := by
    intro v hv
    obtain ⟨q, hq, h1⟩ := normalizedExtension_of_mem (fun r : Config (g.X ⊕ g.Y) 3 =>
      w (joinState ((splitState r).1, fineRot a (splitState r).1))) hv
    obtain ⟨q', hq', h2⟩ := normalizedExtension_of_mem w (hmaps v hv)
    rw [Function.comp_apply, h1, h2]
    congr 1
    funext z
    apply Subtype.ext
    rw [hq']
    rcases z with x | x
    · exact hq _
    · change op (a x) (q (.inl x) : E) = hat (op (a x) (v (.inl x)))
      rw [hq]
      unfold hat
      rw [map_smul, norm_op]
  refine ⟨(hw.1.comp L.contDiff.contDiffOn hmaps).congr he, fun q k hk => ?_⟩
  have hv := coe_mem_ambientChart q
  have hev : (normalizedExtension fun r : Config (g.X ⊕ g.Y) 3 =>
      w (joinState ((splitState r).1, fineRot a (splitState r).1)))
      =ᶠ[nhds (fun x => (q x : E))] (normalizedExtension w ∘ L) :=
    Filter.eventually_of_mem (hs.mem_nhds hv) he
  have hLq : (L fun x => (q x : E)) = fun z =>
      (joinState ((splitState q).1, fineRot a (splitState q).1) z : E) := by
    funext z
    rcases z with x | x <;> rfl
  rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds, ← iteratedFDerivWithin_of_isOpen k hs hv]
  have hpre : IsOpen (L ⁻¹' ambientChart (Set.univ : Set (Config (g.X ⊕ g.X) 3))) :=
    ht.preimage L.continuous
  rw [iteratedFDerivWithin_of_isOpen k hs hv,
    ← iteratedFDerivWithin_of_isOpen k hpre (hmaps _ hv),
    L.iteratedFDerivWithin_comp_right hw.1 ht.uniqueDiffOn hpre.uniqueDiffOn (hmaps _ hv)
      (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have h0 := hw.2 (joinState ((splitState q).1, fineRot a (splitState q).1)) k hk
  rw [← hLq, ← iteratedFDerivWithin_of_isOpen k ht (hmaps _ hv)] at h0
  refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans h0
  rw [Finset.prod_const]
  exact pow_le_one₀ (norm_nonneg _) hL

/-- A finite product of weights with bounded jets. -/
theorem smoothBound_prod {X ι : Type*} [Fintype X] (S : Finset ι) {f : ι → Config X 3 → ℝ}
    {m : ℕ} {M : ℝ} (hM : 1 ≤ M) (h : ∀ i ∈ S, smoothBound (f i) m M) :
    smoothBound (fun q => ∏ i ∈ S, f i q) m ((2 ^ m * M) ^ S.card) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using MovesMixture.smoothBound_const (X := X) (n := 3) (1 : ℝ) 1 m (by norm_num)
  | insert i S hi ih =>
    simp only [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    have h0 : (0 : ℝ) ≤ M := zero_le_one.trans hM
    have h1 := smoothBound_mul (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)) h0 (by positivity)
    exact smoothBound_of_le h1 (le_of_eq (by rw [pow_succ']))

/-! ### Area Jacobians -/

/-- The mean of the normalised fine vectors after sitewise operators. -/
theorem contDiffOn_meanHat (A : g.X → E →L[ℝ] E) (Y : g.Y) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun v : g.X → E => ∑ x, g.Q φ Y x • A x (hat (v x)))
      {v | ∀ x, v x ≠ 0} :=
  ContDiffOn.sum fun x _ => by
    have h : ContDiffOn ℝ (⊤ : ℕ∞) (fun v : g.X → E => hat (v x)) {v | ∀ x, v x ≠ 0} := by
      intro v (hv : ∀ x, v x ≠ 0)
      exact (contDiffAt_hat_comp (hv x) (f := fun v : g.X → E => v x)
        (contDiff_apply ℝ E x).contDiffAt).contDiffWithinAt
    exact ((A x).contDiff.comp_contDiffOn h).const_smul _

theorem isOpen_nonzero : IsOpen {v : g.X → E | ∀ x, v x ≠ 0} := by
  have h : {v : g.X → E | ∀ x, v x ≠ 0} = ⋂ x, {v | v x ≠ 0} := by
    ext v
    simp
  rw [h]
  exact isOpen_iInter_of_finite fun x => isOpen_ne_fun (continuous_apply x) continuous_const

theorem hat_smul_norm {u : E} (hu : u ≠ 0) : ‖u‖ • hat u = u := by
  unfold hat
  rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hu), one_smul]

theorem areaJac_of_triangular (F : (Config g.X 3 × Config g.Y 3) →
    (Config g.X 3 × Config g.Y 3)) (a : g.X → G) (S : (g.X → E) → g.Y → E →L[ℝ] E)
    (hS : ∀ Y, ContDiffOn ℝ (⊤ : ℕ∞) (fun v => S v Y) {v | ∀ x, v x ≠ 0})
    (hiso : ∀ v Y u, ‖S v Y u‖ = ‖u‖)
    (h1 : ∀ s x, ((F s).1 x : E) = op (a x) (s.1 x))
    (h2 : ∀ (s : Config g.X 3 × Config g.Y 3) (v : g.X → E), (∀ x, (s.1 x : E) = hat (v x)) →
      ∀ Y, ((F s).2 Y : E) = S v Y (s.2 Y))
    (r : Config (g.X ⊕ g.Y) 3) : areaJac (stateMap F) r = 1 := by
  refine abs_det_fderiv_triangular (fun x => op (a x)) (fun x v => norm_op _ v) S isOpen_nonzero
    hS hiso _ (fun x => (r x : E)) (fun x => ne_zero_of_mem_unit_sphere (r (.inl x))) ?_
  have hs : IsOpen (ambientChart (Set.univ : Set (Config (g.X ⊕ g.Y) 3))) :=
    isOpen_ambientChart_univ'
  refine Filter.eventually_of_mem (hs.mem_nhds (coe_mem_ambientChart r)) fun w hw => ?_
  funext z
  unfold radialMap
  obtain ⟨q, hq, he⟩ := normalizedExtension_of_mem
    (fun q : Config (g.X ⊕ g.Y) 3 => (stateMap F q z : E)) hw
  rw [he]
  rcases z with x | Y
  · change ‖w (.inl x)‖ • ((F (splitState q)).1 x : E) = op (a x) (w (.inl x))
    rw [h1]
    change ‖w (.inl x)‖ • op (a x) (q (.inl x) : E) = _
    rw [hq, ← map_smul, hat_smul_norm (hw.1 _)]
  · change ‖w (.inr Y)‖ • ((F (splitState q)).2 Y : E) =
      S (fun x => w (.inl x)) Y (w (.inr Y))
    rw [h2 (splitState q) (fun x => w (.inl x)) (fun x => hq _)]
    change ‖w (.inr Y)‖ • S (fun x => w (.inl x)) Y (q (.inr Y) : E) = _
    rw [hq, ← map_smul, hat_smul_norm (hw.1 _)]

theorem mean_of_hat (a : g.X → G) (q : Config g.X 3) (v : g.X → E)
    (hq : ∀ x, (q x : E) = hat (v x)) (Y : g.Y) :
    g.mean φ q Y = ∑ x, g.Q φ Y x • hat (v x) ∧
      g.mean φ (fineRot a q) Y = ∑ x, g.Q φ Y x • op (a x) (hat (v x)) := by
  refine ⟨Finset.sum_congr rfl fun x _ => by rw [hq], Finset.sum_congr rfl fun x _ => ?_⟩
  rw [fineRot_apply, turnSpin_val, hq]

theorem areaJac_jointRot (a : g.X → G) (b : g.Y → G) (r : Config (g.X ⊕ g.Y) 3) :
    areaJac (stateMap (jointRot φ a b)) r = 1 := by
  let S : (g.X → E) → g.Y → E →L[ℝ] E := fun v Y =>
    (transport.T (op (b Y) (∑ x, g.Q φ Y x • hat (v x)),
      ∑ x, g.Q φ Y x • op (a x) (hat (v x)))).comp (op (b Y))
  refine areaJac_of_triangular _ a S (fun Y => ?_) (fun v Y u => ?_) (fun _ _ => rfl)
    (fun s v hv Y => ?_) r
  · have h0 := contDiffOn_meanHat (φ := φ) (fun _ => ContinuousLinearMap.id ℝ E) Y
    have h1 := contDiffOn_meanHat (φ := φ) (fun x => op (a x)) Y
    exact (transport.smooth.comp_contDiffOn
      (((op (b Y)).contDiff.comp_contDiffOn h0).prodMk h1)).clm_comp contDiffOn_const
  · change ‖transport.T _ (op (b Y) u)‖ = ‖u‖
    rw [transport.norm_map, norm_op]
  · obtain ⟨e1, e2⟩ := mean_of_hat (φ := φ) a s.1 v hv Y
    change (obsRot φ a b s.1 s.2 Y : E) = _
    rw [obsRot_val, e1, e2]
    rfl

theorem areaJac_jointRot_symm (a : g.X → G) (b : g.Y → G) (r : Config (g.X ⊕ g.Y) 3) :
    areaJac (stateMap (jointRot φ a b).symm) r = 1 := by
  let S : (g.X → E) → g.Y → E →L[ℝ] E := fun v Y =>
    (op (b Y)⁻¹).comp (transport.T (∑ x, g.Q φ Y x • hat (v x),
      op (b Y) (∑ x, g.Q φ Y x • op (a x)⁻¹ (hat (v x)))))
  refine areaJac_of_triangular _ (fun x => (a x)⁻¹) S (fun Y => ?_) (fun v Y u => ?_)
    (fun _ _ => rfl) (fun s v hv Y => ?_) r
  · have h0 := contDiffOn_meanHat (φ := φ) (fun _ => ContinuousLinearMap.id ℝ E) Y
    have h1 := contDiffOn_meanHat (φ := φ) (fun x => op (a x)⁻¹) Y
    exact contDiffOn_const.clm_comp (transport.smooth.comp_contDiffOn
      (h0.prodMk ((op (b Y)).contDiff.comp_contDiffOn h1)))
  · change ‖op (b Y)⁻¹ (transport.T _ u)‖ = ‖u‖
    rw [norm_op, transport.norm_map]
  · obtain ⟨e1, e2⟩ := mean_of_hat (φ := φ) (fun x => (a x)⁻¹) s.1 v hv Y
    have hback : fineRot a (fineRot (fun x => (a x)⁻¹) s.1) = s.1 := by
      rw [← fineRot_symm, Equiv.apply_symm_apply]
    rw [jointRot_symm_apply]
    dsimp only
    rw [obsRot_symm_val, hback, e1, e2]
    rfl

end

end SigmaModel.CompactObservedReplacement
