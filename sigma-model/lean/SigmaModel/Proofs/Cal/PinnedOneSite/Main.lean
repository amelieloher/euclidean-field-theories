module

public import SigmaModel.Statements.Cal.PinnedSteps
import SigmaModel.Proofs.Cal.PinnedOneSite.BoundarySum
import SigmaModel.Proofs.Cal.PinnedOneSite.Interpolation
import SigmaModel.Proofs.Cal.PinnedOneSite.PinnedDisk
import SigmaModel.Proofs.Cal.PinnedKernel.Proof
import SigmaModel.Proofs.Cal.ReverseMGF.Facts
import SigmaModel.Proofs.Compact.Profiles.PassProfile
import SigmaModel.Proofs.Del.ResidualBridge.Disk
import SigmaModel.Proofs.Stiff.Assembled.Closed.ChainConditional
import SigmaModel.Proofs.Stiff.DiskExtension.Main
import SigmaModel.Proofs.Stiff.HistoryInput.Geometry

/-!
# Changing one fixed spin (P2:L4672–4691)

`CalPinnedOneSite.Stmt`: the pinned laws of two admissible assignments which differ at one fixed
site are close on the free spins of `A`, with decay from the blocks of `A` to the block of the
site. The disk interpolation of the paper is carried out in the projection coordinates at the
centres. The bound obtained has `√b`, which is stronger than the factor `b` of the statement.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.CalPinnedOneSite

open Compact Stiff Cal Finset ConditionalWallLimit DiskRepresentation
open scoped RealInnerProductSpace

/-- The centre extension at one coarse field, on the region where the truncation is the
identity, is the potential of the disk representation. -/
private theorem centreExtension_add_sites {g : Grid} {d : ℕ} (D : ConditionalData g d)
    (V : Config g.Y (d+1)) (e : g.X → Amb d →ₗᵢ[ℝ] Amb (d+1)) {z : EuclidCoords g.X d}
    (hτ : 0 < D.tests.τ) (hz : ∀ x, ‖euclidSite z x‖ ≤ D.tests.τ / 32) :
    centreExtension D V (fun x => e x) z = core D V e (fun x => euclidSite z x) := by
  have h1 := CentreDiskExtension.centreExtension_eq_base D V (fun x => e x) hτ hz
  have h2 := DelResidualBridge.diskPot_eq (D := D) (V := V) (e := e) z
  unfold DelResidualBridge.diskPot at h2
  rw [h1]
  exact add_right_cancel h2

/-- The disk law of the free sites, with the fixed coordinates of an assignment, is the pinned
law on the events of the free spins of `A`. -/
private theorem diskLaw_real_eq {g : Grid} {d : ℕ} {D : ConditionalData g d}
    {V : Config g.Y (d+1)} {e : g.X → Amb d →ₗᵢ[ℝ] Amb (d+1)} (H : Setting D V e)
    (Dd : DiskData g d) (ht : Dd.tests = D.tests) (hb : Dd.b = D.b)
    (hF : Dd.F = centreExtension D V (fun x => e x)) (hστ : D.tests.σ ≤ D.tests.τ / 64)
    {A B : Finset g.Y} (hAB : A ⊆ B) (c : Config (fixedSites g B) (d+1)) (α : g.X → Amb d)
    (hα : ∀ x : fixedSites g B, ‖α x.val‖ ≤ diskRadius D.tests.σ ∧
      spinAt (D.centres V x.val : Amb (d+1)) (e x.val) (α x.val) = (c x : Amb (d+1)))
    (hint : Integrable (pinnedWeight B D.φ D.tests D.b D.incoming.U D.centres D.Z V c)
      (productUnif (freeSites g B) (d+1)))
    (S : Finset g.X) (hSB : S = freeSites g B)
    (K : Set (EuclidCoords S d)) (hK : MeasurableSet K)
    (E : Set (Config (freeSites g A) (d+1))) (hE : MeasurableSet E)
    (hKE : ∀ y : EuclidCoords S d, y ∈ diskDomain D.tests.σ →
      ∀ q : Config (freeSites g B) (d+1),
      (∀ x : freeSites g B, (q x : Amb (d+1)) = spinAt (D.centres V x.val : Amb (d+1))
        (e x.val) (euclidSite y ⟨x.val, hSB.symm ▸ x.property⟩)) →
      (y ∈ K ↔ (fun x : freeSites g A => q ⟨x.val, freeSites_mono hAB x.property⟩) ∈ E)) :
    (diskLaw Dd.tests.σ Dd.b (Dd.pot S fun p => α p.1 p.2)).real K =
      ((pinnedLaw B D.φ D.tests D.b D.incoming.U D.centres D.Z V c).map
        fun (q : Config g.X (d+1)) (x : freeSites g A) => q x.val).real E := by
  classical
  subst hSB
  have hσ : 0 < D.tests.σ := H.valid.2.2.2.2.2.2.2.2.2.2.1
  have hτ : 0 < D.tests.τ := H.valid.2.2.2.2.1
  have hσ128 := H.σ_le
  have hρ : diskRadius D.tests.σ ≤ 2 * D.tests.σ :=
    DiskRepresentation.diskRadius_le_two_mul hσ.le
  have hS (x : g.X) : ‖(D.centres V x : Amb (d+1))‖ = 1 := by simp
  set cvec : EuclidCoords g.X d := fun p => α p.1 p.2 with hcvec
  set G := Dd.pot (freeSites g B) cvec with hGdef
  have hGeq : ∀ y ∈ diskDomain D.tests.σ, G y =
      core D V e (fullSite (freeSites g B) y α) +
        ∑ k, diskSite D.tests D.b (euclidSite y k) := by
    intro y hy
    have hfill : (fun x => euclidSite (fill (freeSites g B) (y, cvec)) x) =
        fullSite (freeSites g B) y α := by
      funext x
      ext k
      change fill (freeSites g B) (y, cvec) (x, k) = fullSite (freeSites g B) y α x k
      rw [fill_apply]
      unfold fullSite
      split_ifs <;> rfl
    have hsmall (x : g.X) :
        ‖euclidSite (fill (freeSites g B) (y, cvec)) x‖ ≤ D.tests.τ / 32 := by
      rw [congrFun hfill x]
      refine le_trans ?_ (show 2 * D.tests.σ ≤ D.tests.τ / 32 by linarith)
      refine le_trans ?_ hρ
      unfold fullSite
      split_ifs with h
      · exact (hy _).le
      · exact (hα ⟨x, by simp [fixedSites, h]⟩).1
    rw [hGdef]
    unfold DiskData.pot
    rw [hF, ht, hb, centreExtension_add_sites D V e hτ hsmall, hfill]
  have hGc : ContinuousOn G (diskDomain D.tests.σ) := by
    rw [← ht]
    exact Dd.continuousOn_pot _ _
  have hZpos : 0 < diskPartition D.tests.σ D.b G := by
    rw [← ht, ← hb]
    exact Dd.partition_pos _ _
  -- on the disks the free spins are a configuration
  have hcfg (y : EuclidCoords (freeSites g B) d) (hy : y ∈ diskDomain D.tests.σ) :
      ∃ q : Config (freeSites g B) (d+1),
        freeSpins D V e (freeSites g B) y = fun x => (q x : Amb (d+1)) := by
    have hn (x : freeSites g B) : ‖freeSpins D V e (freeSites g B) y x‖ = 1 := by
      refine norm_spinAt_sq (e x.val) (hS _) (H.orth _) ?_
      exact (hy x).le.trans (hρ.trans (by linarith))
    exact ⟨fun x => ⟨_, mem_sphere_zero_iff_norm.mpr (hn x)⟩, rfl⟩
  obtain ⟨C, hC, hcv⟩ := integral_mul_pinnedWeight H B c α hα G hGeq
  have h1 := hcv fun _ => 1
  simp only [one_mul] at h1
  have hone : ∫ y in diskDomain D.tests.σ,
        normalizedExtension (fun _ : Config (freeSites g B) (d+1) => (1 : ℝ))
          (freeSpins D V e (freeSites g B) y) * Real.exp (-D.b * G y) =
      diskPartition D.tests.σ D.b G := by
    refine setIntegral_congr_fun
      (DiskRepresentation.isOpen_diskDomain _).measurableSet fun y hy => ?_
    obtain ⟨q, hq⟩ := hcfg y hy
    rw [hq, CompactLocalCentres.normalizedExtension_coe, one_mul]
  rw [hone] at h1
  rw [pinnedLaw_read_real hAB _ _ _ _ _ _ _ _ hint (pinnedWeight_nonneg H B c) hE, hcv, h1,
    mul_div_mul_left _ _ hC.ne', ht, hb, ← integral_indicator_one hK,
    integral_diskLaw _ _ _ _ _ hGc hZpos]
  congr 1
  refine setIntegral_congr_fun
    (DiskRepresentation.isOpen_diskDomain _).measurableSet fun y hy => ?_
  obtain ⟨q, hq⟩ := hcfg y hy
  have h3 := hKE y hy q fun x => (congrFun hq x).symm
  rw [hq, CompactLocalCentres.normalizedExtension_coe]
  congr 1
  by_cases hy' : y ∈ K
  · rw [Set.indicator_of_mem hy', Set.indicator_of_mem (h3.mp hy')]
    rfl
  · rw [Set.indicator_of_notMem hy', Set.indicator_of_notMem (mt h3.mpr hy')]

/-- Two admissible assignments which differ at one site have coordinates at the centres which
differ at that site only. -/
private theorem exists_fixed_coords {g : Grid} {d : ℕ} {D : ConditionalData g d}
    {V : Config g.Y (d+1)} {e : g.X → Amb d →ₗᵢ[ℝ] Amb (d+1)} (H : Setting D V e)
    {B : Finset g.Y} (a a' : Config (fixedSites g B) (d+1))
    (ha : pinnedAdmissible B D.tests D.centres V a)
    (ha' : pinnedAdmissible B D.tests D.centres V a')
    (z : fixedSites g B) (hz : ∀ w, w ≠ z → a w = a' w) :
    ∃ α α' : g.X → Amb d,
      (∀ x : fixedSites g B, ‖α x.val‖ ≤ diskRadius D.tests.σ ∧
        spinAt (D.centres V x.val : Amb (d+1)) (e x.val) (α x.val) = (a x : Amb (d+1))) ∧
      (∀ x : fixedSites g B, ‖α' x.val‖ ≤ diskRadius D.tests.σ ∧
        spinAt (D.centres V x.val : Amb (d+1)) (e x.val) (α' x.val) = (a' x : Amb (d+1))) ∧
      ∀ x, x ≠ z.val → α x = α' x := by
  classical
  have hσ128 := H.σ_le
  have hS (x : g.X) : ‖(D.centres V x : Amb (d+1))‖ = 1 := by simp
  let pick : g.X → Amb (d+1) → Amb d := fun x q => Classical.epsilon fun u : Amb d =>
    ‖u‖ ≤ diskRadius D.tests.σ ∧ spinAt (D.centres V x : Amb (d+1)) (e x) u = q
  let α : Config (fixedSites g B) (d+1) → g.X → Amb d := fun c x =>
    if h : x ∈ fixedSites g B then pick x (c ⟨x, h⟩ : Amb (d+1)) else 0
  have hα (c : Config (fixedSites g B) (d+1)) (hc : pinnedAdmissible B D.tests D.centres V c)
      (x : fixedSites g B) : ‖α c x.val‖ ≤ diskRadius D.tests.σ ∧
        spinAt (D.centres V x.val : Amb (d+1)) (e x.val) (α c x.val) = (c x : Amb (d+1)) := by
    have h1 : α c x.val = pick x.val (c x : Amb (d+1)) := dite_eq_left x.property
    rw [h1]
    exact Classical.epsilon_spec (p := fun u : Amb d => ‖u‖ ≤ diskRadius D.tests.σ ∧
        spinAt (D.centres V x.val : Amb (d+1)) (e x.val) u = (c x : Amb (d+1)))
      (exists_disk_coord (hS x.val) (e x.val) (H.orth x.val) (by linarith) (by simp) (hc x))
  refine ⟨α a, α a', hα a ha, hα a' ha', fun x hx => ?_⟩
  by_cases h : x ∈ fixedSites g B
  · have h2 : a ⟨x, h⟩ = a' ⟨x, h⟩ := hz _ fun h3 => hx (congrArg Subtype.val h3)
    simp only [α, dite_eq_left h, h2]
  · simp only [α, dite_eq_right h]

/-- The interpolation for the pinned laws of one step. -/
private theorem step_bound {g : Grid} {d : ℕ} {D : ConditionalData g d}
    {V : Config g.Y (d+1)} {e : g.X → Amb d →ₗᵢ[ℝ] Amb (d+1)} (H : Setting D V e)
    (Dd : DiskData g d) (ht : Dd.tests = D.tests) (hb : Dd.b = D.b)
    (hF : Dd.F = centreExtension D V (fun x => e x)) (hστ : D.tests.σ ≤ D.tests.τ / 64)
    {A B : Finset g.Y} (hAB : A ⊆ B) (a a' : Config (fixedSites g B) (d+1))
    (ha : pinnedAdmissible B D.tests D.centres V a)
    (ha' : pinnedAdmissible B D.tests D.centres V a')
    (z : fixedSites g B) (hz : ∀ w, w ≠ z → a w = a' w)
    (hw : ∀ c : Config (fixedSites g B) (d+1), pinnedAdmissible B D.tests D.centres V c →
      Integrable (pinnedWeight B D.φ D.tests D.b D.incoming.U D.centres D.Z V c)
          (productUnif (freeSites g B) (d+1)) ∧
        0 < ∫ u, pinnedWeight B D.φ D.tests D.b D.incoming.U D.centres D.Z V c u
          ∂productUnif (freeSites g B) (d+1))
    (N : ℝ) (hrow : ∀ k : g.X, ∑ l : g.X,
      Real.exp (-(Dd.rate / 2) * siteDist (g.index k) (g.index l)) ≤ N) :
    let read := fun (q : Config g.X (d+1)) (x : freeSites g A) => q x.val
    (Bg.tv
        ((pinnedLaw B D.φ D.tests D.b D.incoming.U D.centres D.Z V a).map read)
        ((pinnedLaw B D.φ D.tests D.b D.incoming.U D.centres D.Z V a').map read)).toReal ≤
      Real.sqrt D.b * Dd.total N *
        ∑ x ∈ freeSites g A,
          Real.exp (-(Dd.rate / 2) * siteDist (g.index z.val) (g.index x)) := by
  classical
  intro read
  have hσ : 0 < D.tests.σ := H.valid.2.2.2.2.2.2.2.2.2.2.1
  have hσ128 := H.σ_le
  have hρ : diskRadius D.tests.σ ≤ 2 * D.tests.σ :=
    DiskRepresentation.diskRadius_le_two_mul hσ.le
  obtain ⟨α, α', hα, hα', hagree⟩ := exists_fixed_coords H a a' ha ha' z hz
  set cv : EuclidCoords g.X d := fun p => α p.1 p.2 with hcv
  set cv' : EuclidCoords g.X d := fun p => α' p.1 p.2 with hcv'
  set v : Amb d := α' z.val - α z.val with hv
  -- the two assignments differ by a move at one site
  have hmove : cv' = cv + GluedCovariance.siteIns z.val v := by
    funext p
    change α' p.1 p.2 = α p.1 p.2 + GluedCovariance.siteIns z.val v p
    rw [GluedCovariance.siteIns_apply]
    split_ifs with hp
    · rw [hv, hp]
      change _ = α z.val p.2 + (α' z.val p.2 - α z.val p.2)
      ring
    · rw [hagree p.1 hp, add_zero]
  -- the path
  have hfree : freeSites g A ∪ (freeSites g B \ freeSites g A) = freeSites g B :=
    union_sdiff_of_subset (freeSites_mono hAB)
  have hzfree : z.val ∉ freeSites g B := (mem_sdiff.mp z.property).2
  let P : Path g d :=
    { toDiskData := Dd
      T := freeSites g A
      O := freeSites g B \ freeSites g A
      disj := disjoint_sdiff
      z₀ := z.val
      outside := fun h => hzfree (hfree ▸ h)
      c₀ := cv
      v := v }
  -- the two laws are probability laws
  have hprob (c : Config (fixedSites g B) (d+1))
      (hc : pinnedAdmissible B D.tests D.centres V c) : IsProbabilityMeasure
      ((pinnedLaw B D.φ D.tests D.b D.incoming.U D.centres D.Z V c).map read) := by
    obtain ⟨hint, hpos⟩ := hw c hc
    have h := pinnedLaw_read_real hAB _ _ _ _ _ _ _ _ hint (pinnedWeight_nonneg H B c)
      MeasurableSet.univ
    simp only [Set.indicator_univ, Pi.one_apply, one_mul] at h
    rw [div_self hpos.ne', measureReal_def, ENNReal.toReal_eq_one_iff] at h
    exact ⟨h⟩
  have := hprob a ha
  have := hprob a' ha'
  have hN : 0 ≤ N := (sum_nonneg fun _ _ => Real.exp_nonneg _).trans (hrow z.val)
  have htot : 0 ≤ Dd.total N := by
    have h1 := Dd.CK_pos.le
    have h2 := Dd.CM_pos.le
    unfold DiskData.total
    positivity
  have hsum : ∑ k : P.T, P.half P.z₀ k.val = ∑ x ∈ freeSites g A,
      Real.exp (-(Dd.rate / 2) * siteDist (g.index z.val) (g.index x)) :=
    sum_coe_sort (freeSites g A) fun x =>
      Real.exp (-(Dd.rate / 2) * siteDist (g.index z.val) (g.index x))
  refine tv_toReal_le _ _ (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) htot)
    (sum_nonneg fun _ _ => Real.exp_nonneg _)) fun E hE => ?_
  -- the event in the coordinates of the tested sites
  set spins' : EuclidCoords (freeSites g A) d → freeSites g A → Amb (d+1) := fun y x =>
    spinAt (D.centres V x.val : Amb (d+1)) (e x.val) (euclidSite y x) with hsp
  set coe' : Config (freeSites g A) (d+1) → freeSites g A → Amb (d+1) :=
    fun q x => (q x : Amb (d+1)) with hcoe
  have hcoei : Function.Injective coe' := fun q q' h =>
    funext fun x => Subtype.ext (congrFun h x)
  have hcoem : MeasurableEmbedding coe' :=
    (continuous_pi fun x => continuous_subtype_val.comp
      (continuous_apply x)).measurableEmbedding hcoei
  have hspm : Measurable spins' := by
    refine Continuous.measurable (continuous_pi fun x => ?_)
    have h1 : Continuous fun y : EuclidCoords (freeSites g A) d => euclidSite y x :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => continuous_apply (x, k))
    simp only [hsp, spinAt]
    exact (((continuous_const.sub (h1.norm.pow 2)).sqrt).smul continuous_const).add
      ((e x.val).continuous.comp h1)
  set J : Set (EuclidCoords P.T d) := spins' ⁻¹' (coe' '' E) with hJ
  have hJm : MeasurableSet J := hspm (hcoem.measurableSet_image.mpr hE)
  have htime (t : ℝ) (c : Config (fixedSites g B) (d+1))
      (hc : pinnedAdmissible B D.tests D.centres V c) (β : g.X → Amb d)
      (hβ : ∀ x : fixedSites g B, ‖β x.val‖ ≤ diskRadius D.tests.σ ∧
        spinAt (D.centres V x.val : Amb (d+1)) (e x.val) (β x.val) = (c x : Amb (d+1)))
      (hfix : P.fixed t = fun p => β p.1 p.2) :
      (P.law t).real (projT P.T P.O ⁻¹' J) =
        ((pinnedLaw B D.φ D.tests D.b D.incoming.U D.centres D.Z V c).map read).real E := by
    unfold Path.law
    rw [hfix]
    refine diskLaw_real_eq H Dd ht hb hF hστ hAB c β hβ (hw c hc).1
      (P.T ∪ P.O) hfree _ ((projT P.T P.O).continuous.measurable hJm) E hE fun y _ q hq => ?_
    have h1 : spins' (projT P.T P.O y) =
        coe' fun x : freeSites g A => q ⟨x.val, freeSites_mono hAB x.property⟩ := by
      funext x
      exact (hq ⟨x.val, freeSites_mono hAB x.property⟩).symm
    change spins' (projT P.T P.O y) ∈ coe' '' E ↔ _
    rw [h1, hcoei.mem_set_image]
  have h0 : P.fixed 0 = cv := by
    change cv + (0 : ℝ) • GluedCovariance.siteIns z.val v = cv
    rw [zero_smul, add_zero]
  have h1 : P.fixed 1 = cv' := by
    change cv + (1 : ℝ) • GluedCovariance.siteIns z.val v = cv'
    rw [one_smul, hmove]
  have hPN : ∀ k : g.X, ∑ l : g.X, P.half k l ≤ N := hrow
  have hbound := P.abs_law_sub_le N hPN hJm
  rw [htime 1 a' ha' α' hα' h1, htime 0 a ha α hα h0, abs_sub_comm, hsum] at hbound
  refine hbound.trans ?_
  have hPb : P.b = D.b := hb
  have hPt : P.total N = Dd.total N := rfl
  have hv1 : ‖P.v‖ ≤ 1 := by
    have h2 := (hα z).1
    have h3 := (hα' z).1
    change ‖α' z.val - α z.val‖ ≤ 1
    refine (norm_sub_le _ _).trans ?_
    linarith
  rw [hPb, hPt]
  refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => Real.exp_nonneg _)
  exact mul_le_of_le_one_right (mul_nonneg (Real.sqrt_nonneg _) htot) hv1

/-- The sum over the free sites of `A` by blocks. -/
private theorem sum_free_le {g : Grid} (hg : g.Legal) (A : Finset g.Y) (f : g.Y → ℝ)
    (hf : ∀ y, 0 ≤ f y) :
    ∑ x ∈ freeSites g A, f (g.index x) ≤ ((g.L : ℝ)+1)^2 * ∑ y ∈ A, f y := by
  have hmaps : ∀ x ∈ freeSites g A, g.index x ∈ A := fun x hx => by
    simpa [freeSites] using hx
  rw [← sum_fiberwise_of_maps_to hmaps, mul_sum]
  refine sum_le_sum fun y _ => ?_
  have h1 : ∑ x ∈ freeSites g A with g.index x = y, f (g.index x) =
      ((freeSites g A).filter fun x => g.index x = y).card * f y := by
    rw [sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2], sum_const, nsmul_eq_mul]
  rw [h1]
  refine mul_le_mul_of_nonneg_right ?_ (hf y)
  have h2 : (freeSites g A).filter (fun x => g.index x = y) ⊆ g.block y := by
    intro x hx
    unfold Grid.block
    exact mem_filter.mpr ⟨mem_univ x, (mem_filter.mp hx).2⟩
  exact_mod_cast (card_le_card h2).trans (CalPinnedBoundarySum.card_block_le g hg y)

/-- The derivative constants of the step may be replaced by one which bounds them. -/
private theorem stepRegular_const {R n : ℕ} [NeZero R] {τ rate b M' p Mm : ℝ} {M : ℕ → ℝ}
    {U : Config (Site R R) n → ℝ} {K : Matrix (Site R R) (Site R R) ℝ}
    (h : Pred.StepRegular τ rate b M M' p U K) (hM : ∀ m ≤ 8, M m ≤ Mm) :
    Pred.StepRegular τ rate b (fun _ => Mm) M' p U K := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun m hm1 hm8 I v hv q hq => ?_⟩
  obtain ⟨u, w⟩ := h.2.2.2 m hm1 hm8 I v hv q hq
  exact ⟨u.trans (mul_le_mul_of_nonneg_right (hM _ (by omega)) (Real.exp_pos _).le), w⟩

end SigmaModel.CalPinnedOneSite

namespace SigmaModel

open Compact Stiff Cal Finset CalPinnedOneSite DiskRepresentation

/-- **Changing the assignment at one fixed site** (P2:L4672–4691). -/
theorem CalPinnedOneSite.proof : CalPinnedOneSite.Stmt := by
  rintro ⟨kn, kL, kφ, kF, kκ, kh, kCL, kcsp, kη, kα, kA, kE, kcK, kM, kM', kp, kc, kB, kaP, kCc,
    kac, kC₁, kcρ, kρ⟩ hkn hφ _ hcsp _ hα _ _ _ hc hB haP _ _ _ _
  dsimp only at hkn hφ hcsp hα hc hB haP
  obtain ⟨d, rfl⟩ : ∃ d, kn = d + 1 := ⟨kn - 1, by omega⟩
  have hd : 2 ≤ d := by omega
  obtain ⟨vh, hvh, hcond⟩ := ChainConditional.proof d hd kφ hφ kα hα
  obtain ⟨trunc⟩ := CompactPassProfileExists.proof (1/32) (1/16) (by norm_num)
  obtain ⟨cstar, Cstar, hcs, hCs, hext⟩ :=
    CentreDiskExtension.proof d hd kc kB kaP vh hc hB haP hvh trunc
  obtain ⟨L₁, hL₁, hextL⟩ := hext kcsp hcsp
  obtain ⟨L₂, _, hgeo⟩ := CentreDiskExtension.centre_geometry (d+1) (by omega) kaP kB haP hB
  refine ⟨max L₁ L₂, by omega, ?_⟩
  intro L hL _ core hcore hcL hNoise kpen ζ _ _ _ _
  simp only [Cal.RuleCore.starred, Prod.mk.injEq] at hcore
  obtain ⟨hcn, rfl, -, -, rfl, -, rfl, -, -, -, rfl, rfl, rfl⟩ := hcore
  by_cases hpos : (∀ m, 0 < core.M m) ∧ 0 < core.M' ∧ 0 < core.p ∧ 0 < core.Cc ∧ 0 < core.ac ∧
    8 ≤ (L : ℝ) * core.csp
  swap
  · refine ⟨1, one_pos, fun τ _ _ => ⟨1, one_pos, fun r hr hv => ?_⟩⟩
    refine absurd ?_ hpos
    subst hr
    obtain ⟨-, -, -, -, -, v6, -, v8, v9, v10, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, v26,
      v27, -⟩ := hv
    refine ⟨v8, v9, v10, v26, v27, ?_⟩
    rw [← hcL]
    refine v6.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    exact (min_le_right _ _).trans (min_le_left _ _)
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hpos
  obtain ⟨Mm, hMm⟩ : ∃ t, t = ∑ m ∈ range 9, core.M m := ⟨_, rfl⟩
  have hMm0 : 0 < Mm := hMm ▸ sum_pos (fun m _ => p1 m) ⟨0, by simp⟩
  have hMle : ∀ m ≤ 8, core.M m ≤ Mm := fun m hm => hMm ▸
    single_le_sum (f := core.M) (fun k _ => (p1 k).le) (mem_range.mpr (by omega))
  obtain ⟨τ₁, σ₁, hτ₁, hσ₁, _, hext'⟩ := hextL L (by omega) p6 Mm core.M' core.p core.Cc core.ac
    hMm0 p2 p3 p4 p5
  obtain ⟨C₂, τ₂, hC₂, hτ₂, hgeom⟩ := hgeo core.Cc core.ac p4 p5
  refine ⟨min τ₁ (min τ₂ (min (1/4) (1 / (4 * (C₂+1))))),
    lt_min hτ₁ (lt_min hτ₂ (lt_min (by norm_num) (by positivity))), fun τ hτ hττ => ?_⟩
  refine ⟨min σ₁ (1/128) * τ, mul_pos (lt_min hσ₁ (by norm_num)) hτ, ?_⟩
  intro r hr hv _ _ _ hrτ hrσ hδ hkδ
  subst hr hrτ
  have hrn : r.n = d + 1 := hcn
  have hrL : r.L = L := hcL
  have htv : r.t.Valid := hv.2.2.2.2.1
  have hσ : 0 < r.t.σ := htv.2.2.2.2.2.2.2.2.2.2.1
  have hmv : 1 ≤ r.Cmove ∧ 0 < r.cDrop ∧ 0 < r.cPath := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      -, -, v32, v33, v34, -⟩ := hv
    exact ⟨v32, v33, v34⟩
  have hττ₁ : r.t.τ ≤ τ₁ := hττ.trans (min_le_left _ _)
  have hττ₂ : r.t.τ ≤ τ₂ := hττ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hτ4 : r.t.τ ≤ 1/4 := hττ.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hCτ : C₂ * r.t.τ ≤ 1/4 := by
    have h : r.t.τ ≤ 1 / (4 * (C₂ + 1)) := hττ.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith
  have hστ : r.t.σ ≤ r.t.τ / 128 := by
    refine hrσ.trans ((mul_le_mul_of_nonneg_right (min_le_right _ _) hτ.le).trans_eq ?_)
    ring
  have hrad : ConditionalRadii r.t τ₁ σ₁ :=
    ⟨hτ, hττ₁, hσ, hrσ.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hτ.le), hδ, hkδ⟩
  obtain ⟨Ch, ch, b₀, hCh, hch, -, hcond⟩ := hcond r.Cmove r.Pmove r.cDrop r.cPath r.s₀ hmv.1
    hmv.2.1 hmv.2.2
  obtain ⟨b₁, _, hext'⟩ := hext' r.t htv hrad r.j r.Ader Ch ch hCh hch
  -- the constants of the conclusion
  obtain ⟨rate, hrate⟩ : ∃ t, t = DelResidualBridge.covRate cstar Cstar := ⟨_, rfl⟩
  have hrate0 : 0 < rate := hrate ▸ DelResidualBridge.covRate_pos hcs hCs
  obtain ⟨N, hN, hNsum⟩ := CalPinnedBoundarySum.sum_exp_index_le L (a := rate / 2) (by positivity)
  obtain ⟨CK, hCK⟩ : ∃ t, t = 2 * (L : ℝ)^2 / cstar * Real.exp (8 * rate) := ⟨_, rfl⟩
  obtain ⟨CM, hCM⟩ : ∃ t, t = Cstar * Real.exp (8 * cstar) := ⟨_, rfl⟩
  have hL0 : 0 < (L : ℝ) := by
    have : 0 < L := by omega
    exact_mod_cast this
  have hCK0 : 0 < CK := by
    rw [hCK]
    positivity
  have hCM0 : 0 < CM := hCM ▸ mul_pos hCs (Real.exp_pos _)
  obtain ⟨C, hC⟩ : ∃ t, t = Real.sqrt (CK * N) * CM * (1 + CK * CM * N^2) * ((L : ℝ)+1)^2 :=
    ⟨_, rfl⟩
  have hC0 : 0 < C := by
    have h1 : 0 < Real.sqrt (CK * N) := Real.sqrt_pos.mpr (mul_pos hCK0 hN)
    rw [hC]
    positivity
  obtain ⟨H₁, -, hkernel⟩ := CalPinnedKernel.proof r hv
  refine ⟨C, rate / 2, hC0, by positivity, max 1 (max b₀ (max (r.t.τ^2)⁻¹ (max b₁ H₁))),
    le_max_left _ _, ?_⟩
  intro s hs D hH hin i
  dsimp only
  intro V hV A B _ hAB a a' ha ha' z hz
  simp only [max_le_iff] at hH
  obtain ⟨hH1, hHb₀, hHτ, hHb₁, hHH₁⟩ := hH
  have hk := hkernel s hs D hHH₁ hin i
  dsimp only at hk
  obtain ⟨K, -, hk⟩ := hk B
  obtain ⟨sn, sL, sH, sβ, sD₀, sR, smesh⟩ := s
  obtain rfl : sn = d + 1 := hin.1.trans hrn
  obtain ⟨-, hsL, -, -, -, -, hh, hl, ho, hcl, hsym, hgd, radius, hst⟩ := hin
  have hb : sH ≤ D.b i.val := hcl.2.2.1 i.val i.isLt.le
  let g := (⟨d+1, sL, sH, sβ, sD₀, sR, smesh⟩ : Schedule).grid hs true i
  let := (D.steps true i).order
  let p := (D.steps true i).data
  obtain ⟨-, -, hstep, -⟩ := hh true
  obtain ⟨s1, s2, s3, -, s5, s6⟩ := hstep i
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, -, ⟨Sstar, hS⟩, -⟩ := ho true i
  obtain ⟨hreg, -⟩ := (hl i.castSucc).1 true
  have hAt : (g.A r.φ (D.incoming true i).K).transpose = g.A r.φ (D.incoming true i).K := by
    have hK : (D.incoming true i).K.transpose = (D.incoming true i).K := o2.1
    simp only [Grid.A, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose, hK]
  have hinput := ((hst true).2.1 i).incoming
  have hbD : b₀ ≤ p.b := hHb₀.trans (hb.trans_eq s5.symm)
  obtain ⟨W, w1, w2, w3, w4, w5, w6, hW⟩ := hcond r.t htv g o1 p (D.incoming true i)
    ((D.laws true).centres i) (D.allocation true i) (Schedule.trialRatio D.b i)
    hbD (hHτ.trans (hb.trans_eq s5.symm)) s1 s2 hinput (hsym.2.1 true i) s3
    (hgd true i.succ).1 r.c r.B r.aPred r.csp r.M' r.p r.Cc r.ac (fun _ => Mm) r.Ader r.j hc
    (by rw [show p.b = D.b i.val from s5]; exact stepRegular_const hreg hMle) o2 hAt o3 o4 o5 o6
    o7 ⟨Sstar, by rw [show p.b = D.b i.val from s5]; exact hS⟩
  have hWb : W.b = D.b i.val := w3.trans s5
  have hgL : g.L = L := hsL.trans hrL
  -- the conditional data with the profile of the disk extension
  obtain ⟨W', hW'def⟩ : ∃ W' : ConditionalData g d, W' = { W with trunc := trunc } := ⟨_, rfl⟩
  have e1 : W'.φ = r.φ := by rw [hW'def]; exact w1
  have e2 : W'.tests = r.t := by rw [hW'def]; exact w2
  have e3 : W'.b = D.b i.val := by rw [hW'def]; exact hWb
  have e4 : W'.incoming = D.incoming true i := by rw [hW'def]; exact w4
  have e5 : W'.centres = (D.laws true).centres i := by rw [hW'def]; exact w5
  have e6 : W'.Z = (D.laws true).Zstep i := by rw [hW'def]; exact w6.trans s6.symm
  have e7 : W'.trunc = trunc := by rw [hW'def]
  have hin' : W'.Input r.c r.B r.aPred r.csp r.M' r.p r.Cc r.ac Ch ch vh (fun _ => Mm)
      r.Ader r.j := by
    rw [hW'def]
    exact hW
  have hinput' := hin'
  obtain ⟨qg, qφ, qv, qprec, -, qstep, qbτ, ⟨Sstar', hcent⟩, qhist⟩ := hinput'
  obtain ⟨-, -, -, -, hPsum, hPred⟩ := qprec
  have hτ0 : 0 < r.t.τ := htv.2.2.2.2.1
  have hVτ : V ∈ chart r.t.τ :=
    CalReverseMGF.levelSupport_subset_chart (D := D) i.succ (hgd true i.succ).1 hV
  have hV2 : V ∈ chart (2 * r.t.τ) := fun bd => (hVτ bd).trans_le (by linarith)
  have hV4 : V ∈ chart (4 * W'.tests.τ) := by
    rw [e2]
    exact fun bd => (hVτ bd).trans_le (by linarith)
  have hcentre (x : g.X) : ‖(W'.centres V x : Amb (d+1)) - g.T W'.φ W'.incoming.K V x‖ ≤
      r.Cc * (r.t.τ ^ 2 * g.majorant r.ac V x + g.majorant r.ac V x ^ 2) := by
    have h := (hcent.2.2.2.2 V hV4 x).2.2
    rwa [e2] at h
  obtain ⟨hnear, -, hbond⟩ := hgeom g qg (by omega) W'.φ W'.incoming.K hPsum hPred r.t.τ hτ0
    hττ₂ V (fun bd => (hV2 bd).le) (fun x => (W'.centres V x : Amb (d+1))) hcentre
  obtain ⟨e, he⟩ := DelResidualBridge.exists_frames (d := d) (W'.centres V)
  have hb0 : 0 < W'.b := (inv_pos.mpr (pow_pos qv.2.2.2.2.1 2)).trans_le qbτ
  have hsetting : Setting W' V e := by
    refine DelResidualBridge.setting_of qg (by omega) qφ he qv ?_ ?_ hb0 hV4
      (fun x => (hnear x).trans hCτ) (fun x μ => ?_) qstep.1 ⟨Ch, ch, vh, hvh.le, qhist⟩
    · rw [e2]
      exact hτ4
    · rw [e2]
      exact hστ
    · rw [e2]
      exact hbond x μ
  have hframe : Stiff.IsFrame (fun x => (W'.centres V x : Amb (d+1))) (fun x => e x) :=
    fun x => ⟨by simp, ⟨e x, rfl⟩, he x⟩
  have hb₁ : b₁ ≤ W'.b := by
    rw [e3]
    exact hHb₁.trans hb
  obtain ⟨hEP, hrange, -⟩ := hext' g hgL W' e2 e7 hb₁ hin' V hV2 (fun x => e x) hframe
  obtain ⟨Hm, hHsym, hHb, hHm⟩ := hrange
  rw [← hgL] at hEP
  -- the data of the covariance bound
  have hσρ : diskRadius r.t.σ ≤ 2 * r.t.σ := DiskRepresentation.diskRadius_le_two_mul hσ.le
  let Dd : DiskData g d :=
    { tests := r.t
      b := D.b i.val
      cs := cstar
      Cs := Cstar
      F := centreExtension W' V (fun x => e x)
      H := Hm
      legal := qg
      valid := htv
      radius := by linarith
      sigma := by linarith
      b_pos := e3 ▸ hb0
      cs_pos := hcs
      Cs_pos := hCs
      block := GluedCovariance.BlockPotential.of_euclid hEP hHsym hHb
      moment := hHm }
  have hDrate : Dd.rate = rate := hrate.symm
  have hweights (c : Config (fixedSites g B) (d+1))
      (hc : pinnedAdmissible B W'.tests W'.centres V c) :
      Integrable (pinnedWeight B W'.φ W'.tests W'.b W'.incoming.U W'.centres W'.Z V c)
          (productUnif (freeSites g B) (d+1)) ∧
        0 < ∫ u, pinnedWeight B W'.φ W'.tests W'.b W'.incoming.U W'.centres W'.Z V c u
          ∂productUnif (freeSites g B) (d+1) := by
    rw [e2, e5] at hc
    have h := (hk V hV).1 c hc
    rw [e1, e2, e3, e4, e5, e6]
    exact ⟨h.1, h.2.1⟩
  have hstep := step_bound (D := W') (A := A) (B := B) hsetting Dd e2.symm e3.symm rfl
    (by rw [e2]; linarith) hAB a a' (by rw [e2, e5]; exact ha)
    (by rw [e2, e5]; exact ha') z hz hweights N (fun k => by
      rw [hDrate]
      exact hNsum g qg hgL (g.index k))
  rw [e1, e2, e3, e4, e5, e6, hDrate] at hstep
  refine hstep.trans ?_
  -- the constants
  have htot : Dd.total N * ((L : ℝ)+1)^2 = C := by
    have h1 : Dd.CK = CK := by
      rw [hCK]
      unfold DiskData.CK
      rw [hDrate, hgL]
    have h2 : Dd.CM = CM := hCM.symm
    rw [hC]
    unfold DiskData.total
    rw [h1, h2]
  have hb1 : 1 ≤ D.b i.val := hH1.trans hb
  have hsqrt : Real.sqrt (D.b i.val) ≤ D.b i.val := by
    refine Real.sqrt_le_iff.mpr ⟨zero_le_one.trans hb1, ?_⟩
    exact le_self_pow₀ hb1 two_ne_zero
  have htot0 : 0 ≤ Dd.total N := by
    have h1 := Dd.CK_pos.le
    have h2 := Dd.CM_pos.le
    unfold DiskData.total
    positivity
  have hsum := sum_free_le qg A
    (fun y => Real.exp (-(rate / 2) * siteDist (g.index z.val) y)) fun _ => Real.exp_nonneg _
  rw [hgL] at hsum
  have hcomm : ∑ y ∈ A, Real.exp (-(rate / 2) * siteDist (g.index z.val) y) =
      ∑ y ∈ A, Real.exp (-(rate / 2) * siteDist y (g.index z.val)) :=
    sum_congr rfl fun y _ => by rw [CompactHistoryInput.siteDist_comm]
  rw [hcomm] at hsum
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hsqrt htot0) hsum
    (sum_nonneg fun _ _ => Real.exp_nonneg _)
    (mul_nonneg (zero_le_one.trans hb1) htot0)).trans_eq ?_
  rw [← htot]
  ring

end SigmaModel
