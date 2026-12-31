module

public import SigmaModel.Proofs.Hist.JetInsertion.Weight
public import SigmaModel.Proofs.Hist.JetInsertion.Slots
public import SigmaModel.Proofs.Prob.MixedJets.Product
public import SigmaModel.Proofs.Prob.MixedJets.Exp

/-!
# HistoryJetInsertion: the jets of the normalizer as a sum over slots

The product rule and the exponential formula expand the jets of the weight of one collection.
Grouping the derivatives gives one term for each set of derivatives of the exponential, partition
of the others and injective choice of slots (P2:L2220–2232).
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist SigmaModel.LiftFlatScore Filter
open scoped Topology

namespace SigmaModel.HistoryJetInsertion

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n m : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n} (S : Setup d)

/-! ### Elementary jets -/

theorem subsetJet_empty (f : State X Y n → ℝ) (r : State X Y n) (I : Fin m → X ⊕ Y)
    (v : Fin m → Amb n) : subsetJet f r I v ∅ = f r := by
  rw [subsetJet_eq_iteratedFDeriv]
  have h : ∀ k, k = 0 → ∀ dirs : Fin k → Ambient X Y n,
      iteratedFDeriv ℝ k (ext f) (amb r) dirs = f r := by
    rintro k rfl dirs
    rw [iteratedFDeriv_zero_apply, ext_amb]
  exact h _ Finset.card_empty _

omit [DecidableEq X] [DecidableEq Y] in
/-- Unit configurations near that of a state belong to states near it. -/
theorem eventually_state {r : State X Y n} {O : Set (State X Y n)} (hO : O ∈ 𝓝 r) :
    ∀ᶠ y in 𝓝 (amb r), ∃ hy : y ∈ nonzero X Y n, stateOf y hy ∈ O := by
  obtain ⟨O', hsub, hO', hr⟩ := mem_nhds_iff.mp hO
  have hemb : Topology.IsEmbedding (amb : State X Y n → Ambient X Y n) := by
    refine (continuous_amb.isClosedEmbedding fun a b hab => ?_).isEmbedding
    rw [← stateOf_amb a, ← stateOf_amb b]
    congr 1
  obtain ⟨W, hW, hWe⟩ := hemb.isInducing.isOpen_iff.mp hO'
  have hopen : IsOpen (nonzero X Y n ∩ lift id ⁻¹' W) :=
    contDiffOn_lift_id.continuousOn.isOpen_inter_preimage isOpen_nonzero hW
  have hmem : amb r ∈ nonzero X Y n ∩ lift id ⁻¹' W := by
    refine ⟨amb_mem _, ?_⟩
    rw [Set.mem_preimage, lift_of_mem _ (amb_mem _), stateOf_amb]
    change r ∈ amb ⁻¹' W
    rw [hWe]
    exact hr
  refine mem_of_superset (hopen.mem_nhds hmem) fun y ⟨hy, hyW⟩ => ⟨hy, hsub ?_⟩
  rw [← hWe]
  rw [Set.mem_preimage, lift_of_mem _ hy] at hyW
  exact hyW

theorem subsetJet_congr {f g : State X Y n → ℝ} {r : State X Y n} (h : ∀ᶠ s in 𝓝 r, f s = g s)
    (I : Fin m → X ⊕ Y) (v : Fin m → Amb n) (A : Finset (Fin m)) :
    subsetJet f r I v A = subsetJet g r I v A := by
  have he : ext f =ᶠ[𝓝 (amb r)] ext g := by
    refine (eventually_state h).mono fun y ⟨hy, hs⟩ => ?_
    rw [ext_of_mem _ hy, ext_of_mem _ hy]
    exact hs
  rw [subsetJet_eq_iteratedFDeriv, subsetJet_eq_iteratedFDeriv,
    (he.iteratedFDeriv ℝ A.card).eq_of_nhds]

theorem subsetJet_one {r : State X Y n} (I : Fin m → X ⊕ Y) (v : Fin m → Amb n)
    {A : Finset (Fin m)} (hA : A.Nonempty) : subsetJet (fun _ => (1 : ℝ)) r I v A = 0 := by
  have he : ext (fun _ : State X Y n => (1 : ℝ)) =ᶠ[𝓝 (amb r)] fun _ => 1 := by
    refine eventuallyEq_of_mem (isOpen_nonzero.mem_nhds (amb_mem r)) fun y hy => ?_
    rw [ext_of_mem _ hy]
  rw [subsetJet_eq_iteratedFDeriv, (he.iteratedFDeriv ℝ A.card).eq_of_nhds,
    iteratedFDeriv_const_of_ne (Finset.card_pos.mpr hA).ne']
  rfl

theorem abs_subsetJet_le {f : State X Y n → ℝ} {r : State X Y n} {B : ℝ}
    (hf : JetAt 9 (ext f) (amb r) B) (I : Fin m → X ⊕ Y) (v : Fin m → Amb n)
    (hv : ∀ i, ‖v i‖ ≤ 1) {A : Finset (Fin m)} (hA : A.card ≤ 9) :
    |subsetJet f r I v A| ≤ B := by
  rw [subsetJet_eq_iteratedFDeriv, ← Real.norm_eq_abs]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (hf.norm_le _ hA)
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
  rw [Pi.norm_single]
  exact hv _

/-! ### Bounded functions -/

/-- A real function with a uniform bound on its absolute value. -/
@[expose] def Bdd {α : Type*} (f : α → ℝ) : Prop := ∃ M : ℝ, ∀ a, |f a| ≤ M

theorem bdd_mul {α : Type*} {f g : α → ℝ} (hf : Bdd f) (hg : Bdd g) :
    Bdd fun a => f a * g a := by
  obtain ⟨M, hM⟩ := hf
  obtain ⟨N, hN⟩ := hg
  refine ⟨M * N, fun a => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hM a) (hN a) (abs_nonneg _) ((abs_nonneg _).trans (hM a))

theorem bdd_sum {α ι : Type*} (s : Finset ι) {f : ι → α → ℝ} (h : ∀ i ∈ s, Bdd (f i)) :
    Bdd fun a => ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun a => by simp⟩
  | insert i s hi ih =>
    obtain ⟨M, hM⟩ := h i (Finset.mem_insert_self _ _)
    obtain ⟨N, hN⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    refine ⟨M + N, fun a => ?_⟩
    change |∑ j ∈ insert i s, f j a| ≤ M + N
    rw [Finset.sum_insert hi]
    exact (abs_add_le _ _).trans (add_le_add (hM a) (hN a))

theorem bdd_prod {α ι : Type*} (s : Finset ι) {f : ι → α → ℝ} (h : ∀ i ∈ s, Bdd (f i)) :
    Bdd fun a => ∏ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, fun a => by simp⟩
  | insert i s hi ih =>
    have h1 := bdd_mul (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
    simpa only [Finset.prod_insert hi] using h1

/-! ### The factors of one term -/

/-- The derivatives of the exponential factor. -/
@[expose] noncomputable def Setup.bell (I : Fin m → X ⊕ Y) (v : Fin m → Amb n)
    (γ : d.Collection) (A : Finset (Fin m)) : ℝ :=
  Real.exp (S.expo γ S.r₀) * ∑ Q : Finpartition A, ∏ K ∈ Q.parts,
    subsetJet (S.expo γ) S.r₀ I v K

/-- One term of the expansion, for a chosen set, partition and injective list of slots. -/
@[expose] noncomputable def Setup.term (I : Fin m → X ⊕ Y) (v : Fin m → Amb n)
    (E : Set d.Word) (A : Finset (Fin m)) (Q : Finpartition (Finset.univ \ A))
    (s : Q.parts ↪ J) (γ : d.Collection) : ℝ :=
  (cnd E).indicator (fun γ => S.bell I v γ A *
    ((∏ K : Q.parts, subsetJet (slotW d (γ (s K))) S.r₀ I v K.1) *
      ∏ j ∈ Finset.univ \ Finset.univ.map s, slotW d (γ j) S.r₀)) γ

/-- The product rule and the exponential formula for one collection. -/
theorem Setup.subsetJet_gfun (γ : d.Collection) (I : Fin m → X ⊕ Y) (v : Fin m → Amb n) :
    subsetJet (S.gfun γ) S.r₀ I v Finset.univ =
      ∑ A ∈ (Finset.univ : Finset (Fin m)).powerset,
        S.bell I v γ A * ∑ Q : Finpartition (Finset.univ \ A), ∑ s : Q.parts ↪ J,
          (∏ K : Q.parts, subsetJet (slotW d (γ (s K))) S.r₀ I v K.1) *
            ∏ j ∈ Finset.univ \ Finset.univ.map s, slotW d (γ j) S.r₀ := by
  classical
  set f : Option J → (Fin m → ℝ) → ℝ := fun o =>
    Option.elim o (Real.exp ∘ slice (S.expo γ) S.r₀ I v) (fun j => slice (slotW d (γ j)) S.r₀ I v)
    with hf
  have hexpo := S.contDiffOn_ext_expo γ
  have hslot : ∀ j, ContDiffOn ℝ (⊤ : ℕ∞) (ext (slotW d (γ j))) (nonzero X Y n) :=
    fun j => S.contDiffOn_ext_slotW (γ j)
  have hsm : ∀ (o : Option J) (k : ℕ), ContDiffAt ℝ k (f o) 0 := by
    intro o k
    cases o with
    | none => exact (contDiffAt_slice hexpo _ _ _ _).exp
    | some j => exact contDiffAt_slice (hslot j) _ _ _ _
  have heq : slice (S.gfun γ) S.r₀ I v =ᶠ[𝓝 0] fun t => ∏ o, f o t := by
    have h0 : ∀ᶠ t in 𝓝 (0 : Fin m → ℝ), amb S.r₀ + sliceMap I v t ∈ nonzero X Y n := by
      refine (continuous_const.add (sliceMap I v).continuous).continuousAt.preimage_mem_nhds
        (isOpen_nonzero.mem_nhds ?_)
      change amb S.r₀ + sliceMap I v 0 ∈ nonzero X Y n
      rw [map_zero, add_zero]
      exact amb_mem _
    refine h0.mono fun t ht => ?_
    change ext (S.gfun γ) (amb S.r₀ + sliceMap I v t) = ∏ o, f o t
    rw [S.ext_gfun γ ht, Fintype.prod_option]
    rfl
  have hval : ∀ (o : Option J) (B : Finset (Fin m)), probMixedJet B (f o) 0 =
      Option.elim o (S.bell I v γ B) (fun j => subsetJet (slotW d (γ j)) S.r₀ I v B) := by
    intro o B
    cases o with
    | some j => exact (subsetJet_eq_probMixedJet (hslot j) _ _ _ _).symm
    | none =>
      change probMixedJet B (Real.exp ∘ slice (S.expo γ) S.r₀ I v) 0 = S.bell I v γ B
      rw [ProbMixedExp.proof (Fin m) B _ 0 (contDiffAt_slice hexpo _ _ _ _)]
      have h0 : slice (S.expo γ) S.r₀ I v 0 = S.expo γ S.r₀ := by
        unfold slice
        rw [map_zero, add_zero, ext_amb]
      rw [h0]
      unfold Setup.bell
      exact congrArg _ (Finset.sum_congr rfl fun Q _ => Finset.prod_congr rfl fun K _ =>
        (subsetJet_eq_probMixedJet hexpo _ _ _ _).symm)
  have h1 : subsetJet (S.gfun γ) S.r₀ I v Finset.univ =
      probMixedJet Finset.univ (fun t => ∏ o, f o t) 0 := by
    rw [subsetJet_eq_probMixedJet (S.contDiffOn_ext_gfun γ)]
    unfold probMixedJet
    rw [(heq.iteratedFDeriv ℝ _).eq_of_nhds]
  rw [h1, ProbMixedProduct.proof (Fin m) (Option J) Finset.univ f 0 (fun o => hsm o _)]
  set e : (↥(Finset.univ : Finset (Fin m)) → Option J) ≃ (Fin m → Option J) :=
    Equiv.arrowCongr (Equiv.subtypeUnivEquiv Finset.mem_univ) (Equiv.refl _) with he
  rw [← Equiv.sum_comp e.symm]
  rw [← sum_assignments_eq_sum_slots (fun A => S.bell I v γ A)
    (fun j K => subsetJet (slotW d (γ j)) S.r₀ I v K) |>.trans
    (Finset.sum_congr rfl fun A _ => by simp only [subsetJet_empty])]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hfil : ∀ o : Option J, (Finset.univ.filter fun j =>
      ∃ h : j ∈ (Finset.univ : Finset (Fin m)), e.symm a ⟨j, h⟩ = o) =
      Finset.univ.filter fun j => a j = o := by
    intro o
    refine Finset.filter_congr fun j _ => ?_
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨Finset.mem_univ _, h⟩⟩
  simp only [hfil, hval, Fintype.prod_option, Option.elim_none, Option.elim_some]

/-! ### Bounds and measurability -/

theorem Setup.bdd_expo : Bdd fun γ : d.Collection => S.expo γ S.r₀ := by
  obtain ⟨B, _, h⟩ := S.jetAt_ext_expo
  refine ⟨B, fun γ => ?_⟩
  have h0 := (h γ _ ⟨S.r₀, rfl⟩).norm_le 0 (Nat.zero_le _)
  rwa [norm_iteratedFDeriv_zero, ext_amb, Real.norm_eq_abs] at h0

theorem Setup.bdd_subsetJet_expo (I : Fin m → X ⊕ Y) (v : Fin m → Amb n)
    (hv : ∀ i, ‖v i‖ ≤ 1) (hm : m ≤ 9) (K : Finset (Fin m)) :
    Bdd fun γ : d.Collection => subsetJet (S.expo γ) S.r₀ I v K := by
  obtain ⟨B, _, h⟩ := S.jetAt_ext_expo
  exact ⟨B, fun γ => abs_subsetJet_le (h γ _ ⟨S.r₀, rfl⟩) I v hv
    ((Finset.card_le_univ K).trans (by simpa using hm))⟩

include S in
theorem Setup.bdd_subsetJet_slotW (I : Fin m → X ⊕ Y) (v : Fin m → Amb n)
    (hv : ∀ i, ‖v i‖ ≤ 1) (hm : m ≤ 9) (r : State X Y n) (K : Finset (Fin m)) :
    Bdd fun x : Unit ⊕ d.Word => subsetJet (slotW d x) r I v K := by
  obtain ⟨B, _, h⟩ := S.jetAt_ext_slotW
  exact ⟨B, fun x => abs_subsetJet_le (h x _ ⟨r, rfl⟩) I v hv
    ((Finset.card_le_univ K).trans (by simpa using hm))⟩

theorem Setup.bdd_bell (I : Fin m → X ⊕ Y) (v : Fin m → Amb n)
    (hv : ∀ i, ‖v i‖ ≤ 1) (hm : m ≤ 9) (A : Finset (Fin m)) :
    Bdd fun γ : d.Collection => S.bell I v γ A := by
  obtain ⟨M, hM⟩ := S.bdd_expo
  refine bdd_mul ⟨Real.exp M, fun γ => ?_⟩
    (bdd_sum _ fun Q _ => bdd_prod _ fun K _ => S.bdd_subsetJet_expo I v hv hm K)
  rw [Real.abs_exp]
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hM γ))

include S in
theorem Setup.measurable_subsetJet_slotW (I : Fin m → X ⊕ Y) (v : Fin m → Amb n)
    (r : State X Y n) (K : Finset (Fin m)) :
    Measurable fun x : Unit ⊕ d.Word => subsetJet (slotW d x) r I v K := by
  simp only [subsetJet_eq_iteratedFDeriv]
  refine measurable_iteratedFDeriv_param (f := fun x => ext (slotW d x)) isOpen_nonzero
    (fun x => S.contDiffOn_ext_slotW x) (fun y hy => ?_) _ _ (amb_mem r)
  simp only [ext_of_mem _ hy]
  exact S.measurable_slotW _

theorem Setup.measurable_bell (I : Fin m → X ⊕ Y) (v : Fin m → Amb n) (A : Finset (Fin m)) :
    Measurable fun γ : d.Collection => S.bell I v γ A := by
  refine (S.measurable_expo _).exp.mul (Finset.measurable_sum _ fun Q _ =>
    Finset.measurable_prod _ fun K _ => ?_)
  simp only [subsetJet_eq_iteratedFDeriv]
  refine measurable_iteratedFDeriv_param (f := fun γ => ext (S.expo γ)) isOpen_nonzero
    (fun γ => S.contDiffOn_ext_expo γ) (fun y hy => ?_) _ _ (amb_mem S.r₀)
  simp only [ext_of_mem _ hy]
  exact S.measurable_expo _

theorem Setup.measurable_term (I : Fin m → X ⊕ Y) (v : Fin m → Amb n) {E : Set d.Word}
    (hE : MeasurableSet E) (A : Finset (Fin m)) (Q : Finpartition (Finset.univ \ A))
    (s : Q.parts ↪ J) : Measurable (S.term I v E A Q s) := by
  refine ((S.measurable_bell I v A).mul (Measurable.mul ?_ ?_)).indicator (measurableSet_cnd hE)
  · exact Finset.measurable_prod _ fun K _ =>
      (S.measurable_subsetJet_slotW I v _ _).comp (measurable_pi_apply (s K))
  · exact Finset.measurable_prod _ fun j _ =>
      (S.measurable_slotW _).comp (measurable_pi_apply j)

theorem Setup.bdd_term (I : Fin m → X ⊕ Y) (v : Fin m → Amb n) (hv : ∀ i, ‖v i‖ ≤ 1)
    (hm : m ≤ 9) (E : Set d.Word) (A : Finset (Fin m)) (Q : Finpartition (Finset.univ \ A))
    (s : Q.parts ↪ J) : Bdd (S.term I v E A Q s) := by
  have h : Bdd fun γ => S.bell I v γ A *
      ((∏ K : Q.parts, subsetJet (slotW d (γ (s K))) S.r₀ I v K.1) *
        ∏ j ∈ Finset.univ \ Finset.univ.map s, slotW d (γ j) S.r₀) := by
    refine bdd_mul (S.bdd_bell I v hv hm A) (bdd_mul (bdd_prod _ fun K _ => ?_)
      (bdd_prod _ fun j _ => ?_))
    · obtain ⟨M, hM⟩ := S.bdd_subsetJet_slotW I v hv hm S.r₀ K.1
      exact ⟨M, fun γ => hM (γ (s K))⟩
    · obtain ⟨M, hM⟩ := S.bdd_subsetJet_slotW I v hv hm S.r₀ ∅
      refine ⟨M, fun γ => ?_⟩
      have := hM (γ j)
      simp only [subsetJet_empty] at this
      exact this
  obtain ⟨M, hM⟩ := h
  refine ⟨M, fun γ => ?_⟩
  unfold Setup.term
  rw [← Real.norm_eq_abs]
  exact (norm_indicator_le_norm_self _ _).trans (by rw [Real.norm_eq_abs]; exact hM γ)

/-- A term vanishes unless every chosen slot is occupied. -/
theorem Setup.term_eq_indicator (I : Fin m → X ⊕ Y) (v : Fin m → Amb n) (E : Set d.Word)
    (A : Finset (Fin m)) (Q : Finpartition (Finset.univ \ A)) (s : Q.parts ↪ J) :
    S.term I v E A Q s =
      {γ : d.Collection | ∀ K, γ (s K) ∈ Set.range Sum.inr}.indicator (S.term I v E A Q s) := by
  funext γ
  by_cases hγ : γ ∈ {γ : d.Collection | ∀ K, γ (s K) ∈ Set.range Sum.inr}
  · rw [Set.indicator_of_mem hγ]
  rw [Set.indicator_of_notMem hγ]
  obtain ⟨K, hK⟩ := not_forall.mp hγ
  have h0 : subsetJet (slotW d (γ (s K))) S.r₀ I v K.1 = 0 := by
    rcases hj : γ (s K) with u | g
    · exact subsetJet_one I v (Q.nonempty_of_mem_parts K.2)
    · exact absurd ⟨g, hj.symm⟩ hK
  unfold Setup.term
  refine Set.indicator_apply_eq_zero.mpr fun _ => ?_
  rw [Finset.prod_eq_zero (Finset.mem_univ K) h0, zero_mul, mul_zero]

/-- The jets of the normalizer as a sum of integrals of terms. -/
theorem Setup.subsetJet_Z_eq_sum {E : Set d.Word} (hE : MeasurableSet E)
    [IsFiniteMeasure (collectionReference (rules := d.rules) (budget := d.budget) d.cap)]
    (I : Fin m → X ⊕ Y) (v : Fin m → Amb n) (hv : ∀ i, ‖v i‖ ≤ 1) (hm : m ≤ 9) :
    subsetJet (d.Z E) S.r₀ I v Finset.univ =
      ∑ A ∈ (Finset.univ : Finset (Fin m)).powerset,
        ∑ Q : Finpartition (Finset.univ \ A), ∑ s : Q.parts ↪ J,
          ∫ γ, S.term I v E A Q s γ
            ∂collectionReference (rules := d.rules) (budget := d.budget) d.cap := by
  classical
  set μ := collectionReference (rules := d.rules) (budget := d.budget) d.cap with hμ
  have hint : ∀ A Q s, Integrable (S.term I v E A Q s) μ := by
    intro A Q s
    obtain ⟨M, hM⟩ := S.bdd_term I v hv hm E A Q s
    exact Integrable.of_bound (S.measurable_term I v hE A Q s).aestronglyMeasurable M
      (Eventually.of_forall fun γ => by rw [Real.norm_eq_abs]; exact hM γ)
  have hpt : ∀ γ, (cnd E).indicator (fun γ => subsetJet (S.gfun γ) S.r₀ I v Finset.univ) γ =
      ∑ A ∈ (Finset.univ : Finset (Fin m)).powerset,
        ∑ Q : Finpartition (Finset.univ \ A), ∑ s : Q.parts ↪ J, S.term I v E A Q s γ := by
    intro γ
    unfold Setup.term
    by_cases hγ : γ ∈ cnd E
    · simp only [Set.indicator_of_mem hγ]
      rw [S.subsetJet_gfun]
      simp only [Finset.mul_sum]
    · simp only [Set.indicator_of_notMem hγ, Finset.sum_const_zero]
  rw [S.subsetJet_Z hE I v hm, ← hμ, integral_congr_ae (Eventually.of_forall hpt),
    integral_finsetSum _ fun A _ => integrable_finsetSum _ fun Q _ =>
      integrable_finsetSum _ fun s _ => hint A Q s]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [integral_finsetSum _ fun Q _ => integrable_finsetSum _ fun s _ => hint A Q s]
  exact Finset.sum_congr rfl fun Q _ => integral_finsetSum _ fun s _ => hint A Q s

end SigmaModel.HistoryJetInsertion
