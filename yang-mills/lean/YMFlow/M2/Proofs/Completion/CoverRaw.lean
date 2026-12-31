module

public import YMFlow.M2.Proofs.Completion.Fam
import YMFlow.Lib.LatticeSym.LatticeSym01
import YMFlow.Lib.Misc.Misc04
public import YMFlow.Lib.Misc.Misc09
public import YMFlow.Lib.OneStep.OneStep02
public import YMFlow.Lib.OneStep.OneStep04
import YMFlow.Lib.OneStep.OneStep06
import YMFlow.Lib.OneStep.OneStep09

/-!
# The cover forms of the raw family

`D^k W₀(1) = 0` for `k < l` and `D^l W₀(1) = F` (06:440-442): the derivative form of the translate of
a term at the flat field is `0` below the order `l`, and at the order `l` it is the sum over the
permutations of `(1/l!) 𝓕(p_1,…,p_l)[(curl A_1)(p_1), …]` with the fields `A_i` concentrated at
the links. Summed over the translates and the tuples this is the sum over all tuples of plaquettes,
`(1/l!) Σ_σ 𝓕(curl A_σ1, …) = (1/l!) Σ_σ F(e_σ1, …)[…] = F(e_1, …)[…]` by the factorisation and the
symmetry of `F`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.Completion

open YMFlow
open scoped ENNReal NNReal ContDiff

variable {N l : ℕ} [NeZero l]

/-- `e - x`. -/
def lsub (x : Pt ℤ) (e : Link ℤ) : Link ℤ := (e.1 - x, e.2)

omit [NeZero l] in
theorem tl_lsub (x : Pt ℤ) (e : Link ℤ) : Lib.Misc.tl x (lsub x e) = e := by
  simp [Lib.Misc.tl, lsub]

/-- The derivative forms of the translates of the raw family, term by term. -/
theorem sm_rawFam_apply (𝓕 : PForm N l) (k : ℕ) (es : Fin k → Link ℤ)
    (t : Pt ℤ × Finset (Link ℤ)) (Z : Fin k → Lie N) :
    Lib.OneStep.sm (rawFam 𝓕) k es t Z =
      ∑ ps ∈ tuples t.2, derivForm (term 𝓕 ps) t.2 k (fun i => lsub t.1 (es i)) Z := by
  unfold Lib.OneStep.sm
  have hd : ∀ ps ∈ tuples t.2, DependsOn (term 𝓕 ps) (t.2 : Set (Link ℤ)) := fun ps hps => by
    rw [← (mem_tuples.1 hps).2]; exact term_dep 𝓕 ps
  have hcd : ∀ ps ∈ tuples t.2, ContDiffAt ℝ k
      (chart ((fun ps U => term 𝓕 ps (translate t.1 U)) ps) (shiftLinks t.1 t.2) 1) 0 :=
    fun ps hps => (Lib.OneStep.isCk_translate t.1 (hd ps hps) (term_smooth 𝓕 ps t.2) 1).of_le
      (by exact_mod_cast le_top)
  have key := Lib.OneStep.derivForm_comb (tuples t.2) (fun ps U => term 𝓕 ps (translate t.1 U)) 1
    (shiftLinks t.1 t.2) k es hcd
  have e1 : (fun U => rawFam 𝓕 t.2 (translate t.1 U)) =
      fun V => 1 * ∑ ps ∈ tuples t.2, term 𝓕 ps (translate t.1 V) := by
    funext V; rw [one_mul]; rfl
  have h1 : derivForm (fun U => rawFam 𝓕 t.2 (translate t.1 U)) (shiftLinks t.1 t.2) k es =
      (1 : ℝ) • ∑ ps ∈ tuples t.2,
        derivForm (fun U => term 𝓕 ps (translate t.1 U)) (shiftLinks t.1 t.2) k es := by
    rw [e1]; exact key
  rw [h1, one_smul, sum_apply]
  refine Finset.sum_congr rfl fun ps hps => ?_
  have := Lib.OneStep.derivForm_translate t.1 (hd ps hps) k (fun i => lsub t.1 (es i)) Z
  simp only [tl_lsub] at this
  exact this

theorem sm_rawFam_lt (𝓕 : PForm N l) (k : ℕ) (hk : k < l) (es : Fin k → Link ℤ)
    (t : Pt ℤ × Finset (Link ℤ)) : Lib.OneStep.sm (rawFam 𝓕) k es t = 0 := by
  ext Z
  rw [sm_rawFam_apply]
  simp [derivForm_term_lt 𝓕 _ _ k hk]

/-- Below the order `l` the cover forms of the raw family vanish. -/
theorem coverForm_rawFam_lt (𝓕 : PForm N l) (k : ℕ) (hk1 : 1 ≤ k) (hk : k < l) :
    coverForm (rawFam 𝓕) k hk1 = 0 := by
  funext es
  rw [Lib.OneStep.coverForm_eq]
  simp [sm_rawFam_lt 𝓕 k hk]

/-! ## The order `l` -/

theorem sm_rawFam_top (𝓕 : PForm N l) (es : Fin l → Link ℤ) (t : Pt ℤ × Finset (Link ℤ))
    (Z : Fin l → Lie N) :
    Lib.OneStep.sm (rawFam 𝓕) l es t Z = ∑ ps ∈ tuples t.2, topVal 𝓕 ps (fun i => lsub t.1 (es i)) Z := by
  rw [sm_rawFam_apply]
  refine Finset.sum_congr rfl fun ps hps => ?_
  exact derivForm_term_top 𝓕 ps t.2 (le_of_eq (mem_tuples.1 hps).2) _ Z

omit [NeZero l] in
theorem atL_lsub (x : Pt ℤ) (e : Link ℤ) (Y : Lie N) :
    atL (lsub x e) Y = translate x (atL e Y) := by
  funext f
  simp only [atL, translate, lsub, Pi.single_apply, Prod.ext_iff, eq_sub_iff_add_eq]

omit [NeZero l] in
theorem curl_translate {M : Type} [AddCommGroup M] (A : Field ℤ M) (x : Pt ℤ) (q : Plaq ℤ) :
    curl (translate x A) q = curl A (q.shift x) := by
  simp only [curl, translate, Plaq.shift, add_right_comm q.1 x]

omit [NeZero l] in
theorem shiftT_shiftT (x y : Pt ℤ) (ps : Fin l → Plaq ℤ) : Lib.OneStep.shiftT y (Lib.OneStep.shiftT x ps) = Lib.OneStep.shiftT (x + y) ps := by
  funext i
  simp only [Lib.OneStep.shiftT, Plaq.shift, add_assoc]

omit [NeZero l] in
theorem shiftT_zero (ps : Fin l → Plaq ℤ) : Lib.OneStep.shiftT 0 ps = ps := by
  funext i
  simp [Lib.OneStep.shiftT, Plaq.shift]

omit [NeZero l] in
theorem topVal_shift (𝓕 : PForm N l) (h𝓕 : 𝓕.TransInv) (ps : Fin l → Plaq ℤ) (x : Pt ℤ)
    (es : Fin l → Link ℤ) (Z : Fin l → Lie N) :
    topVal 𝓕 ps (fun i => lsub x (es i)) Z = topVal 𝓕 (Lib.OneStep.shiftT x ps) es Z := by
  unfold topVal termM Lib.OneStep.shiftT
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [h𝓕 x ps]
  simp only [atL_lsub, curl_translate]

omit [NeZero l] in
theorem topVal_ne_zero (𝓕 : PForm N l) (qs : Fin l → Plaq ℤ) (es : Fin l → Link ℤ)
    (Z : Fin l → Lie N) (h : topVal 𝓕 qs es Z ≠ 0) (i : Fin l) :
    qs i ∈ plaqAround (Finset.univ.image es) := by
  obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  by_contra hi
  apply hσ
  have : curl (atL (es (σ i)) (Z (σ i))) (qs i) = 0 :=
    curl_atL_eq_zero _ _ _ fun k hk => hi (mem_plaqAround_of
      ⟨k, by rw [hk]; exact Finset.mem_image_of_mem es (Finset.mem_univ _)⟩)
  exact (termM 𝓕 qs).map_coord_zero i this

/-- The tuples around the links `es`. -/
def Qs (es : Fin l → Link ℤ) : Finset (Fin l → Plaq ℤ) :=
  Fintype.piFinset fun _ => plaqAround (Finset.univ.image es)

/-- The translate and the set of links of a tuple. -/
def phi (qs : Fin l → Plaq ℤ) : Pt ℤ × Finset (Link ℤ) :=
  ((qs 0).1, termLinks (Lib.OneStep.shiftT (-(qs 0).1) qs))

theorem sum_tuples_eq (𝓕 : PForm N l) (h𝓕 : 𝓕.TransInv) (es : Fin l → Link ℤ)
    (t : Pt ℤ × Finset (Link ℤ)) (Z : Fin l → Lie N) :
    ∑ ps ∈ tuples t.2, topVal 𝓕 ps (fun i => lsub t.1 (es i)) Z =
      ∑ qs ∈ (Qs es).filter (fun qs => t = phi qs), topVal 𝓕 qs es Z := by
  refine Finset.sum_bij_ne_zero (fun ps _ _ => Lib.OneStep.shiftT t.1 ps) ?_ ?_ ?_ ?_
  · intro ps hps hne
    rw [topVal_shift 𝓕 h𝓕] at hne
    obtain ⟨h0, h2⟩ := mem_tuples.1 hps
    refine Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 (topVal_ne_zero 𝓕 _ es Z hne), ?_⟩
    have hx : (Lib.OneStep.shiftT t.1 ps 0).1 = t.1 := by simp [Lib.OneStep.shiftT, Plaq.shift, h0]
    unfold phi
    rw [hx, shiftT_shiftT, add_neg_cancel, shiftT_zero, h2]
  · intro ps _ _ ps' _ _ h
    funext i
    have := congrFun h i
    simp only [Lib.OneStep.shiftT, Plaq.shift, Prod.mk.injEq, add_left_inj] at this
    exact Prod.ext this.1 this.2
  · intro qs hqs hne
    obtain ⟨-, ht⟩ := Finset.mem_filter.1 hqs
    have hx : t.1 = (qs 0).1 := by rw [ht]; rfl
    have hX : t.2 = termLinks (Lib.OneStep.shiftT (-(qs 0).1) qs) := by rw [ht]; rfl
    have hback : Lib.OneStep.shiftT t.1 (Lib.OneStep.shiftT (-(qs 0).1) qs) = qs := by
      rw [shiftT_shiftT, hx, neg_add_cancel, shiftT_zero]
    refine ⟨Lib.OneStep.shiftT (-(qs 0).1) qs, mem_tuples.2 ⟨?_, hX.symm⟩, ?_, hback⟩
    · simp [Lib.OneStep.shiftT, Plaq.shift]
    · rw [topVal_shift 𝓕 h𝓕, hback]; exact hne
  · intro ps _ _
    exact topVal_shift 𝓕 h𝓕 ps t.1 es Z

/-- The cover form of order `l` of the raw family, as a finite sum over tuples. -/
theorem coverForm_rawFam_top_apply (𝓕 : PForm N l) (h𝓕 : 𝓕.TransInv) (hl : 1 ≤ l)
    (es : Fin l → Link ℤ) (hs : Summable fun t => Lib.OneStep.sm (rawFam 𝓕) l es t) (Z : Fin l → Lie N) :
    coverForm (rawFam 𝓕) l hl es Z = ∑ qs ∈ Qs es, topVal 𝓕 qs es Z := by
  rw [Lib.OneStep.coverForm_eq, Lib.LatticeSym.tsum_cml_apply hs]
  have h : ∀ t, Lib.OneStep.sm (rawFam 𝓕) l es t Z =
      ∑ qs ∈ Qs es, if t = phi qs then topVal 𝓕 qs es Z else 0 := fun t => by
    rw [sm_rawFam_top, sum_tuples_eq 𝓕 h𝓕, Finset.sum_filter]
  rw [tsum_congr h, Summable.tsum_finsetSum (fun qs _ => (hasSum_ite_eq (phi qs) _).summable)]
  exact Finset.sum_congr rfl fun qs _ => tsum_ite_eq _ _

omit [NeZero l] in
theorem curl_eq_zero_of {M : Type} [AddCommGroup M] (A : Field ℤ M) (q : Plaq ℤ)
    (h : ∀ k, A (q.links k) = 0) : curl A q = 0 := by
  have h' : curl A q = A (q.links 0) + A (q.links 1) - A (q.links 2) - A (q.links 3) := rfl
  rw [h', h 0, h 1, h 2, h 3]
  simp

omit [NeZero l] in
/-- One permutation: the sum over the tuples is the value of `𝓕` on the curls of the fields
concentrated at the links, which is the value of `F`. -/
theorem sum_Qs_perm (𝓕 : PForm N l) (F : Form N l) (hfac : PForm.Factorises F 𝓕)
    (es : Fin l → Link ℤ) (Z : Fin l → Lie N) (σ : Equiv.Perm (Fin l)) :
    ∑ qs ∈ Qs es, 𝓕 qs (fun i => curl (atL (es (σ i)) (Z (σ i))) (qs i)) =
      F (fun i => es (σ i)) (fun i => Z (σ i)) := by
  have hA : ∀ i, (⇑(Finsupp.single (es (σ i)) (Z (σ i))) : Field ℤ (Lie N)) =
      atL (es (σ i)) (Z (σ i)) := fun i => Finsupp.single_eq_pi_single _ _
  have hE : 𝓕.evalCurl (fun i => Finsupp.single (es (σ i)) (Z (σ i))) =
      ∑ qs ∈ Fintype.piFinset (fun i => plaqAround (Finsupp.single (es (σ i)) (Z (σ i))).support),
        𝓕 qs (fun i => curl (atL (es (σ i)) (Z (σ i))) (qs i)) := by
    unfold PForm.evalCurl
    refine Finset.sum_congr rfl fun qs _ => ?_
    simp only [hA]
  rw [← Form.evalFin_single F (fun i => es (σ i)) (fun i => Z (σ i)), hfac, hE]
  symm
  refine Finset.sum_subset (fun qs hqs => ?_) (fun qs _ hqs => ?_)
  · unfold Qs
    rw [Fintype.mem_piFinset] at hqs ⊢
    intro i
    obtain ⟨k, hk⟩ := Lib.Misc.mem_plaqAround.1 (hqs i)
    refine mem_plaqAround_of ⟨k, ?_⟩
    have hk' := Finsupp.support_single_subset hk
    rw [Finset.mem_singleton] at hk'
    rw [hk']
    exact Finset.mem_image_of_mem es (Finset.mem_univ _)
  · rw [Fintype.mem_piFinset] at hqs
    push Not at hqs
    obtain ⟨i, hi⟩ := hqs
    refine (𝓕 qs).map_coord_zero i (curl_eq_zero_of _ _ fun k => ?_)
    rw [← hA i]
    by_contra hne
    exact hi (mem_plaqAround_of ⟨k, Finsupp.mem_support_iff.2 hne⟩)

omit [NeZero l] in
/-- The cover form of order `l` of the raw family is `F`. -/
theorem sum_Qs_topVal (𝓕 : PForm N l) (F : Form N l) (hfac : PForm.Factorises F 𝓕)
    (hF : F.IsSymm) (es : Fin l → Link ℤ) (Z : Fin l → Lie N) :
    ∑ qs ∈ Qs es, topVal 𝓕 qs es Z = F es Z := by
  unfold topVal termM
  rw [Finset.sum_comm]
  have h : ∀ σ : Equiv.Perm (Fin l), ∑ qs ∈ Qs es, ((l.factorial : ℝ)⁻¹ • 𝓕 qs)
      (fun i => curl (atL (es (σ i)) (Z (σ i))) (qs i)) = (l.factorial : ℝ)⁻¹ * F es Z := fun σ => by
    simp only [smul_apply, smul_eq_mul]
    rw [← Finset.mul_sum, sum_Qs_perm 𝓕 F hfac es Z σ]
    exact congrArg _ (hF σ es Z)
  rw [Finset.sum_congr rfl fun σ _ => h σ, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero l), one_mul]

theorem coverForm_rawFam_top (𝓕 : PForm N l) (h𝓕 : 𝓕.TransInv) (F : Form N l)
    (hfac : PForm.Factorises F 𝓕) (hF : F.IsSymm) (hl : 1 ≤ l)
    (hs : ∀ es : Fin l → Link ℤ, Summable fun t => Lib.OneStep.sm (rawFam 𝓕) l es t) :
    coverForm (rawFam 𝓕) l hl = F := by
  funext es
  ext Z
  rw [coverForm_rawFam_top_apply 𝓕 h𝓕 hl es (hs es), sum_Qs_topVal 𝓕 F hfac hF]

end YMFlow.M2.Proofs.Completion
