module

public import SigmaModel.Proofs.Compact.Minimum.Chart
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Bounded first jets of families of functions of spins

Tools for HistoryScoreIdentity (P2:L1997–2001, L1510–1512, L1714–1724). A function of a spin
configuration is read through its radially constant ambient extension. A family is *tame* when
these extensions are differentiable on the set of nonvanishing ambient configurations and
bounded, with their first derivatives, at all unit configurations, uniformly in the family.
Tameness is closed under products, composition with tame families of maps, and finite unions.
By radial invariance the bounds extend to a neighbourhood of the unit configurations.

No hypothesis of the history part is used.
-/

@[expose] public section

open SigmaModel.Compact SigmaModel.CompactMinimumTools

namespace SigmaModel.HistoryScoreIdentity

noncomputable section

variable {ι : Type*} [Fintype ι] {n : ℕ} {κ κ' E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The ambient point of a configuration. -/
def sv (q : Config ι n) : ι → Amb n := fun x => (q x : Amb n)

/-- The ambient configurations with no vanishing spin. -/
def regular (ι : Type*) (n : ℕ) : Set (ι → Amb n) := ambientChart Set.univ

theorem isOpen_regular : IsOpen (regular ι n) := isOpen_ambientChart isOpen_univ

omit [Fintype ι] in
theorem mem_regular {u : ι → Amb n} : u ∈ regular ι n ↔ ∀ x, u x ≠ 0 :=
  ⟨fun h => h.1, fun h => ⟨h, Set.mem_univ _⟩⟩

omit [Fintype ι] in
theorem sv_mem_regular (q : Config ι n) : sv q ∈ regular ι n :=
  chart_ambient_coe _ (Set.mem_univ q)

/-- The unit configuration of a regular ambient point. -/
def unitAt (u : ι → Amb n) (h : ∀ x, u x ≠ 0) : Config ι n := fun x => unitSpin (u x) (h x)

omit [Fintype ι] [NormedSpace ℝ E] in
theorem ext_of_regular (f : Config ι n → E) {u : ι → Amb n} (h : ∀ x, u x ≠ 0) :
    normalizedExtension f u = f (unitAt u h) := by
  classical
  exact dite_eq_left h

omit [Fintype ι] [NormedSpace ℝ E] in
theorem ext_of_not_regular (f : Config ι n → E) {u : ι → Amb n} (h : ¬∀ x, u x ≠ 0) :
    normalizedExtension f u = 0 := by
  classical
  exact dite_eq_right h

omit [Fintype ι] [NormedSpace ℝ E] in
theorem ext_sv (f : Config ι n → E) (q : Config ι n) : normalizedExtension f (sv q) = f q :=
  normalizedExtension_coe f q

omit [Fintype ι] in
theorem unitAt_sv (q : Config ι n) (h : ∀ x, sv q x ≠ 0) : unitAt (sv q) h = q :=
  funext fun x => Subtype.ext (hat_coe (q x))

/-- An operator bound from unit coordinate directions. -/
theorem opNorm_le_coords [DecidableEq ι] (L : (ι → Amb n) →L[ℝ] E) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ x (v : Amb n), ‖v‖ ≤ 1 → ‖L (Pi.single x v)‖ ≤ M) :
    ‖L‖ ≤ Fintype.card ι * M := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  have hw : w = ∑ x, Pi.single x (w x) := (Finset.univ_sum_single w).symm
  conv_lhs => rw [hw, map_sum]
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∀ x, ‖L (Pi.single x (w x))‖ ≤ M * ‖w‖ := by
    intro x
    by_cases h0 : w x = 0
    · rw [h0, Pi.single_zero, map_zero, norm_zero]
      positivity
    have hpos : 0 < ‖w x‖ := norm_pos_iff.mpr h0
    have he : Pi.single x (w x) = ‖w x‖ • (Pi.single x (‖w x‖⁻¹ • w x) : ι → Amb n) := by
      rw [← Pi.single_smul, smul_inv_smul₀ hpos.ne']
    rw [he, map_smul, norm_smul, norm_norm, mul_comm M]
    refine mul_le_mul (norm_le_pi_norm w x) (h x _ ?_) (norm_nonneg _) (norm_nonneg _)
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
  refine (Finset.sum_le_sum fun x _ => h1 x).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]

/-- A tame family of functions. -/
structure TameFn (f : κ → Config ι n → E) : Prop where
  diff : ∀ k, ∀ u ∈ regular ι n, DifferentiableAt ℝ (normalizedExtension (f k)) u
  bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ k q, ‖f k q‖ ≤ M ∧
    ‖fderiv ℝ (normalizedExtension (f k)) (sv q)‖ ≤ M

/-- A tame family of maps of configurations. -/
def TameMap (T : κ → Config ι n → Config ι n) : Prop := TameFn fun k q => sv (T k q)

namespace TameFn

theorem reindex {f : κ → Config ι n → E} (hf : TameFn f) (g : κ' → κ) :
    TameFn fun k => f (g k) := by
  obtain ⟨M, hM, hb⟩ := hf.bound
  exact ⟨fun k => hf.diff (g k), M, hM, fun k => hb (g k)⟩

/-- A function whose extension is `C¹` is tame, by compactness. -/
theorem of_contDiffOn {f : Config ι n → E}
    (hf : ContDiffOn ℝ 1 (normalizedExtension f) (regular ι n)) :
    TameFn fun _ : κ => f := by
  have hd : ∀ u ∈ regular ι n, DifferentiableAt ℝ (normalizedExtension f) u := fun u hu =>
    (hf.contDiffAt (isOpen_regular.mem_nhds hu)).differentiableAt one_ne_zero
  refine ⟨fun _ => hd, ?_⟩
  have hsv : Continuous fun q : Config ι n => sv q :=
    continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x)
  have h0 : Continuous fun q : Config ι n => normalizedExtension f (sv q) :=
    (hf.continuousOn).comp_continuous hsv sv_mem_regular
  have h1 : Continuous fun q : Config ι n => fderiv ℝ (normalizedExtension f) (sv q) :=
    (hf.continuousOn_fderiv_of_isOpen isOpen_regular le_rfl).comp_continuous hsv sv_mem_regular
  obtain ⟨M, hM⟩ := (isCompact_univ (X := Config ι n)).exists_bound_of_continuousOn
    h0.continuousOn
  obtain ⟨N, hN⟩ := (isCompact_univ (X := Config ι n)).exists_bound_of_continuousOn
    h1.continuousOn
  refine ⟨max 0 (max M N), le_max_left _ _, fun _ q => ⟨?_, ?_⟩⟩
  · have := hM q (Set.mem_univ q)
    rw [ext_sv] at this
    exact this.trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hN q (Set.mem_univ q)).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem const (c : E) : TameFn fun (_ : κ) (_ : Config ι n) => c := by
  have he : ∀ u ∈ regular ι n,
      normalizedExtension (fun _ : Config ι n => c) u = c := fun u hu =>
    ext_of_regular _ (mem_regular.mp hu)
  refine of_contDiffOn ((contDiffOn_const (c := c)).congr he)

/-- Differentiability and value bounds with bounded derivatives in the coordinate
directions. -/
theorem of_directions [DecidableEq ι] {f : κ → Config ι n → E} {M : ℝ} (hM : 0 ≤ M)
    (hd : ∀ k, ∀ u ∈ regular ι n, DifferentiableAt ℝ (normalizedExtension (f k)) u)
    (hv : ∀ k q, ‖f k q‖ ≤ M)
    (hj : ∀ k q x (v : Amb n), ‖v‖ ≤ 1 →
      ‖fderiv ℝ (normalizedExtension (f k)) (sv q) (Pi.single x v)‖ ≤ M) :
    TameFn f := by
  refine ⟨hd, Fintype.card ι * M + M, by positivity, fun k q => ⟨?_, ?_⟩⟩
  · exact (hv k q).trans (le_add_of_nonneg_left (by positivity))
  · exact (opNorm_le_coords _ hM (hj k q)).trans (le_add_of_nonneg_right hM)

theorem mul {f g : κ → Config ι n → ℝ} (hf : TameFn f) (hg : TameFn g) :
    TameFn fun k q => f k q * g k q := by
  have he : ∀ k, normalizedExtension (fun q => f k q * g k q) =
      fun u => normalizedExtension (f k) u * normalizedExtension (g k) u := by
    intro k
    funext u
    by_cases h : ∀ x, u x ≠ 0
    · simp only [ext_of_regular _ h]
    · simp only [ext_of_not_regular _ h, mul_zero]
  obtain ⟨M, hM, hb⟩ := hf.bound
  obtain ⟨N, hN, hc⟩ := hg.bound
  refine ⟨fun k u hu => ?_, M * N + (M * N + N * M), by positivity, fun k q => ⟨?_, ?_⟩⟩
  · rw [he]
    exact (hf.diff k u hu).mul (hg.diff k u hu)
  · rw [norm_mul]
    exact (mul_le_mul (hb k q).1 (hc k q).1 (norm_nonneg _) hM).trans
      (le_add_of_nonneg_right (by positivity))
  · rw [he, fderiv_fun_mul (hf.diff k _ (sv_mem_regular q)) (hg.diff k _ (sv_mem_regular q))]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, ext_sv, ext_sv]
    refine (add_le_add (mul_le_mul (hb k q).1 (hc k q).2 (norm_nonneg _) hM)
      (mul_le_mul (hc k q).1 (hb k q).2 (norm_nonneg _) hN)).trans
      (le_add_of_nonneg_left (by positivity))

/-- A function composed with a map of configurations, read at a regular point. -/
theorem ext_comp {F : Type*} [NormedAddCommGroup F] (f : Config ι n → F)
    (T : Config ι n → Config ι n) {u : ι → Amb n} (hu : u ∈ regular ι n) :
    normalizedExtension (fun q => f (T q)) u =
      normalizedExtension f (normalizedExtension (fun q => sv (T q)) u) := by
  have h := mem_regular.mp hu
  rw [ext_of_regular _ h, ext_of_regular (fun q => sv (T q)) h, ext_sv]

theorem comp {f : κ → Config ι n → E} {T : κ → Config ι n → Config ι n} (hf : TameFn f)
    (hT : TameMap T) : TameFn fun k q => f k (T k q) := by
  obtain ⟨M, hM, hb⟩ := hf.bound
  obtain ⟨N, hN, hc⟩ := TameFn.bound hT
  have hmem : ∀ k, ∀ u ∈ regular ι n,
      normalizedExtension (fun q => sv (T k q)) u ∈ regular ι n := by
    intro k u hu
    rw [ext_of_regular _ (mem_regular.mp hu)]
    exact sv_mem_regular _
  have he : ∀ k, ∀ u ∈ regular ι n, normalizedExtension (fun q => f k (T k q)) =ᶠ[nhds u]
      normalizedExtension (f k) ∘ normalizedExtension (fun q => sv (T k q)) := by
    intro k u hu
    filter_upwards [isOpen_regular.mem_nhds hu] with w hw
    exact ext_comp (f k) (T k) hw
  have hd : ∀ k, ∀ u ∈ regular ι n, DifferentiableAt ℝ
      (normalizedExtension (f k) ∘ normalizedExtension (fun q => sv (T k q))) u :=
    fun k u hu => (hf.diff k _ (hmem k u hu)).comp u (TameFn.diff hT k u hu)
  refine ⟨fun k u hu => (hd k u hu).congr_of_eventuallyEq (he k u hu), M + M * N,
    by positivity, fun k q => ⟨(hb k _).1.trans (le_add_of_nonneg_right (by positivity)), ?_⟩⟩
  have hq := sv_mem_regular (n := n) q
  have hsv : normalizedExtension (fun q => sv (T k q)) (sv q) = sv (T k q) :=
    ext_sv (fun q => sv (T k q)) q
  rw [(he k _ hq).fderiv_eq, fderiv_comp _ (hf.diff k _ (hmem k _ hq))
    (TameFn.diff hT k _ hq), hsv]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  exact (mul_le_mul (hb k (T k q)).2 (hc k q).2 (norm_nonneg _) hM).trans
    (le_add_of_nonneg_left hM)

theorem option {f : Option κ → Config ι n → E} (h0 : TameFn fun _ : Unit => f none)
    (h1 : TameFn fun k => f (some k)) : TameFn f := by
  obtain ⟨M, hM, hb⟩ := h0.bound
  obtain ⟨N, hN, hc⟩ := h1.bound
  refine ⟨fun k => ?_, max M N, hM.trans (le_max_left _ _), fun k q => ?_⟩
  · cases k with
    | none => exact h0.diff ()
    | some k => exact h1.diff k
  · cases k with
    | none => exact ⟨(hb () q).1.trans (le_max_left _ _), (hb () q).2.trans (le_max_left _ _)⟩
    | some k => exact ⟨(hc k q).1.trans (le_max_right _ _), (hc k q).2.trans (le_max_right _ _)⟩

/-- A finite union of tame families is tame. -/
theorem sigma {S : Type*} [Finite S] {κ : S → Type*} {f : (Σ s, κ s) → Config ι n → E}
    (hf : ∀ s, TameFn fun k => f ⟨s, k⟩) : TameFn f := by
  have := Fintype.ofFinite S
  choose M hM hb using fun s => (hf s).bound
  refine ⟨fun k => (hf k.1).diff k.2, ∑ s, M s, Finset.sum_nonneg fun s _ => hM s,
    fun k q => ?_⟩
  have h : M k.1 ≤ ∑ s, M s :=
    Finset.single_le_sum (fun s _ => hM s) (Finset.mem_univ k.1)
  exact ⟨(hb k.1 k.2 q).1.trans h, (hb k.1 k.2 q).2.trans h⟩

theorem finsetProd {α : Type*} {f : α → κ → Config ι n → ℝ} (t : Finset α)
    (hf : ∀ a ∈ t, TameFn (f a)) : TameFn fun k q => ∏ a ∈ t, f a k q := by
  classical
  induction t using Finset.induction with
  | empty => exact const 1
  | insert a t ha ih =>
    simp only [Finset.prod_insert ha]
    exact mul (hf a (Finset.mem_insert_self _ _))
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

/-- Products of boundedly many members of a tame family. -/
theorem listProd {f : κ → Config ι n → ℝ} (hf : TameFn f) (N : ℕ) :
    TameFn fun (l : {l : List κ // l.length ≤ N}) q => (l.val.map fun k => f k q).prod := by
  induction N with
  | zero =>
    have he : (fun (l : {l : List κ // l.length ≤ 0}) q => (l.val.map fun k => f k q).prod) =
        fun _ _ => (1 : ℝ) := by
      funext ⟨l, hl⟩ q
      obtain rfl := List.length_eq_zero_iff.mp (Nat.le_zero.mp hl)
      rfl
    rw [he]
    exact const 1
  | succ N ih =>
    have h : TameFn fun (o : Option (κ × {l : List κ // l.length ≤ N})) q =>
        o.elim 1 fun p => f p.1 q * (p.2.val.map fun k => f k q).prod :=
      option (const 1) (mul (hf.reindex Prod.fst) (ih.reindex Prod.snd))
    let e : {l : List κ // l.length ≤ N + 1} → Option (κ × {l : List κ // l.length ≤ N}) :=
      fun l => match l with
        | ⟨[], _⟩ => none
        | ⟨k :: t, ht⟩ => some (k, ⟨t, Nat.le_of_succ_le_succ ht⟩)
    have he : (fun (l : {l : List κ // l.length ≤ N + 1}) q => (l.val.map fun k => f k q).prod) =
        fun l q => (e l).elim 1 fun p => f p.1 q * (p.2.val.map fun k => f k q).prod := by
      funext ⟨l, hl⟩ q
      cases l <;> simp [e]
    rw [he]
    exact h.reindex e

end TameFn

namespace TameMap

theorem id : TameMap fun (_ : κ) (q : Config ι n) => q := by
  refine TameFn.of_contDiffOn (f := fun q : Config ι n => sv q) ?_
  have h : ContDiffOn ℝ 1 (fun u : ι → Amb n => fun x => hat (u x)) (regular ι n) := by
    refine contDiffOn_pi.mpr fun x u hu => ?_
    have h1 : ContDiffAt ℝ 1 hat (u x) :=
      (hat_contDiffAt (mem_regular.mp hu x)).of_le (by exact_mod_cast le_top)
    exact (h1.comp u (contDiffAt_apply ℝ (Amb n) x u)).contDiffWithinAt
  refine h.congr fun u hu => ?_
  rw [ext_of_regular _ (mem_regular.mp hu)]
  rfl

theorem reindex {T : κ → Config ι n → Config ι n} (hT : TameMap T) (g : κ' → κ) :
    TameMap fun k => T (g k) :=
  TameFn.reindex (f := fun k q => sv (T k q)) hT g

theorem comp {S T : κ → Config ι n → Config ι n} (hS : TameMap S) (hT : TameMap T) :
    TameMap fun k q => S k (T k q) :=
  TameFn.comp (f := fun k q => sv (S k q)) hS hT

theorem option {T : Option κ → Config ι n → Config ι n} (h0 : TameMap fun _ : Unit => T none)
    (h1 : TameMap fun k => T (some k)) : TameMap T :=
  TameFn.option (f := fun k q => sv (T k q)) h0 h1

/-- Folding boundedly many members of a tame family of maps. -/
theorem listFold {T : κ → Config ι n → Config ι n} (hT : TameMap T) (N : ℕ) :
    TameMap fun (l : {l : List κ // l.length ≤ N}) q => l.val.foldl (fun z k => T k z) q := by
  induction N with
  | zero =>
    have he : (fun (l : {l : List κ // l.length ≤ 0}) q => l.val.foldl (fun z k => T k z) q) =
        fun _ q => q := by
      funext ⟨l, hl⟩ q
      obtain rfl := List.length_eq_zero_iff.mp (Nat.le_zero.mp hl)
      rfl
    rw [he]
    exact id
  | succ N ih =>
    have h : TameMap fun (o : Option (κ × {l : List κ // l.length ≤ N})) q =>
        o.elim q fun p => p.2.val.foldl (fun z k => T k z) (T p.1 q) :=
      option id (comp (ih.reindex Prod.snd) (hT.reindex Prod.fst))
    let e : {l : List κ // l.length ≤ N + 1} → Option (κ × {l : List κ // l.length ≤ N}) :=
      fun l => match l with
        | ⟨[], _⟩ => none
        | ⟨k :: t, ht⟩ => some (k, ⟨t, Nat.le_of_succ_le_succ ht⟩)
    have he : (fun (l : {l : List κ // l.length ≤ N + 1}) q =>
          l.val.foldl (fun z k => T k z) q) =
        fun l q => (e l).elim q fun p => p.2.val.foldl (fun z k => T k z) (T p.1 q) := by
      funext ⟨l, hl⟩ q
      cases l <;> simp [e]
    rw [he]
    exact h.reindex e

end TameMap

/-- Radial invariance moves a derivative bound from a unit configuration to its
neighbourhood. -/
theorem norm_fderiv_le_of_near {f : Config ι n → E} {u : ι → Amb n} (q₀ : Config ι n)
    (hu : ‖u - sv q₀‖ ≤ 1 / 2) (h : ∀ x, u x ≠ 0)
    (hd : DifferentiableAt ℝ (normalizedExtension f) (sv (unitAt u h))) :
    ‖fderiv ℝ (normalizedExtension f) u‖ ≤
      2 * ‖fderiv ℝ (normalizedExtension f) (sv (unitAt u h))‖ := by
  set c : ι → ℝ := fun x => ‖u x‖⁻¹ with hc
  have hc0 : ∀ x, 0 < c x := fun x => inv_pos.mpr (norm_pos_iff.mpr (h x))
  have hc2 : ∀ x, c x ≤ 2 := by
    intro x
    have h1 : ‖u x - sv q₀ x‖ ≤ 1 / 2 := (norm_le_pi_norm (u - sv q₀) x).trans hu
    have h2 := norm_sub_norm_le (sv q₀ x) (u x)
    rw [norm_sub_rev] at h2
    have h3 : ‖sv q₀ x‖ = 1 := norm_unitSpin _
    have h4 : (2 : ℝ)⁻¹ ≤ ‖u x‖ := by linarith
    exact (inv_anti₀ (by norm_num) h4).trans_eq (inv_inv _)
  set L : (ι → Amb n) →L[ℝ] (ι → Amb n) :=
    ContinuousLinearMap.pi fun x => c x • ContinuousLinearMap.proj x with hL
  have hLa : ∀ w x, L w x = c x • w x := fun w x => rfl
  have hLu : L u = sv (unitAt u h) := funext fun x => rfl
  have hinv : (fun w => normalizedExtension f (L w)) = normalizedExtension f := by
    funext w
    by_cases hw : ∀ x, w x ≠ 0
    · have hw' : ∀ x, L w x ≠ 0 := fun x => by
        rw [hLa]
        exact smul_ne_zero (hc0 x).ne' (hw x)
      rw [ext_of_regular _ hw, ext_of_regular _ hw']
      congr 1
      funext x
      refine Subtype.ext ?_
      change hat (c x • w x) = hat (w x)
      rw [hat, hat, norm_smul, Real.norm_of_nonneg (hc0 x).le, smul_smul, mul_inv,
        mul_right_comm, inv_mul_cancel₀ (hc0 x).ne', one_mul]
    · have hw' : ¬∀ x, L w x ≠ 0 := fun h' => hw fun x hx => h' x (by rw [hLa, hx, smul_zero])
      rw [ext_of_not_regular _ hw, ext_of_not_regular _ hw']
  have hder : HasFDerivAt (normalizedExtension f)
      ((fderiv ℝ (normalizedExtension f) (sv (unitAt u h))).comp L) u := by
    have h2 : HasFDerivAt (normalizedExtension f)
        (fderiv ℝ (normalizedExtension f) (sv (unitAt u h))) (L u) := hLu ▸ hd.hasFDerivAt
    have h1 := h2.comp u L.hasFDerivAt
    rwa [show normalizedExtension f ∘ L = normalizedExtension f from hinv] at h1
  have hLn : ‖L‖ ≤ 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun w => ?_
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun x => ?_
    rw [hLa, norm_smul, Real.norm_of_nonneg (hc0 x).le]
    exact mul_le_mul (hc2 x) (norm_le_pi_norm w x) (norm_nonneg _) (by norm_num)
  rw [hder.fderiv, mul_comm]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left hLn (norm_nonneg _))

end

end SigmaModel.HistoryScoreIdentity
