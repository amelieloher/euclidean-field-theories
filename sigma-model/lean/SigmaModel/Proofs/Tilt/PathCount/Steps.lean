module

public import SigmaModel.Defs.Tilt.BlockPaths

/-!
# The choices of one step of a path of blocks, and the sum over paths (P2:L5695–5697, L5733–5740)

For `TiltPathCount`: a sum over the paths from one block of a product of step weights is at most
the product over the steps of the bounds of the sums over the choices of one step.
-/

public section

open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Tilt

namespace SigmaModel.TiltPathCount

variable {s : Schedule} {hs : s.Valid}

open Classical in
/-- The choices of the step `l` from the block `z`: the empty set and a child of `z`, or a
connected set of at most `m` labels touching `z` and a site below its patches. -/
noncomputable def choices (D : Chain s hs) (m : ℕ) (l : Fin s.J) (z : (s.grid hs true l).Y) :
    Finset (Finset (s.grid hs true l).TestLabel × (s.grid hs true l).X) :=
  letI := (D.steps true l).order
  let d := (D.steps true l).data
  Finset.univ.filter fun c =>
    (c.1 = ∅ ∧ (s.grid hs true l).index c.2 = z) ∨
    (c.1 ∈ connectedTouching d z ∧ c.1.card ≤ m ∧ c.2 ∈ componentChildren d c.1)

/-- The sum over the choices of one step: the children of the block, then the exceptional sets
grouped by their size. -/
theorem sum_choices_le (D : Chain s hs) (m : ℕ) (l : Fin s.J) (z : (s.grid hs true l).Y)
    (a : (s.grid hs true l).X → ℝ) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (B K : ℝ)
    (ha : ∑ x ∈ (s.grid hs true l).block z, a x ≤ B)
    (hK : letI := (D.steps true l).order
      let d := (D.steps true l).data
      ∀ n : ℕ, 1 ≤ n →
        ((∑ A ∈ (connectedTouching d z).filter (fun A => A.card = n),
          (componentChildren d A).card : ℕ) : ℝ) ≤ K^n) :
    ∑ c ∈ choices D m l z, (if c.1.card = 0 then a c.2 else f c.1.card) ≤
      B + ∑ n ∈ Finset.Icc 1 m, K^n * f n := by
  classical
  let _ := (D.steps true l).order
  let d := (D.steps true l).data
  let F := (connectedTouching d z).filter fun A => A.card ≤ m
  have hpos : ∀ A ∈ F, 1 ≤ A.card := fun A hA => by
    have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).2.1.1
    exact h1.card_pos
  have h0 : (∅ : Finset (s.grid hs true l).TestLabel) ∉ F := fun h => by
    simpa using hpos ∅ h
  have hsum : ∑ c ∈ choices D m l z, (if c.1.card = 0 then a c.2 else f c.1.card) =
      ∑ A ∈ insert ∅ F, ∑ x ∈ (if A = ∅ then (s.grid hs true l).block z
        else componentChildren d A), (if A.card = 0 then a x else f A.card) := by
    refine Finset.sum_finset_product (choices D m l z) (insert ∅ F)
      (fun A => if A = ∅ then (s.grid hs true l).block z else componentChildren d A)
      (fun c => ?_)
    simp only [choices, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hc : c.1 = ∅
    · have h1 : c.1 ∉ connectedTouching d z := fun h => by
        have h2 := (Finset.mem_filter.mp h).2.1.1
        simp [hc] at h2
      rw [ite_eq_left hc]
      simp only [hc, true_and, true_or, Grid.block, Finset.mem_filter, Finset.mem_univ]
      exact or_iff_left fun h => h1 (hc ▸ h.1)
    · rw [ite_eq_right hc]
      simp only [hc, false_and, false_or, F, Finset.mem_filter, d, and_assoc]
  rw [hsum, Finset.sum_insert h0]
  refine add_le_add (by simpa using ha) ?_
  have hA : ∀ A ∈ F, (∑ x ∈ (if A = ∅ then (s.grid hs true l).block z
      else componentChildren d A), (if A.card = 0 then a x else f A.card)) =
      (componentChildren d A).card * f A.card := fun A hA => by
    have h1 : A.card ≠ 0 := Nat.one_le_iff_ne_zero.mp (hpos A hA)
    have h2 : A ≠ ∅ := fun h => h1 (by simp [h])
    simp [h2]
  rw [Finset.sum_congr rfl hA, ← Finset.sum_fiberwise_of_maps_to (g := Finset.card)
    (t := Finset.Icc 1 m) fun A hA =>
      Finset.mem_Icc.mpr ⟨hpos A hA, (Finset.mem_filter.mp hA).2⟩]
  refine Finset.sum_le_sum fun n hn => ?_
  have h1 : ∑ A ∈ F.filter (fun A => A.card = n), ((componentChildren d A).card:ℝ) * f A.card =
      (∑ A ∈ F.filter (fun A => A.card = n), ((componentChildren d A).card:ℝ)) * f n := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun A hA => by rw [(Finset.mem_filter.mp hA).2]
  rw [h1]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ (hK n (Finset.mem_Icc.mp hn).1)) (hf n)
  rw [Nat.cast_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset_filter _ (Finset.filter_subset _ _)) fun _ _ _ => Nat.cast_nonneg _

/-- Membership in `pathsFrom`. -/
theorem mem_paths {D : Chain s hs} {lo hi : Fin (s.J+1)} {m : ℕ} {y : s.LevelSite true hi}
    {γ : BlockPath s hs} : γ ∈ pathsFrom D lo hi m y ↔ IsPath D lo hi m γ ∧ γ.1 hi = y := by
  simp [pathsFrom]

/-- A path of no steps is determined by its starting block. -/
theorem card_paths_self (D : Chain s hs) (lo : Fin (s.J+1)) (m : ℕ) (y : s.LevelSite true lo) :
    (pathsFrom D lo lo m y).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun γ hγ δ hδ => ?_
  obtain ⟨⟨-, h2, h3⟩, h4⟩ := mem_paths.mp hγ
  obtain ⟨⟨-, h2', h3'⟩, h4'⟩ := mem_paths.mp hδ
  have hl : ∀ l, l ∉ stepsIn s lo lo := fun l h => by
    simp only [stepsIn, Finset.mem_filter, Finset.mem_univ, true_and] at h
    exact absurd (h.2.trans h.1) (not_le.mpr l.castSucc_lt_succ)
  refine Prod.ext (funext fun k => ?_) (funext fun l => by rw [h2 l (hl l), h2' l (hl l)])
  by_cases hk : k = lo
  · subst hk
    rw [h4, h4']
  · have h : ¬(lo ≤ k ∧ k ≤ lo) := fun h => hk (le_antisymm h.2 h.1)
    rw [h3 k h, h3' k h]

/-- The steps above the level below `l` are `l` and the steps above the level above `l`. -/
theorem stepsIn_castSucc (l : Fin s.J) (hi : Fin (s.J+1)) (h : l.succ ≤ hi) :
    stepsIn s l.castSucc hi = insert l (stepsIn s l.succ hi) := by
  ext k
  simp only [stepsIn, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Fin.le_def, Fin.val_castSucc, Fin.val_succ, Fin.ext_iff] at h ⊢
  omega

theorem notMem_stepsIn_succ (l : Fin s.J) (hi : Fin (s.J+1)) : l ∉ stepsIn s l.succ hi := by
  intro h
  simp only [stepsIn, Finset.mem_filter, Finset.mem_univ, true_and] at h
  exact absurd h.1 (not_le.mpr l.castSucc_lt_succ)

/-- Forget the first step of a path, the one at the fine end. -/
noncomputable def trunc (l : Fin s.J) (γ : BlockPath s hs) : BlockPath s hs :=
  (Function.update γ.1 l.castSucc 0, Function.update γ.2 l ∅)

/-- A step above the level above `l` does not see the truncation at `l`. -/
theorem trunc_apply {l k : Fin s.J} {hi : Fin (s.J+1)} (hk : k ∈ stepsIn s l.succ hi)
    (γ : BlockPath s hs) : (trunc l γ).1 k.succ = γ.1 k.succ ∧
      (trunc l γ).1 k.castSucc = γ.1 k.castSucc ∧ (trunc l γ).2 k = γ.2 k := by
  have h : l < k := by
    simp only [stepsIn, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def,
      Fin.val_succ, Fin.val_castSucc] at hk
    exact Fin.lt_def.mpr (by omega)
  refine ⟨Function.update_of_ne ?_ _ _, Function.update_of_ne ?_ _ _,
    Function.update_of_ne h.ne' _ _⟩
  · exact (Fin.castSucc_lt_succ_iff.mpr h.le).ne'
  · exact (Fin.castSucc_lt_castSucc_iff.mpr h).ne'

theorem isPath_trunc {D : Chain s hs} {l : Fin s.J} {hi : Fin (s.J+1)} {m : ℕ}
    (h : l.succ ≤ hi) {γ : BlockPath s hs} (hγ : IsPath D l.castSucc hi m γ) :
    IsPath D l.succ hi m (trunc l γ) := by
  obtain ⟨h1, h2, h3⟩ := hγ
  have hsub := stepsIn_castSucc l hi h
  refine ⟨fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩
  · obtain ⟨e1, e2, e3⟩ := trunc_apply hk γ
    rw [e1, e2, e3]
    exact h1 k (hsub ▸ Finset.mem_insert_of_mem hk)
  · by_cases hkl : k = l
    · subst hkl
      exact Function.update_self ..
    · have hk' : k ∉ stepsIn s l.castSucc hi := by
        rw [hsub, Finset.mem_insert]
        exact not_or.mpr ⟨hkl, hk⟩
      exact (Function.update_of_ne hkl _ _).trans (h2 k hk')
  · by_cases hkl : k = l.castSucc
    · subst hkl
      exact Function.update_self ..
    · refine (Function.update_of_ne hkl _ _).trans (h3 k fun hk' => hk ⟨?_, hk'.2⟩)
      exact Fin.castSucc_lt_iff_succ_le.mp (lt_of_le_of_ne hk'.1 (Ne.symm hkl))

/-- One step of the sum over paths: the paths down to the level below `l` are paths down to the
level above `l`, followed by a choice of the step `l`. -/
theorem sum_paths_step (D : Chain s hs) (m : ℕ) (l : Fin s.J) (hi : Fin (s.J+1))
    (h : l.succ ≤ hi) (y : s.LevelSite true hi)
    (u : (s.grid hs true l).Y → Finset (s.grid hs true l).TestLabel →
      (s.grid hs true l).X → ℝ) (hu : ∀ z A x, 0 ≤ u z A x)
    (G : BlockPath s hs → ℝ) (hG : ∀ γ, 0 ≤ G γ) (S : ℝ)
    (hS : ∀ z, ∑ c ∈ choices D m l z, u z c.1 c.2 ≤ S) :
    ∑ γ ∈ pathsFrom D l.castSucc hi m y,
        u (γ.1 l.succ) (γ.2 l) (γ.1 l.castSucc) * G (trunc l γ) ≤
      S * ∑ γ ∈ pathsFrom D l.succ hi m y, G γ := by
  classical
  let e : BlockPath s hs →
      (_ : BlockPath s hs) × (Finset (s.grid hs true l).TestLabel × (s.grid hs true l).X) :=
    fun γ => ⟨trunc l γ, (γ.2 l, γ.1 l.castSucc)⟩
  let F : (_ : BlockPath s hs) × (Finset (s.grid hs true l).TestLabel × (s.grid hs true l).X) →
      ℝ := fun p => u (p.1.1 l.succ) p.2.1 p.2.2 * G p.1
  have hval : ∀ γ : BlockPath s hs,
      u (γ.1 l.succ) (γ.2 l) (γ.1 l.castSucc) * G (trunc l γ) = F (e γ) := fun γ => by
    have h1 : (trunc l γ).1 l.succ = γ.1 l.succ :=
      Function.update_of_ne l.castSucc_lt_succ.ne' _ _
    simp only [F, e, h1]
  have hinj : Function.Injective e := by
    intro γ δ hγδ
    simp only [e, Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq, trunc] at hγδ
    obtain ⟨⟨h1, h2⟩, h0⟩ := hγδ
    have h3 : γ.2 l = δ.2 l := congrArg Prod.fst h0
    have h4 : γ.1 l.castSucc = δ.1 l.castSucc := congrArg Prod.snd h0
    refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
    · by_cases hk : k = l.castSucc
      · subst hk
        exact h4
      · have h5 := congrFun h1 k
        rwa [Function.update_of_ne hk, Function.update_of_ne hk] at h5
    · by_cases hk : k = l
      · subst hk
        exact h3
      · have h5 := congrFun h2 k
        rwa [Function.update_of_ne hk, Function.update_of_ne hk] at h5
  have hmem : (pathsFrom D l.castSucc hi m y).image e ⊆
      (pathsFrom D l.succ hi m y).sigma fun γ => choices D m l (γ.1 l.succ) := by
    intro p hp
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hγ1, hγ2⟩ := mem_paths.mp hγ
    have hl : l ∈ stepsIn s l.castSucc hi := by
      rw [stepsIn_castSucc l hi h]
      exact Finset.mem_insert_self _ _
    have h1 : (trunc l γ).1 l.succ = γ.1 l.succ :=
      Function.update_of_ne l.castSucc_lt_succ.ne' _ _
    refine Finset.mem_sigma.mpr ⟨mem_paths.mpr ⟨isPath_trunc h hγ1, ?_⟩, ?_⟩
    · exact (Function.update_of_ne (l.castSucc_lt_succ.trans_le h).ne' _ _).trans hγ2
    · simp only [e, h1, choices, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hγ1.1 l hl
  calc ∑ γ ∈ pathsFrom D l.castSucc hi m y,
        u (γ.1 l.succ) (γ.2 l) (γ.1 l.castSucc) * G (trunc l γ)
      = ∑ p ∈ (pathsFrom D l.castSucc hi m y).image e, F p := by
        rw [Finset.sum_image hinj.injOn]
        exact Finset.sum_congr rfl fun γ _ => hval γ
    _ ≤ ∑ p ∈ (pathsFrom D l.succ hi m y).sigma fun γ => choices D m l (γ.1 l.succ), F p :=
        Finset.sum_le_sum_of_subset_of_nonneg hmem fun p _ _ => mul_nonneg (hu _ _ _) (hG _)
    _ = ∑ γ ∈ pathsFrom D l.succ hi m y,
          (∑ c ∈ choices D m l (γ.1 l.succ), u (γ.1 l.succ) c.1 c.2) * G γ := by
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun γ _ => ?_
        rw [Finset.sum_mul]
    _ ≤ ∑ γ ∈ pathsFrom D l.succ hi m y, S * G γ :=
        Finset.sum_le_sum fun γ _ => mul_le_mul_of_nonneg_right (hS _) (hG _)
    _ = S * ∑ γ ∈ pathsFrom D l.succ hi m y, G γ := (Finset.mul_sum _ _ _).symm

/-- The sum over the paths from one block of a product of step weights is at most the product of
the bounds of the sums over the choices of the steps. -/
theorem sum_paths_le (D : Chain s hs) (m : ℕ)
    (u : (l : Fin s.J) → (s.grid hs true l).Y → Finset (s.grid hs true l).TestLabel →
      (s.grid hs true l).X → ℝ) (hu : ∀ l z A x, 0 ≤ u l z A x) (S : Fin s.J → ℝ)
    (lo hi : Fin (s.J+1)) (hle : lo ≤ hi)
    (hS : ∀ l ∈ stepsIn s lo hi, ∀ z, ∑ c ∈ choices D m l z, u l z c.1 c.2 ≤ S l)
    (y : s.LevelSite true hi) :
    ∑ γ ∈ pathsFrom D lo hi m y, ∏ l ∈ stepsIn s lo hi,
        u l (γ.1 l.succ) (γ.2 l) (γ.1 l.castSucc) ≤
      ∏ l ∈ stepsIn s lo hi, S l := by
  induction hn : hi.val - lo.val generalizing lo with
  | zero =>
    have h : lo = hi := by
      have := Fin.le_def.mp hle
      exact Fin.ext (by omega)
    subst h
    have h0 : stepsIn s lo lo = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun l h => ?_
      simp only [stepsIn, Finset.mem_filter, Finset.mem_univ, true_and] at h
      exact absurd (h.2.trans h.1) (not_le.mpr l.castSucc_lt_succ)
    simpa [h0] using card_paths_self D lo m y
  | succ n ih =>
    have hi_le := hi.isLt
    obtain ⟨l, rfl⟩ : ∃ l : Fin s.J, l.castSucc = lo :=
      ⟨⟨lo.val, by omega⟩, Fin.ext rfl⟩
    rw [Fin.val_castSucc] at hn
    have hl : l.succ ≤ hi := Fin.le_def.mpr (by rw [Fin.val_succ]; omega)
    have hins := stepsIn_castSucc l hi hl
    have hnm := notMem_stepsIn_succ l hi
    have hS' : ∀ k ∈ stepsIn s l.succ hi, ∀ z,
        ∑ c ∈ choices D m k z, u k z c.1 c.2 ≤ S k :=
      fun k hk => hS k (hins ▸ Finset.mem_insert_of_mem hk)
    have hl0 : l ∈ stepsIn s l.castSucc hi := hins ▸ Finset.mem_insert_self _ _
    have hS0 : 0 ≤ S l :=
      (Finset.sum_nonneg fun c _ => hu l 0 c.1 c.2).trans (hS l hl0 0)
    let G : BlockPath s hs → ℝ := fun γ => ∏ k ∈ stepsIn s l.succ hi,
      u k (γ.1 k.succ) (γ.2 k) (γ.1 k.castSucc)
    have hsplit : ∀ γ : BlockPath s hs, (∏ k ∈ stepsIn s l.castSucc hi,
        u k (γ.1 k.succ) (γ.2 k) (γ.1 k.castSucc)) =
        u l (γ.1 l.succ) (γ.2 l) (γ.1 l.castSucc) * G (trunc l γ) := fun γ => by
      rw [hins, Finset.prod_insert hnm]
      refine congrArg _ (Finset.prod_congr rfl fun k hk => ?_)
      obtain ⟨e1, e2, e3⟩ := trunc_apply hk γ
      rw [e1, e2, e3]
    rw [Finset.sum_congr rfl fun γ _ => hsplit γ, hins, Finset.prod_insert hnm]
    refine (sum_paths_step D m l hi hl y (u l) (hu l) G
      (fun γ => Finset.prod_nonneg fun k _ => hu _ _ _ _) (S l) (hS l hl0)).trans ?_
    refine mul_le_mul_of_nonneg_left (ih l.succ hl hS' ?_) hS0
    rw [Fin.val_succ]
    omega

end SigmaModel.TiltPathCount
