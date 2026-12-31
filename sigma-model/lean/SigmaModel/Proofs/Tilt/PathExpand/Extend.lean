module

public import SigmaModel.Defs.Tilt.BlockPaths

/-!
# Paths of blocks: extension by one step (for `TiltPathExpand`, P2:L5695–5720)
A path from a block at level `l.succ` is a first step, given by a set of labels and a site at
level `l.castSucc`, followed by a path from that site. Here are the extension of a path by one
step, its membership, its injectivity and its weight, and the one path with no steps.
-/

@[expose] public section

open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Tilt
open scoped ENNReal

namespace SigmaModel.TiltPathExpand

noncomputable section

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs}

theorem mem_steps {lo hi : Fin (s.J+1)} {l : Fin s.J} :
    l ∈ stepsIn s lo hi ↔ lo ≤ l.castSucc ∧ l.succ ≤ hi := by
  unfold stepsIn; simp

theorem mem_paths {lo hi : Fin (s.J+1)} {m : ℕ} {y : s.LevelSite true hi}
    {γ : BlockPath s hs} :
    γ ∈ pathsFrom D lo hi m y ↔ IsPath D lo hi m γ ∧ γ.1 hi = y := by
  unfold pathsFrom; simp

theorem steps_self (lo : Fin (s.J+1)) : stepsIn s lo lo = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun l hl => ?_
  obtain ⟨h1, h2⟩ := mem_steps.mp hl
  exact absurd (h2.trans h1) (not_le.mpr l.castSucc_lt_succ)

theorem steps_succ {lo : Fin (s.J+1)} {l : Fin s.J} (h : lo ≤ l.castSucc) :
    stepsIn s lo l.succ = insert l (stepsIn s lo l.castSucc) := by
  ext k
  rw [Finset.mem_insert, mem_steps, mem_steps]
  simp only [Fin.le_def, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc] at h ⊢
  omega

theorem notMem_steps (lo : Fin (s.J+1)) (l : Fin s.J) : l ∉ stepsIn s lo l.castSucc := by
  intro hl
  exact absurd (mem_steps.mp hl).2 (not_le.mpr l.castSucc_lt_succ)

theorem steps_mono {lo hi hi' : Fin (s.J+1)} (h : hi' ≤ hi) :
    stepsIn s lo hi' ⊆ stepsIn s lo hi := fun _ hl =>
  mem_steps.mpr ⟨(mem_steps.mp hl).1, (mem_steps.mp hl).2.trans h⟩

/-- There is a path with no steps from every site. -/
theorem exists_path_self (lo : Fin (s.J+1)) (m : ℕ) (y : s.LevelSite true lo) :
    ∃ γ, γ ∈ pathsFrom D lo lo m y := by
  refine ⟨(Function.update (fun _ => 0) lo y, fun _ => ∅), mem_paths.mpr ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩
  · simp [steps_self]
  · exact fun _ _ => rfl
  · intro k hk
    have hne : k ≠ lo := by rintro rfl; exact hk ⟨le_rfl, le_rfl⟩
    simp only [Function.update_of_ne hne]
  · simp only [Function.update_self]

/-- A path extended by the step `l`, which goes from the block `y` with the labels `A`. -/
def extend (l : Fin s.J) (y : s.LevelSite true l.succ)
    (A : Finset (s.grid hs true l).TestLabel) (γ : BlockPath s hs) : BlockPath s hs :=
  (Function.update γ.1 l.succ y, Function.update γ.2 l A)

theorem extend_site_of_le (l : Fin s.J) (y : s.LevelSite true l.succ)
    (A : Finset (s.grid hs true l).TestLabel) (γ : BlockPath s hs) {k : Fin (s.J+1)}
    (hk : k ≤ l.castSucc) : (extend l y A γ).1 k = γ.1 k :=
  Function.update_of_ne (hk.trans_lt l.castSucc_lt_succ).ne _ _

theorem extend_labels_of_ne (l : Fin s.J) (y : s.LevelSite true l.succ)
    (A : Finset (s.grid hs true l).TestLabel) (γ : BlockPath s hs) {k : Fin s.J}
    (hk : k ≠ l) : (extend l y A γ).2 k = γ.2 k :=
  Function.update_of_ne hk _ _

theorem extend_site_succ (l : Fin s.J) (y : s.LevelSite true l.succ)
    (A : Finset (s.grid hs true l).TestLabel) (γ : BlockPath s hs) :
    (extend l y A γ).1 l.succ = y :=
  Function.update_self ..

theorem extend_labels_self (l : Fin s.J) (y : s.LevelSite true l.succ)
    (A : Finset (s.grid hs true l).TestLabel) (γ : BlockPath s hs) :
    (extend l y A γ).2 l = A :=
  Function.update_self ..

/-- The extension of a path by an allowed step is a path. -/
theorem extend_mem {lo : Fin (s.J+1)} {m : ℕ} {l : Fin s.J} (hlo : lo ≤ l.castSucc)
    {y : s.LevelSite true l.succ} {A : Finset (s.grid hs true l).TestLabel}
    {x : s.LevelSite true l.castSucc} {γ : BlockPath s hs}
    (hγ : γ ∈ pathsFrom D lo l.castSucc m x)
    (hstep : letI := (D.steps true l).order
      let d := (D.steps true l).data
      (A = ∅ ∧ (s.grid hs true l).index x = y) ∨
        (A ∈ connectedTouching d y ∧ A.card ≤ m ∧ x ∈ componentChildren d A)) :
    extend l y A γ ∈ pathsFrom D lo l.succ m y := by
  obtain ⟨⟨h1, h2, h3⟩, hx⟩ := mem_paths.mp hγ
  refine mem_paths.mpr ⟨⟨fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩,
    extend_site_succ ..⟩
  · rw [steps_succ hlo, Finset.mem_insert] at hk
    rcases hk with rfl | hk
    · rw [extend_labels_self, extend_site_succ, extend_site_of_le _ _ _ _ le_rfl, hx]
      exact hstep
    · have hle := (mem_steps.mp hk).2
      have hne : k ≠ l := by rintro rfl; exact notMem_steps lo k hk
      rw [extend_labels_of_ne _ _ _ _ hne, extend_site_of_le _ _ _ _ hle,
        extend_site_of_le _ _ _ _ (k.castSucc_lt_succ.le.trans hle)]
      exact h1 k hk
  · rw [steps_succ hlo, Finset.mem_insert, not_or] at hk
    rw [extend_labels_of_ne _ _ _ _ hk.1]
    exact h2 k hk.2
  · have hne : k ≠ l.succ := by
      rintro rfl
      exact hk ⟨hlo.trans l.castSucc_lt_succ.le, le_rfl⟩
    refine (Function.update_of_ne hne _ _).trans (h3 k fun h => hk ⟨h.1, ?_⟩)
    exact h.2.trans l.castSucc_lt_succ.le

/-- The step and the shorter path are recovered from the extended path. -/
theorem extend_inj {lo : Fin (s.J+1)} {m : ℕ} {l : Fin s.J}
    {y : s.LevelSite true l.succ} {A A' : Finset (s.grid hs true l).TestLabel}
    {x x' : s.LevelSite true l.castSucc} {γ γ' : BlockPath s hs}
    (hγ : γ ∈ pathsFrom D lo l.castSucc m x) (hγ' : γ' ∈ pathsFrom D lo l.castSucc m x')
    (h : extend l y A γ = extend l y A' γ') : A = A' ∧ x = x' ∧ γ = γ' := by
  obtain ⟨⟨-, h2, h3⟩, hx⟩ := mem_paths.mp hγ
  obtain ⟨⟨-, h2', h3'⟩, hx'⟩ := mem_paths.mp hγ'
  have hsite : ∀ k, k ≠ l.succ → γ.1 k = γ'.1 k := fun k hk => by
    have := congrFun (congrArg Prod.fst h) k
    simpa only [extend, Function.update_of_ne hk] using this
  have hlab : ∀ k, k ≠ l → γ.2 k = γ'.2 k := fun k hk => by
    have := congrFun (congrArg Prod.snd h) k
    simpa only [extend, Function.update_of_ne hk] using this
  refine ⟨?_, ?_, Prod.ext (funext fun k => ?_) (funext fun k => ?_)⟩
  · have := congrFun (congrArg Prod.snd h) l
    simpa only [extend, Function.update_self] using this
  · rw [← hx, ← hx']
    exact hsite _ l.castSucc_lt_succ.ne
  · by_cases hk : k = l.succ
    · subst hk
      have hout : ¬(lo ≤ l.succ ∧ l.succ ≤ l.castSucc) := fun h =>
        absurd h.2 (not_le.mpr l.castSucc_lt_succ)
      rw [h3 _ hout, h3' _ hout]
    · exact hsite k hk
  · by_cases hk : k = l
    · subst hk
      rw [h2 _ (notMem_steps lo k), h2' _ (notMem_steps lo k)]
    · exact hlab k hk

/-- The weight of an extended path is the factor of the new step times the weight of the
shorter path. -/
theorem pathWeight_extend (φ : ℝ → ℝ) (C : ℝ) (P : ℕ) (ω : DescentSample D)
    {lo : Fin (s.J+1)} {l : Fin s.J} (hlo : lo ≤ l.castSucc) (y : s.LevelSite true l.succ)
    (A : Finset (s.grid hs true l).TestLabel) (γ : BlockPath s hs) :
    pathWeight φ C P lo l.succ ω (extend l y A γ) =
      stepWeight φ C P ω l (extend l y A γ) * pathWeight φ C P lo l.castSucc ω γ := by
  unfold pathWeight
  rw [steps_succ hlo, Finset.prod_insert (notMem_steps lo l)]
  refine congrArg _ (Finset.prod_congr rfl fun k hk => ?_)
  have hle := (mem_steps.mp hk).2
  have hne : k ≠ l := by rintro rfl; exact notMem_steps lo k hk
  unfold stepWeight
  rw [extend_labels_of_ne _ _ _ _ hne, extend_site_of_le _ _ _ _ hle,
    extend_site_of_le _ _ _ _ (k.castSucc_lt_succ.le.trans hle)]

end

end SigmaModel.TiltPathExpand
