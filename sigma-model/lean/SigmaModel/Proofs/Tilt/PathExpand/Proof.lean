module

public import SigmaModel.Statements.Tilt.PathParts
public import SigmaModel.Proofs.Tilt.PathExpand.Extend
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.MeanInequalitiesPow

/-!
# `TiltPathExpand`: expansion of a chord over paths at a power `p ≤ 1` (P2:L5713–5720)
Induction on the coarse level `hi` with the fine level `lo` fixed. At the last step the
recurrence is raised to the power `p`, which is subadditive; the weights `Q` vanish off the
children of the block, and each remaining term is the first step of a path.
-/

public section

open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Tilt
open scoped ENNReal

namespace SigmaModel.TiltPathExpand

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs}

private theorem rpow_sum_le {ι : Type*} (t : Finset ι) (f : ι → ℝ≥0∞) {p : ℝ} (hp : 0 < p)
    (hp1 : p ≤ 1) : (∑ i ∈ t, f i) ^ p ≤ ∑ i ∈ t, f i ^ p :=
  Finset.le_sum_of_subadditive (fun a : ℝ≥0∞ => a ^ p) (ENNReal.zero_rpow_of_pos hp).le
    (fun a b => ENNReal.rpow_add_le_add_rpow a b hp.le hp1) t f

/-- With no steps there is one path, and its weight is one. -/
private theorem chord_le_self (φ : ℝ → ℝ) (C : ℝ) (P : ℕ) (ω : DescentSample D)
    (lo : Fin (s.J+1)) (m : ℕ) (p : ℝ) (y : s.LevelSite true lo) :
    (chordAt ω lo y) ^ p ≤ ∑ γ ∈ pathsFrom D lo lo m y,
      (pathWeight φ C P lo lo ω γ) ^ p * (chordAt ω lo (γ.1 lo)) ^ p := by
  obtain ⟨γ, hγ⟩ := exists_path_self (D := D) lo m y
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun _ _ => zero_le) hγ)
  rw [(mem_paths.mp hγ).2]
  simp [pathWeight, steps_self]

/-- One step of the induction: the recurrence at the step `l`, raised to the power `p`, and
the expansion at level `l.castSucc` from every site which the step can reach. -/
private theorem chord_le_step (φ : ℝ → ℝ) (C : ℝ) (P : ℕ) (ω : DescentSample D)
    {lo : Fin (s.J+1)} {m : ℕ} {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) {l : Fin s.J}
    (hlo : lo ≤ l.castSucc) (hrec : Recurrence φ C P ω l) (y : s.LevelSite true l.succ)
    (B : Set (s.LevelSite true l.castSucc))
    (hchild : ∀ z, (s.grid hs true l).index z = y → z ∈ B)
    (hcomp : letI := (D.steps true l).order
      let d := (D.steps true l).data
      ∀ A ∈ connectedTouching d y, A.card ≤ m → ∀ z ∈ componentChildren d A, z ∈ B)
    (hfail : letI := (D.steps true l).order
      let d := (D.steps true l).data
      ∀ A ∈ connectedTouching d y, A ⊆ drawFailures d (ω.2 l) → A.card ≤ m)
    (ih : ∀ x ∈ B, (chordAt ω l.castSucc x) ^ p ≤ ∑ γ ∈ pathsFrom D lo l.castSucc m x,
      (pathWeight φ C P lo l.castSucc ω γ) ^ p * (chordAt ω lo (γ.1 lo)) ^ p) :
    (chordAt ω l.succ y) ^ p ≤ ∑ γ ∈ pathsFrom D lo l.succ m y,
      (pathWeight φ C P lo l.succ ω γ) ^ p * (chordAt ω lo (γ.1 lo)) ^ p := by
  classical
  let := (D.steps true l).order
  let g := s.grid hs true l
  let d := (D.steps true l).data
  let F := drawFailures d (ω.2 l)
  let E := (connectedTouching d y).filter fun A => A ⊆ F
  let V : Finset g.TestLabel → Finset g.X := fun A =>
    if A = ∅ then Finset.univ.filter (fun x : g.X => g.index x = y) else componentChildren d A
  let w : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt (gain g φ (ω.1 l.castSucc).1 y *
    gain g φ (ω.1 l.castSucc).2 y))
  let c : Finset g.TestLabel → g.X → ℝ≥0∞ := fun A x =>
    if A = ∅ then w * ENNReal.ofReal (g.Q φ y x)
    else ENNReal.ofReal (C^A.card*d.b^P) * (ω.2 l).2 A
  -- the labels of an exceptional step are a nonempty set
  have hne : ∀ A ∈ E, A ≠ ∅ := by
    intro A hA h
    have hT := (Finset.mem_filter.mp hA).1
    simp only [connectedTouching, Finset.mem_filter] at hT
    obtain ⟨-, -, j, hj, -⟩ := hT
    rw [h] at hj
    exact Finset.notMem_empty _ hj
  have h0 : ∅ ∉ E := fun h => hne _ h rfl
  have hV0 : V ∅ = Finset.univ.filter (fun x : g.X => g.index x = y) := ite_eq_left rfl
  have hV : ∀ A ∈ E, V A = componentChildren d A := fun A hA => ite_eq_right (hne A hA)
  have hc0 : ∀ x, c ∅ x = w * ENNReal.ofReal (g.Q φ y x) := fun _ => ite_eq_left rfl
  have hc : ∀ A ∈ E, ∀ x, c A x = ENNReal.ofReal (C^A.card*d.b^P) * (ω.2 l).2 A :=
    fun A hA _ => ite_eq_right (hne A hA)
  -- the ordinary term of the recurrence: `Q` vanishes off the children of the block
  have hord : w * (∑ x : g.X, ENNReal.ofReal (g.Q φ y x) * chordAt ω l.castSucc x) =
      ∑ x ∈ V ∅, c ∅ x * chordAt ω l.castSucc x := by
    rw [hV0, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs with h
    · rw [hc0, mul_assoc]
    · have hQ : g.Q φ y x = 0 := by simp [Grid.Q, Grid.raw, h]
      rw [hQ, ENNReal.ofReal_zero, zero_mul, mul_zero]
  have hexc : (∑ A ∈ connectedTouching d y,
        if A ⊆ F then ENNReal.ofReal (C^A.card*d.b^P) * (ω.2 l).2 A *
          ∑ x ∈ componentChildren d A, chordAt ω l.castSucc x
        else 0) = ∑ A ∈ E, ∑ x ∈ V A, c A x * chordAt ω l.castSucc x := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr rfl fun A hA => ?_
    rw [hV A hA]
    refine (Finset.mul_sum _ _ _).trans (Finset.sum_congr rfl fun x _ => ?_)
    exact congrArg (· * chordAt ω l.castSucc x) (hc A hA x).symm
  -- the recurrence as one sum over first steps
  have hsum : chordAt ω l.succ y ≤
      ∑ A ∈ insert ∅ E, ∑ x ∈ V A, c A x * chordAt ω l.castSucc x := by
    rw [Finset.sum_insert h0]
    exact (hrec y).trans (add_le_add hord.le hexc.le)
  -- every first step is allowed and stays in `B`
  have hstep : ∀ A ∈ insert ∅ E, ∀ x ∈ V A,
      x ∈ B ∧ ((A = ∅ ∧ g.index x = y) ∨
        (A ∈ connectedTouching d y ∧ A.card ≤ m ∧ x ∈ componentChildren d A)) := by
    intro A hA x hx
    rcases Finset.mem_insert.mp hA with rfl | hA
    · rw [hV0] at hx
      have h := (Finset.mem_filter.mp hx).2
      exact ⟨hchild x h, Or.inl ⟨rfl, h⟩⟩
    · rw [hV A hA] at hx
      obtain ⟨hT, hF⟩ := Finset.mem_filter.mp hA
      have hcard := hfail A hT hF
      exact ⟨hcomp A hT hcard x hx, Or.inr ⟨hT, hcard, hx⟩⟩
  -- the weight of the extended path
  have hweight : ∀ A ∈ insert ∅ E, ∀ x ∈ V A, ∀ γ ∈ pathsFrom D lo l.castSucc m x,
      pathWeight φ C P lo l.succ ω (extend l y A γ) =
        c A x * pathWeight φ C P lo l.castSucc ω γ := by
    intro A hA x _ γ hγ
    rw [pathWeight_extend φ C P ω hlo]
    congr 1
    unfold stepWeight
    rw [extend_labels_self, extend_site_succ, extend_site_of_le _ _ _ _ le_rfl,
      (mem_paths.mp hγ).2]
    rcases Finset.mem_insert.mp hA with rfl | hA
    · rw [hc0]
      exact ite_eq_left rfl
    · rw [hc A hA]
      exact (ite_eq_right (hne A hA)).trans (ite_eq_left (Finset.mem_filter.mp hA).2)
  let f : BlockPath s hs → ℝ≥0∞ := fun γ =>
    (pathWeight φ C P lo l.succ ω γ) ^ p * (chordAt ω lo (γ.1 lo)) ^ p
  let I := (insert ∅ E).sigma fun A => (V A).sigma fun x => pathsFrom D lo l.castSucc m x
  let e : (_ : Finset g.TestLabel) × (_ : g.X) × BlockPath s hs → BlockPath s hs :=
    fun i => extend l y i.1 i.2.2
  have hI : ∀ i ∈ I, i.1 ∈ insert ∅ E ∧ i.2.1 ∈ V i.1 ∧
      i.2.2 ∈ pathsFrom D lo l.castSucc m i.2.1 := fun i hi => by
    have h1 := Finset.mem_sigma.mp hi
    have h2 := Finset.mem_sigma.mp h1.2
    exact ⟨h1.1, h2.1, h2.2⟩
  have hinj : Set.InjOn e I := by
    rintro ⟨A, x, γ⟩ hi ⟨A', x', γ'⟩ hi' h
    obtain ⟨rfl, rfl, rfl⟩ := extend_inj (hI _ hi).2.2 (hI _ hi').2.2 h
    rfl
  have himage : I.image e ⊆ pathsFrom D lo l.succ m y := by
    intro γ hγ
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hγ
    obtain ⟨hA, hx, hγ'⟩ := hI i hi
    exact extend_mem hlo hγ' (hstep _ hA _ hx).2
  calc (chordAt ω l.succ y) ^ p
      ≤ (∑ A ∈ insert ∅ E, ∑ x ∈ V A, c A x * chordAt ω l.castSucc x) ^ p :=
        ENNReal.rpow_le_rpow hsum hp.le
    _ ≤ ∑ A ∈ insert ∅ E, ∑ x ∈ V A, (c A x * chordAt ω l.castSucc x) ^ p :=
        (rpow_sum_le _ _ hp hp1).trans
          (Finset.sum_le_sum fun _ _ => rpow_sum_le _ _ hp hp1)
    _ ≤ ∑ A ∈ insert ∅ E, ∑ x ∈ V A, ∑ γ ∈ pathsFrom D lo l.castSucc m x,
          f (extend l y A γ) := by
        refine Finset.sum_le_sum fun A hA => Finset.sum_le_sum fun x hx => ?_
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le]
        refine (mul_le_mul_right (ih x (hstep A hA x hx).1) _).trans (le_of_eq ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun γ hγ => ?_
        simp only [f]
        rw [hweight A hA x hx γ hγ, extend_site_of_le _ _ _ _ hlo,
          ENNReal.mul_rpow_of_nonneg _ _ hp.le, mul_assoc]
    _ = ∑ i ∈ I, f (e i) := by
        simp only [I, e, Finset.sum_sigma]
    _ = ∑ γ ∈ I.image e, f γ := (Finset.sum_image hinj).symm
    _ ≤ ∑ γ ∈ pathsFrom D lo l.succ m y, f γ := Finset.sum_le_sum_of_subset himage

end SigmaModel.TiltPathExpand

namespace SigmaModel

/-- Expansion of a chord over paths at a power `p ≤ 1` (P2:L5713–5720). -/
theorem TiltPathExpand.proof : TiltPathExpand.Stmt := by
  intro s hs D φ C P lo hi hle m p hp hp1 ω hω B hB hfail y hy
  induction hi using Fin.induction with
  | zero =>
    obtain rfl : lo = 0 := le_antisymm hle (Fin.zero_le _)
    exact TiltPathExpand.chord_le_self φ C P ω 0 m p y
  | succ l ih =>
    rcases hle.eq_or_lt with h | h
    · subst h
      exact TiltPathExpand.chord_le_self φ C P ω l.succ m p y
    have hlo : lo ≤ l.castSucc := Fin.le_castSucc_iff.mpr h
    have hl : l ∈ stepsIn s lo l.succ := TiltPathExpand.mem_steps.mpr ⟨hlo, le_rfl⟩
    have hsub : stepsIn s lo l.castSucc ⊆ stepsIn s lo l.succ :=
      TiltPathExpand.steps_mono l.castSucc_lt_succ.le
    refine TiltPathExpand.chord_le_step φ C P ω hp hp1 hlo (hω l hl) y (B l.castSucc)
      (hB l hl y hy).1 (hB l hl y hy).2 (hfail l hl y hy) fun x hx => ?_
    exact ih hlo (fun k hk => hω k (hsub hk)) (fun k hk => hB k (hsub hk))
      (fun k hk => hfail k (hsub hk)) x hx

end SigmaModel
