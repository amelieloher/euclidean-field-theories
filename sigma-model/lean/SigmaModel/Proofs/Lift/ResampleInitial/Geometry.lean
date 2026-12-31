module

public import SigmaModel.Defs.Lift.History
public import SigmaModel.Proofs.Drift.HighPrediction.Geometry
public import SigmaModel.Proofs.Lift.FlatScore.BlockMean
public import SigmaModel.Statements.Lift.History

/-! Unchanged cells and paths to the exterior, L3826–L3828. -/

public section

namespace SigmaModel.LiftInitial

noncomputable def ancestor0 (X : TorusChain) (g : ℕ → StepGrid) (i : ℕ)
    (x : X.Grp 0) : X.Grp i :=
  (X.per i).proj (ancestor g 0 ((X.per 0).lift x) i)

theorem ancestor0_zero (X : TorusChain) (g : ℕ → StepGrid) (x : X.Grp 0) :
    ancestor0 X g 0 x = x := (X.per 0).proj_lift x

theorem ancestor0_succ (X : TorusChain) (g : ℕ → StepGrid) (i : ℕ)
    (hg : (g i).IsLawful) (hc : (X.per i).IsCoarse (g i) (X.per (i + 1))) (x : X.Grp 0) :
    ancestor0 X g (i + 1) x =
      (X.per i).blockOf (g i) (X.per (i + 1)) (ancestor0 X g i x) := by
  unfold ancestor0
  rw [ancestor, Nat.zero_add]
  exact (DriftHighPrediction.blockOf_project hg hc _).symm

theorem ancestor0_eq (X : TorusChain) (g : ℕ → StepGrid) (l : ℕ)
    (x : X.Grp 0) :
    ancestor0 X g l x = cast (congrArg X.Grp (Nat.zero_add l)) (X.liftAncestor g 0 l x) := by
  unfold ancestor0 TorusChain.liftAncestor
  have aux {j k : ℕ} (h : j = k) (z : Lattice) :
      (X.per k).proj z = cast (congrArg X.Grp h) ((X.per j).proj z) := by
    cases h
    rfl
  exact aux (Nat.zero_add l) _

/-- A site is unaffected when no resampled microscopic site has this ancestor. -/
noncomputable def unchanged (X : TorusChain) (g : ℕ → StepGrid) (D : Finset (X.Grp 0))
    (i : ℕ) : Finset (X.Grp i) :=
  open Classical in
  Finset.univ.filter fun x => ∀ y ∈ D, ancestor0 X g i y ≠ x

theorem mem_unchanged (X : TorusChain) (g : ℕ → StepGrid) (D : Finset (X.Grp 0))
    (i : ℕ) (x : X.Grp i) :
    x ∈ unchanged X g D i ↔ ∀ y ∈ D, ancestor0 X g i y ≠ x := by
  classical
  simp [unchanged]

theorem unchanged_zero (X : TorusChain) (g : ℕ → StepGrid) (D : Finset (X.Grp 0))
    (x : X.Grp 0) (hx : x ∈ unchanged X g D 0) : x ∉ D := by
  intro h
  exact (mem_unchanged X g D 0 x).mp hx x h (ancestor0_zero X g x)

theorem unchanged_children (X : TorusChain) (g : ℕ → StepGrid) (D : Finset (X.Grp 0))
    (i : ℕ) (hg : (g i).IsLawful) (hc : (X.per i).IsCoarse (g i) (X.per (i + 1)))
    (Y : X.Grp (i + 1)) (hY : Y ∈ unchanged X g D (i + 1))
    (k : Lattice) (hk : k ∈ (g i).block) :
    (X.per i).siteOf (g i) (X.per (i + 1)) Y k ∈ unchanged X g D i := by
  apply (mem_unchanged X g D i _).mpr
  intro y hy he
  apply (mem_unchanged X g D (i + 1) Y).mp hY y hy
  rw [ancestor0_succ X g i hg hc, he,
    LiftFlatScore.blockOf_siteOf hg (X.per i) (X.per (i + 1)) hc Y hk]

theorem unchanged_level (X : TorusChain) (g : ℕ → StepGrid) (l : ℕ)
    (S : Finset (X.Grp (0 + l))) (x : X.Grp (0 + l)) (hx : x ∉ S) :
    cast (congrArg X.Grp (Nat.zero_add l)) x ∈
      unchanged X g (X.liftResamplingSites g l S) l := by
  classical
  apply (mem_unchanged X g _ l _).mpr
  intro y hy he
  rw [ancestor0_eq] at he
  have h : X.liftAncestor g 0 l y = x := by simpa only [cast_inj] using he
  have hs : X.liftAncestor g 0 l y ∈ S := by
    simpa [TorusChain.liftResamplingSites] using hy
  exact hx (h ▸ hs)

/-- The rectangular side at level l inherits the divisibility margin of a deeper level. -/
theorem side_large {t w : ℕ → ℕ} [∀ i, NeZero (t i)] [∀ i, NeZero (w i)]
    {φ : ℝ → ℝ} {B P : ℝ} {L J l m j N : ℕ} (hL : 0 < L)
    (hC : (rectChain t w).IsCompatible (fun _ => ordinaryGrid φ L) J)
    (hl : l ≤ J) (hlm : l ≤ m) (hmargin : LocMarginAt L N m j (t 0) (w 0) B P)
    (hB : 19 ≤ B) (hP : 1 ≤ P) : 19 ≤ t l := by
  have hside := rectChain_sides φ L t w J hC
  have he : t 0 = L ^ l * t l := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [ih (by omega) (by omega), (hside l (by omega)).1, pow_succ, mul_assoc]
  obtain ⟨hmj, _, ht, _, hm⟩ := hmargin
  obtain ⟨r, hr⟩ := ht
  have hlj : l ≤ j := by omega
  have hrpos : 0 < r := by
    by_contra! h
    have : r = 0 := by omega
    simp [this, NeZero.ne (t 0)] at hr
  rw [show j = l + (j - l) by omega, pow_add, mul_assoc] at hr
  have htl : t l = L ^ (j - l) * r :=
    Nat.eq_of_mul_eq_mul_left (pow_pos hL _) (he.symm.trans hr)
  have hpow : (19 : ℝ) ≤ (L : ℝ) ^ (j - l) := calc
    _ ≤ B := hB
    _ = B ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ B ^ P := Real.rpow_le_rpow_of_exponent_le (by linarith) hP
    _ ≤ (L : ℝ) ^ (j - m) := hm
    _ ≤ _ := pow_le_pow_right₀ (by exact_mod_cast hL) (by omega)
  have hpow' : 19 ≤ L ^ (j - l) := by exact_mod_cast hpow
  rw [htl]
  exact hpow'.trans (Nat.le_mul_of_pos_right _ hrpos)

/-- Nineteen consecutive horizontal sites are distinct when the width is at least nineteen. -/
theorem horizontal_injective {t w : ℕ} [NeZero t] [NeZero w] (ht : 19 ≤ t)
    (x : Site t w) :
    Function.Injective (fun j : Fin 19 => x + j.val • (step t w 0)) := by
  intro i j h
  apply Fin.ext
  have h' := add_left_cancel h
  have he : (i.val : ZMod t) = (j.val : ZMod t) := by
    simpa [step] using congrArg Prod.fst h'
  simpa only [ZMod.val_natCast_of_lt (i.isLt.trans_le ht),
    ZMod.val_natCast_of_lt (j.isLt.trans_le ht)] using congrArg ZMod.val he

private theorem path_norm {G E : Type*} [AddCommGroup G] [NormedAddCommGroup E]
    (q : G → E) (x d : G) (r : ℕ) :
    ‖q (x + r • d) - q x‖ ≤
      ∑ j ∈ Finset.range r, ‖q (x + (j + 1) • d) - q (x + j • d)‖ := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ]
    calc
      _ ≤ ‖q (x + (r + 1) • d) - q (x + r • d)‖ + ‖q (x + r • d) - q x‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := by linarith

/-- A bounded set of discrepant sites has a maximum discrepancy controlled by
a finite collection of paths to the common exterior. -/
theorem max_discrepancy_path {G E : Type*} [AddCommGroup G] [NormedAddCommGroup E]
    (S : Finset G) (d : G) (hS : S.card ≤ 18)
    (hpath : ∀ x : G, Function.Injective (fun j : Fin 19 => x + j.val • d))
    (q q' : G → E) (he : ∀ x ∉ S, q x = q' x) (x : G) :
    ‖q x - q' x‖ ≤ ∑ y ∈ S, ∑ j ∈ Finset.range 18,
      (‖q (y + (j + 1) • d) - q (y + j • d)‖ +
       ‖q' (y + (j + 1) • d) - q' (y + j • d)‖) := by
  classical
  by_cases hx : x ∈ S
  · have h : ∃ j : Fin 19, x + j.val • d ∉ S := by
      by_contra! hh
      have hsub : Finset.univ.image (fun j : Fin 19 => x + j.val • d) ⊆ S := by
        intro y hy
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
        exact hh j
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ (hpath x), Finset.card_univ, Fintype.card_fin] at hcard
      omega
    obtain ⟨j, hj⟩ := h
    have hj' : j.val ≤ 18 := by omega
    have hq := path_norm q x d j.val
    have hq' := path_norm q' x d j.val
    calc
      ‖q x - q' x‖ ≤ ‖q x - q (x + j.val • d)‖ +
          ‖q (x + j.val • d) - q' x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = ‖q (x + j.val • d) - q x‖ + ‖q' (x + j.val • d) - q' x‖ := by
        rw [he _ hj, norm_sub_rev (q x)]
      _ ≤ ∑ r ∈ Finset.range j.val, (‖q (x + (r + 1) • d) - q (x + r • d)‖ +
          ‖q' (x + (r + 1) • d) - q' (x + r • d)‖) := by
        rw [Finset.sum_add_distrib]
        exact add_le_add hq hq'
      _ ≤ ∑ r ∈ Finset.range 18, (‖q (x + (r + 1) • d) - q (x + r • d)‖ +
          ‖q' (x + (r + 1) • d) - q' (x + r • d)‖) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj') (fun _ _ _ => by positivity)
      _ ≤ _ := by
        apply Finset.single_le_sum _ hx
        intro y _
        positivity
  · rw [he x hx, sub_self, norm_zero]
    positivity

end SigmaModel.LiftInitial
