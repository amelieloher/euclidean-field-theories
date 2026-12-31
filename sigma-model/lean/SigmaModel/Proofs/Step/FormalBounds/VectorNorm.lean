module

public import SigmaModel.Proofs.Step.FormalBounds.CoefficientNorm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Formal vector estimates for `FormalBoundsParts` (L1904–L1933, L1962)

The vector bound includes the weight of its free leg. Scalar products consume
two free legs, and kernel applications preserve summable coefficient bounds.
-/

public section

namespace SigmaModel.FormalBoundsEstimates

variable {X X' : Type}

/-- Sum bound on the component norms, including the weight of the free leg. -/
@[expose] def VectorNormLe (U : FormalVec X X') (ω : Leg X X' → ℝ) (N : ℝ) : Prop :=
  ∃ b : Leg X X' → ℝ, (∀ a, 0 ≤ b a) ∧ Summable b ∧ (∑' a, b a) ≤ N ∧
    ∀ a, TruncatedNormLe (U a) ω (b a / ω a)

theorem vec_mono {U : FormalVec X X'} {ω : Leg X X' → ℝ} {N M : ℝ}
    (hU : VectorNormLe U ω N) (hle : N ≤ M) : VectorNormLe U ω M := by
  obtain ⟨b, hb, hs, hN, h⟩ := hU
  exact ⟨b, hb, hs, hN.trans hle, h⟩

theorem vec_leg {ω : Leg X X' → ℝ} (hω : ∀ a, 1 ≤ ω a) (k : Leg X X') :
    VectorNormLe (legVec k) ω (ω k) := by
  classical
  have hw (a : Leg X X') : 0 < ω a := zero_lt_one.trans_le (hω a)
  let b := fun a => if a = k then ω k else 0
  refine ⟨b, fun a => by dsimp [b]; split; exact (hw k).le; exact le_rfl, ?_, ?_, ?_⟩
  · apply summable_of_ne_finset_zero (s := {k})
    intro a ha
    simp [b, show a ≠ k from by simpa using ha]
  · rw [tsum_eq_single k (fun a ha => by simp [b, ha])]
    simp [b]
  · intro a
    by_cases ha : a = k
    · subst a
      simpa [legVec, b, (hw k).ne'] using trunc_one (fun a => (hw a).le)
    · simpa [legVec, Pi.single_eq_of_ne ha, b, ha] using trunc_zero (fun a => (hw a).le)

theorem vec_add {ω : Leg X X' → ℝ} {U V : FormalVec X X'} {N M : ℝ}
    (_hω : ∀ a, 1 ≤ ω a) (hU : VectorNormLe U ω N) (hV : VectorNormLe V ω M) :
    VectorNormLe (U + V) ω (N + M) := by
  obtain ⟨b, hb, hbs, hbn, hU⟩ := hU
  obtain ⟨d, hd, hds, hdn, hV⟩ := hV
  refine ⟨fun a => b a + d a, fun a => add_nonneg (hb a) (hd a), hbs.add hds, ?_, ?_⟩
  · rw [hbs.tsum_add hds]
    exact add_le_add hbn hdn
  · intro a
    rw [add_div]
    exact trunc_add (hU a) (hV a)

theorem vec_neg {ω : Leg X X' → ℝ} {U : FormalVec X X'} {N : ℝ}
    (hU : VectorNormLe U ω N) : VectorNormLe (-U) ω N := by
  obtain ⟨b, hb, hs, hn, hU⟩ := hU
  exact ⟨b, hb, hs, hn, fun a => trunc_neg (hU a)⟩

theorem vec_sub {ω : Leg X X' → ℝ} {U V : FormalVec X X'} {N M : ℝ}
    (hω : ∀ a, 1 ≤ ω a) (hU : VectorNormLe U ω N) (hV : VectorNormLe V ω M) :
    VectorNormLe (U - V) ω (N + M) := by
  rw [sub_eq_add_neg]
  exact vec_add hω hU (vec_neg hV)

theorem vec_real_smul {ω : Leg X X' → ℝ} {U : FormalVec X X'} {N : ℝ}
    (hU : VectorNormLe U ω N) (t : ℝ) : VectorNormLe (t • U) ω (|t| * N) := by
  obtain ⟨b, hb, hs, hn, hU⟩ := hU
  refine ⟨fun a => |t| * b a, fun a => mul_nonneg (abs_nonneg _) (hb a), hs.mul_left _, ?_, ?_⟩
  · rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hn (abs_nonneg _)
  · intro a
    rw [mul_div_assoc]
    exact trunc_smul (hU a) t

theorem vec_formal_smul {ω : Leg X X' → ℝ} {F : Formal X X'} {U : FormalVec X X'}
    {N M : ℝ} (hF : TruncatedNormLe F ω N) (hU : VectorNormLe U ω M) :
    VectorNormLe (F • U) ω (8 * (N * M)) := by
  obtain ⟨b, hb, hs, hn, hU⟩ := hU
  have hN := trunc_nonneg hF
  refine ⟨fun a => 8 * N * b a, fun a => mul_nonneg (by positivity) (hb a), hs.mul_left _, ?_, ?_⟩
  · rw [tsum_mul_left]
    calc
      _ ≤ 8 * N * M := mul_le_mul_of_nonneg_left hn (by positivity)
      _ = _ := by ring
  · intro a
    convert trunc_mul hF (hU a) using 1
    rw [mul_div_assoc, mul_assoc]

theorem trunc_dot {ω : Leg X X' → ℝ} {U V : FormalVec X X'} {N M : ℝ}
    (hω : ∀ a, 1 ≤ ω a) (hU : VectorNormLe U ω N) (hV : VectorNormLe V ω M) :
    TruncatedNormLe (formalDot U V) ω (64 * (N * M)) := by
  obtain ⟨b, hb, hbs, hbn, hU⟩ := hU
  obtain ⟨d, hd, hds, hdn, hV⟩ := hV
  have hw (a : Leg X X') : 0 < ω a := zero_lt_one.trans_le (hω a)
  have hs : Summable (fun p : Leg X X' × Leg X X' => b p.1 * d p.2) :=
    hbs.mul_of_nonneg hds hb hd
  have h (p : Leg X X' × Leg X X') :
      TruncatedNormLe (U p.1 * V p.2 * PowerSeries.C (letter p.1 p.2)) ω
        (64 * (b p.1 * d p.2)) := by
    have ht := trunc_mul (trunc_mul (hU p.1) (hV p.2))
      (trunc_C (normLe_letter hω p.1 p.2))
    convert ht using 1
    field_simp [(hw p.1).ne', (hw p.2).ne']
    ring
  apply trunc_mono (trunc_formalSum hω h (hs.mul_left 64))
  rw [tsum_mul_left, hs.tsum_prod]
  simp only [tsum_mul_left, tsum_mul_right]
  exact mul_le_mul_of_nonneg_left (mul_le_mul hbn hdn (tsum_nonneg hd)
    ((tsum_nonneg hb).trans hbn)) (by norm_num)

/-- Tangential projection uses one scalar product and one vector multiplication. -/
theorem vec_tang {ω : Leg X X' → ℝ} {T U : FormalVec X X'} {N M : ℝ}
    (hω : ∀ a, 1 ≤ ω a) (hT : VectorNormLe T ω N) (hU : VectorNormLe U ω M) :
    VectorNormLe (formalTang T U) ω (M + 8 * ((64 * (N * M)) * N)) :=
  vec_sub hω hU (vec_formal_smul (trunc_dot hω hT hU) hT)

/-- A summable family of vector bounds controls the coefficientwise vector sum. -/
theorem vec_formalSum {ι : Type*} {ω : Leg X X' → ℝ} {U : ι → FormalVec X X'}
    {N : ι → ℝ} (hω : ∀ a, 1 ≤ ω a)
    (hU : ∀ i, VectorNormLe (U i) ω (N i)) (hN : Summable N) :
    VectorNormLe (fun a => formalSum fun i => U i a) ω (∑' i, N i) := by
  choose b hb hbs hbn h using hU
  have ht : Summable (fun i => ∑' a, b i a) :=
    hN.of_nonneg_of_le (fun i => tsum_nonneg (hb i)) hbn
  have hs : Summable (fun p : ι × Leg X X' => b p.1 p.2) :=
    (summable_prod_of_nonneg (fun p => hb p.1 p.2)).mpr ⟨hbs, ht⟩
  have hs' : Summable (fun p : Leg X X' × ι => b p.2 p.1) :=
    (Equiv.prodComm (Leg X X') ι).summable_iff.mpr hs
  obtain ⟨hcol, htotal⟩ := (summable_prod_of_nonneg (fun p => hb p.2 p.1)).mp hs'
  refine ⟨fun a => ∑' i, b i a, fun a => tsum_nonneg (fun i => hb i a), htotal, ?_, ?_⟩
  · calc
      _ = ∑' p : Leg X X' × ι, b p.2 p.1 := hs'.tsum_prod.symm
      _ = ∑' p : ι × Leg X X', b p.1 p.2 :=
        (Equiv.prodComm (Leg X X') ι).tsum_eq (fun p => b p.1 p.2)
      _ = _ := hs.tsum_prod
      _ ≤ _ := ht.tsum_le_tsum hbn hN
  · intro a
    have ha : Summable (fun i => b i a / ω a) := (hcol a).div_const _
    rw [← tsum_div_const]
    exact trunc_formalSum hω (fun i => h i a) ha

/-- Application of a scalar kernel with a summable row majorant. -/
theorem vec_kernel {ι κ : Type*} {ω : Leg X X' → ℝ} {U : ι → FormalVec X X'}
    {N : ι → ℝ} (hω : ∀ a, 1 ≤ ω a) (hU : ∀ i, VectorNormLe (U i) ω (N i))
    (A : κ → ι → ℝ) (k : κ) (hs : Summable fun i => |A k i| * N i) :
    VectorNormLe (kerVec A U k) ω (∑' i, |A k i| * N i) :=
  vec_formalSum hω (fun i => vec_real_smul (hU i) (A k i)) hs

end SigmaModel.FormalBoundsEstimates
