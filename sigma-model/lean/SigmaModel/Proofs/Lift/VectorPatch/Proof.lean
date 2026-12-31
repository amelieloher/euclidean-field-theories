module

public import SigmaModel.Proofs.Lift.VectorPatch.Propagation

/-!
# LiftVectorPatch (L3917, L3950)

At iteration h the source lives on the radius h(2NR+R) neighbourhood.
An additional covariance range suffices to compare its Gaussian marginal.
-/

public section

namespace SigmaModel

open Bg LiftVectorPatchTools Matrix Finset Set
open scoped Matrix

noncomputable section

namespace LiftVectorPatch

variable {I : Type} [Fintype I] [DecidableEq I]

private def ball (d : I → I → ℝ) (S : Finset I) (r : ℝ) : Finset I := by
  classical
  exact univ.filter (fun i => i ∈ LiftWithin d S r)

omit [DecidableEq I] in
private theorem mem_ball (d : I → I → ℝ) (S : Finset I) (r : ℝ) (i : I) :
    i ∈ ball d S r ↔ ∃ j ∈ S, d j i ≤ r := by
  classical
  simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

omit [DecidableEq I] in
private theorem ball_mono (d : I → I → ℝ) (S : Finset I) {r r' : ℝ} (h : r ≤ r') :
    ball d S r ⊆ ball d S r' := by
  intro i hi
  obtain ⟨j, hj, hji⟩ := (mem_ball d S r i).mp hi
  exact (mem_ball d S r' i).mpr ⟨j, hj, hji.trans h⟩

omit [DecidableEq I] in
private theorem ball_extend (d : I → I → ℝ) (S : Finset I)
    (ht : ∀ i j k, d i k ≤ d i j + d j k) {r p : ℝ} {i j : I}
    (hi : i ∈ ball d S r) (hij : d i j ≤ p) : j ∈ ball d S (r + p) := by
  obtain ⟨k, hk, hki⟩ := (mem_ball d S r i).mp hi
  exact (mem_ball d S (r + p) j).mpr ⟨k, hk, (ht k i j).trans (add_le_add hki hij)⟩

private structure Geometry (d : I → I → ℝ) (R p : ℝ) (S U : Finset I)
    (P : Matrix I I ℝ) (Q : Matrix U U ℝ) (m : I → ℝ) (m' : U → ℝ)
    (W : (I → ℝ) → ℝ) (J : ℕ) : Prop where
  rnonneg : 0 ≤ R
  pnonneg : 0 ≤ p
  symm : ∀ i j, d i j = d j i
  diag : ∀ i, d i i = 0
  triangle : ∀ i j k, d i k ≤ d i j + d j k
  patch : ball d S ((J + 2 : ℝ) * (p + R)) ⊆ U
  pos : P.PosDef
  pos' : Q.PosDef
  zero : ∀ i j, p < d i j → P i j = 0
  zero' : ∀ i j : U, p < d i j → Q i j = 0
  cov : ∀ (i j : U), (∀ k, d i k ≤ p → k ∈ U) → P i j = Q i j
  mean : ∀ (i : U), (∀ k, d i k ≤ p → k ∈ U) → m i = m' i
  score : ∀ i, DependsOn (coordDeriv i W) {j | d i j ≤ R}
  jets : HasPolynomialJets W

private theorem patch_step {d : I → I → ℝ} {R p : ℝ} {S U : Finset I}
    {P : Matrix I I ℝ} {Q : Matrix U U ℝ} {m : I → ℝ} {m' : U → ℝ}
    {W : (I → ℝ) → ℝ} {J : ℕ} (h : Geometry d R p S U P Q m m' W J)
    (k : ℕ) (hk : k ≤ J) :
    PatchStep (ball d S (k * (p + R))) (ball d S (k * (p + R) + p))
      (ball d S ((k + 1 : ℝ) * (p + R))) U P Q m m' W := by
  let A := ball d S (k * (p + R))
  let D := ball d S (k * (p + R) + p)
  let B := ball d S ((k + 1 : ℝ) * (p + R))
  have hAD : A ⊆ D := ball_mono d S (by linarith [h.pnonneg])
  have hDB : D ⊆ B := ball_mono d S (by linarith [h.rnonneg])
  have ht : 0 ≤ p + R := add_nonneg h.pnonneg h.rnonneg
  have hkj : (k : ℝ) ≤ J := by exact_mod_cast hk
  have hB : B ⊆ U := (ball_mono d S (mul_le_mul_of_nonneg_right
    (by linarith : (k : ℝ) + 1 ≤ J + 2) ht)).trans h.patch
  have hrow (i : D) (l : I) (hl : d i l ≤ p) : l ∈ U := by
    have he := ball_extend d S h.triangle i.property hl
    have hr : k * (p + R) + p + p ≤ (J + 2 : ℝ) * (p + R) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hkj) ht, h.rnonneg]
    exact h.patch (ball_mono d S hr he)
  have hdist (i : I) (hi : i ∉ D) (j : I) (hj : j ∈ A) : p < d i j := by
    by_contra! hh
    apply hi
    apply ball_extend d S h.triangle hj
    rwa [h.symm]
  refine ⟨hAD, hDB, hB, h.pos, h.pos', fun i hi j hj => h.zero i j (hdist i hi j hj),
    fun i hi j hj => h.zero' i j (hdist i hi j hj), ?_, ?_, ?_, h.jets⟩
  · intro i j
    exact h.cov ⟨i, hB (hDB i.property)⟩ ⟨j, hB (hDB j.property)⟩ (hrow i)
  · intro i
    exact h.mean ⟨i, hB (hDB i.property)⟩ (hrow i)
  · intro i hi
    apply (h.score i).mono
    intro j hj
    have he := ball_extend d S h.triangle hi hj
    have hr : k * (p + R) + p + R = (k + 1 : ℝ) * (p + R) := by ring
    rwa [← hr]

private theorem iterate_local {d : I → I → ℝ} {R p : ℝ} {S U : Finset I}
    {P : Matrix I I ℝ} {Q : Matrix U U ℝ} {m : I → ℝ} {m' : U → ℝ}
    {W : (I → ℝ) → ℝ} {J : ℕ} (h : Geometry d R p S U P Q m m' W J)
    (F : (I → ℝ) → I → ℝ) (G : (U → ℝ) → U → ℝ)
    (hf : FieldPair (ball d S 0) U F G) (k : ℕ) (hk : k ≤ J) :
    FieldPair (ball d S (k * (p + R))) U ((liftInverseVectorStep P m W)^[k] F)
      ((liftInverseVectorStep Q m' (W ∘ liftZeroExtend U))^[k] G) := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    simp only [Function.iterate_succ_apply', Nat.cast_succ]
    exact step_local (patch_step h k (Nat.le_of_succ_le hk)) (ih (Nat.le_of_succ_le hk))

private theorem initial_pair (d : I → I → ℝ) (S U : Finset I)
    (hd : ∀ i, d i i = 0) (hSU : S ⊆ U) (F : (I → ℝ) → I → ℝ)
    (hf : ∀ i, HasPolynomialJets (fun z => F z i) ∧
      DependsOn (fun z => F z i) (S : Set I)) (hs : ∀ z i, i ∉ S → F z i = 0) :
    FieldPair (ball d S 0) U F (fun z i => F (liftZeroExtend U z) i) := by
  have hS : S ⊆ ball d S 0 := fun i hi => (mem_ball d S 0 i).mpr ⟨i, hi, (hd i).le⟩
  refine ⟨fun i => (hf i).1, fun i => (hf i).2.mono hS,
    fun z i hi => hs z i (fun hh => hi (hS hh)), ?_⟩
  intro z i
  apply (hf i).2
  intro j hj
  exact (extend_restrict U z ⟨j, hSU hj⟩).symm

end LiftVectorPatch

theorem LiftVectorPatch.proof : LiftVectorPatch.Stmt := by
  intro I _ _ d R hR hsym hdiag htri S U s c C J hU H linear W F hc hcC hH hlocal
    hW hF hsupport P P' m m' u u'
  let p := 2 * (⌈s ^ 2⌉₊ : ℝ) * R
  have hp : 0 ≤ p := by positivity
  have hcov := covariance_local d R hR hdiag htri H hlocal.1 s C
  have hcov' := covariance_local (fun i j : U => d i j) R hR
    (fun i => hdiag i) (fun i j k => htri i j k)
    (H.submatrix (Subtype.val : U → I) Subtype.val)
    (fun i j hij => hlocal.1 i j hij) s C
  have hpatch : LiftVectorPatch.ball d S ((J + 2 : ℝ) * (p + R)) ⊆ U := by
    intro i hi
    apply hU
    obtain ⟨j, hj, hji⟩ := (LiftVectorPatch.mem_ball _ _ _ _).mp hi
    exact ⟨j, hj, hji.trans_eq (by dsimp [p]; ring)⟩
  have hgeom : LiftVectorPatch.Geometry d R p S U P P' m m' W J := by
    refine ⟨hR, hp, hsym, hdiag, htri, hpatch, (LiftGaussian.proof c C hc hcC H s hH).1,
      (LiftGaussian.proof c C hc hcC _ s (spectral_submatrix U hH)).1,
      hcov.1, hcov'.1, hcov.2 U, ?_, hlocal.2, hW⟩
    intro i hi
    exact mean_local P U P' linear i
      (fun j hj => hcov.1 i j (lt_of_not_ge (fun hl => hj (hi j hl))))
      (fun j => hcov.2 U i j hi)
  have hSU : S ⊆ U := by
    intro i hi
    apply hpatch
    exact (LiftVectorPatch.mem_ball _ _ _ _).mpr ⟨i, hi, by rw [hdiag]; positivity⟩
  have hf := LiftVectorPatch.initial_pair d S U hdiag hSU F hF hsupport
  have hterm (k : ℕ) (hk : k ≤ J) :=
    wedge_local (LiftVectorPatch.patch_step hgeom k hk)
      (LiftVectorPatch.iterate_local hgeom F _ hf k hk)
  constructor
  · intro z i j
    change (∑ k ∈ range (J + 1), gaussianG1 P m
      ((liftInverseVectorStep P m W)^[k] F) z i j) = _
    unfold u'
    unfold liftInverseVector
    apply sum_congr rfl
    intro k hk
    exact (hterm k (Nat.le_of_lt_succ (mem_range.mp hk))).1 z i j
  · intro z i j hij
    change (∑ k ∈ range (J + 1), gaussianG1 P m
      ((liftInverseVectorStep P m W)^[k] F) z i j) = 0
    apply sum_eq_zero
    intro k hk
    exact (hterm k (Nat.le_of_lt_succ (mem_range.mp hk))).2 z i j hij

end
end SigmaModel
