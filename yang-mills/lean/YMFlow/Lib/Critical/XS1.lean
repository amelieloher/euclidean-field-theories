module

public import YMFlow.Lib.Critical.Critical01
public import YMFlow.Lib.Critical.Critical03
public import YMFlow.Lib.Critical.Critical05
public import YMFlow.Lib.Critical.Critical06
public import YMFlow.Lib.Resolvent.Resolvent01

/-!
# YMFlow.Lib.Critical.XS1

Library subject `Critical`: two arguments that the M2 proofs CritCoeff and CritField both wrote out, for their
own (different) structures `Pack`, stated here for their common hypotheses. Sources (the same text in both):

- `YMFlow.M2.Proofs.CritCoeff` (`Lat/Hess.lean`: the proof of `Pack.form_lower`; `Lat/Asm.lean`: the step `h4` of `Pack.exp_form`)
- `YMFlow.M2.Proofs.CritField` (`Lat/Hess.lean`, `Lat/Asm.lean`: the same)
-/

@[expose] public section

noncomputable section

open scoped ENNReal Topology
open Filter

namespace YMFlow.Lib.Critical

variable {N : ℕ} {ε : ℝ} {c₁ : ℝ} {R Rc : Type} [CommRing R] [CommRing Rc] [DecidableEq R] {c : ℝ} {Cj : ℕ → ℝ}
  {K : Construction N ε} {W : LocalTerms N c Cj} {h : SUFacts N c₁} {D : JetC K h}

omit [DecidableEq R] in
/-- A field that vanishes on the tree is the extension of its values on the free links. -/
theorem extF_lpOf_of_tree {L : Lat R Rc} {A₀ : Field R (Lie N)} {C : ℝ} (h0 : ∀ e, L.tree e → A₀ e = 0)
    (hb : ∀ e : L.Fr, ‖A₀ e.1‖ ≤ C) :
    L.extF (⇑(Lib.Resolvent.lpOf fun e => A₀ e.1 : FE L.Fr (Lie N))) = A₀ := by
  funext g
  by_cases hg : L.tree g
  · rw [L.extF_tree _ hg, h0 g hg]
  · rw [L.extF_free _ ⟨g, hg⟩]
    exact Lib.Resolvent.lpOf_apply (Lib.Resolvent.memℓp_of_bound hb) _

/-- **The lower bound** `cM/2` of the second derivative, from the flat lower bound `cM` at `0` and the decay of the
third derivative on the ball of radius `2r + ρB`. -/
theorem kmat_form_lower {L : Lat R Rc} {cM r ρB : ℝ}
    (hpos : ∀ (s : Finset L.Fr) (A : L.Fr → Lie N), cM * ∑ e ∈ s, ‖A e‖ ^ 2 ≤
      ∑ e ∈ s, ∑ e' ∈ s, inner ℝ ((latFam K W D.KJ D.CQ L).hk 0 e' e (A e)) (A e'))
    (hlt : 2 * r + ρB < D.ρ) (hdec : decM K W D.KJ D.CQ 3 * (2 * r + ρB) ≤ cM / 2)
    {z : L.ZP N} (hz : ‖z‖ ≤ 2 * r + ρB) (s : Finset (L.FL N)) (x : L.FL N → ℝ) :
    cM / 2 * ∑ p ∈ s, x p ^ 2 ≤
      ∑ p ∈ s, ∑ p' ∈ s, x p * kmat (bas (Lie N)) ((latFam K W D.KJ D.CQ L).hk z) (L.fl p) (L.fl p') * x p' := by
  classical
  have hT := latFam_good K W D L
  have hz' : z ∈ Metric.ball 0 D.ρ := by rw [mem_ball_zero_iff]; exact hz.trans_lt hlt
  set y : L.Fr × BIdx (Lie N) → ℝ := fun q => if (L.flE N).symm q ∈ s then x ((L.flE N).symm q) else 0
  set t : Finset L.Fr := s.image fun p => (L.fl p).1
  set A : L.Fr → Lie N := fun e => ∑ α, y (e, α) • bas (Lie N) α
  have hsum : ∀ f : L.Fr × BIdx (Lie N) → ℝ, (∀ q, (L.flE N).symm q ∉ s → f q = 0) →
      ∑ p ∈ s, f (L.fl p) = ∑ e ∈ t, ∑ α, f (e, α) := fun f hf => by
    rw [← Finset.sum_product' t Finset.univ fun e α => f (e, α)]
    refine (Finset.sum_map s (L.flE N).toEmbedding f).symm.trans ?_
    refine Finset.sum_subset (fun q hq => ?_) fun q _ hq => hf q fun hs => hq ?_
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_map.1 hq
      exact Finset.mem_product.2 ⟨Finset.mem_image.2 ⟨p, hp, rfl⟩, Finset.mem_univ _⟩
    · exact Finset.mem_map.2 ⟨_, hs, (L.flE N).apply_symm_apply q⟩
  have hy : ∀ p ∈ s, y (L.fl p) = x p := fun p hp => by
    show (if (L.flE N).symm (L.flE N p) ∈ s then x ((L.flE N).symm (L.flE N p)) else 0) = x p
    rw [Equiv.symm_apply_apply, if_pos hp]
  have hy0 : ∀ q, (L.flE N).symm q ∉ s → y q = 0 := fun q hq => if_neg hq
  have e1 : ∑ p ∈ s, x p ^ 2 = ∑ e ∈ t, ‖A e‖ ^ 2 := by
    rw [Finset.sum_congr rfl fun p hp => by rw [← hy p hp], hsum (fun q => y q ^ 2) fun q hq => by simp [hy0 q hq]]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← real_inner_self_eq_norm_sq, (bas (Lie N)).orthonormal.inner_sum]
    exact Finset.sum_congr rfl fun α _ => by simp [sq]
  have e2 : ∑ p ∈ s, ∑ p' ∈ s, x p * kmat (bas (Lie N)) ((latFam K W D.KJ D.CQ L).hk z) (L.fl p) (L.fl p') * x p' =
      ∑ e ∈ t, ∑ e' ∈ t, inner ℝ ((latFam K W D.KJ D.CQ L).hk z e' e (A e)) (A e') := by
    rw [Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun p' hp' => by rw [← hy p hp, ← hy p' hp'],
      Finset.sum_congr rfl fun p _ => hsum (fun q' => y (L.fl p) * kmat (bas (Lie N))
        ((latFam K W D.KJ D.CQ L).hk z) (L.fl p) q' * y q') fun q hq => by simp [hy0 q hq],
      hsum (fun q => ∑ e' ∈ t, ∑ α', y q * kmat (bas (Lie N)) ((latFam K W D.KJ D.CQ L).hk z) q (e', α') *
        y (e', α')) fun q hq => by simp [hy0 q hq]]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e' _ => ?_
    simp only [A, map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, kmat]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun α' _ => by ring
  rw [e1, e2]
  refine le_trans ?_ (hT.quad_lower (latFam_decay K W D L) hz' t A (hpos t A))
  refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have := (mul_le_mul_of_nonneg_left hz (decM_nonneg K W D.KJ_nonneg D.CQ_nonneg 3)).trans hdec
  linarith

end YMFlow.Lib.Critical
