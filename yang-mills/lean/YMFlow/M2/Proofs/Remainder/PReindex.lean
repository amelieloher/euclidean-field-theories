module

public import YMFlow.M2.Proofs.Remainder.PLat

/-!
# Fixing the first lift (09:24, "the link above the first one being fixed")

Let the terms `r_j` of `ℤ⁴` be indexed by `J ≃ I × ℤ⁴`, `j = bij(k, z)` with `r_{bij(k,z)} = r_{ι k} ∘ θ_{Lz}`
(`I` a fundamental domain of the translations by `Lℤ⁴`). If the torus derivative `S` is the sum over `k` of the
sums over all the lifts `(f_0, f_1, …)` of the derivatives of `r_{ι k}` at `per A`, then, writing `f_0 = e - Lz`
and translating by `Lz` (which fixes `per A`), `S = Σ_{f_1,…} Σ_j D r_j(per A)[e, f_1, …]`, provided these are
absolutely summable jointly.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.Remainder

open YMFlow

variable {N : ℕ} {L : ℕ+}

theorem dirDeriv_translate_links (g : Field ℤ (Lie N) → ℝ) (w : Pt ℤ) (B : Field ℤ (Lie N)) {k : ℕ}
    (es : Fin k → Link ℤ) (Xs : Fin k → Lie N) :
    dirDeriv (fun B' => g (translate w B')) B es Xs =
      dirDeriv g (translate w B) (fun i => ((es i).1 - w, (es i).2)) Xs := by
  have key : ∀ (f : Link ℤ) i, (((f.1 + w, f.2) : Link ℤ) = es i ↔ f = ((es i).1 - w, (es i).2)) := by
    intro f i
    simp only [Prod.ext_iff, eq_sub_iff_add_eq]
  have h : ∀ t : Fin k → ℝ, translate w (B + ∑ i, t i • atLink (es i) (Xs i)) =
      translate w B + ∑ i, t i • atLink ((es i).1 - w, (es i).2) (Xs i) := by
    intro t
    funext f
    simp only [translate, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, atLink, Pi.single_apply, key]
  unfold dirDeriv
  simp only [h]

/-- `(z, (f_i)) ↦ (e - Lz, (f_i - Lz))`. -/
def firstEquiv (L : ℕ+) (e : Link ℤ) {j' : ℕ} (es : Fin j' → Link (Torus L)) :
    Pt ℤ × (∀ i, Lifts L (es i)) ≃
      (∀ l, Lifts L ((Fin.cons (projLink L e) es : Fin (j' + 1) → Link (Torus L)) l)) where
  toFun p := Fin.cons (liftsEquiv L e p.1) (fun i => (liftShift L (es i) p.1).symm (p.2 i))
  invFun fs := ((liftsEquiv L e).symm (fs 0),
    fun i => liftShift L (es i) ((liftsEquiv L e).symm (fs 0)) (fs i.succ))
  left_inv p := by
    simp only [Fin.cons_zero, Equiv.symm_apply_apply, Fin.cons_succ, Equiv.apply_symm_apply]
  right_inv fs := by
    simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
    exact Fin.cons_self_tail fs

theorem firstEquiv_links (L : ℕ+) (e : Link ℤ) {j' : ℕ} (es : Fin j' → Link (Torus L)) (z : Pt ℤ)
    (fs : ∀ i, Lifts L (es i)) :
    (fun l => (firstEquiv L e es (z, fs) l).1) =
      fun l => (((Fin.cons e (fun i => (fs i).1) : Fin (j' + 1) → Link ℤ) l).1 - (L : ℤ) • z,
        ((Fin.cons e (fun i => (fs i).1) : Fin (j' + 1) → Link ℤ) l).2) := by
  funext l
  refine Fin.cases ?_ (fun i => ?_) l
  · rfl
  · rfl

/-- **Fixing the first lift.** -/
theorem reindex_periodic {I J : Type} (r : J → Field ℤ (Lie N) → ℝ) (ι : I → J)
    (bij : I × Pt ℤ ≃ J)
    (hcov : ∀ k z B, r (bij (k, z)) B = r (ι k) (translate ((L : ℤ) • z) B))
    (A : Field (Torus L) (Lie N)) (e : Link ℤ) {j' : ℕ} (es : Fin j' → Link (Torus L))
    (Xs : Fin (j' + 1) → Lie N) {S : ℝ}
    (hS : HasSum (fun k => ∑' fs : (∀ l, Lifts L
      ((Fin.cons (projLink L e) es : Fin (j' + 1) → Link (Torus L)) l)),
        dirDeriv (r (ι k)) (periodic L A) (fun l => (fs l).1) Xs) S)
    (hsum : Summable fun p : J × (∀ i, Lifts L (es i)) =>
      |dirDeriv (r p.1) (periodic L A) (Fin.cons e (fun i => (p.2 i).1)) Xs|) :
    S = ∑' fs : (∀ i, Lifts L (es i)), ∑' j,
      dirDeriv (r j) (periodic L A) (Fin.cons e (fun i => (fs i).1)) Xs := by
  set H : J × (∀ i, Lifts L (es i)) → ℝ := fun p =>
    dirDeriv (r p.1) (periodic L A) (Fin.cons e (fun i => (p.2 i).1)) Xs with hHdef
  have hH : Summable H := hsum.of_abs
  have hterm : ∀ k z (fs : ∀ i, Lifts L (es i)),
      dirDeriv (r (ι k)) (periodic L A) (fun l => (firstEquiv L e es (z, fs) l).1) Xs =
        H (bij (k, z), fs) := by
    intro k z fs
    have h1 : r (bij (k, z)) = fun B => r (ι k) (translate ((L : ℤ) • z) B) :=
      funext (hcov k z)
    simp only [hHdef, h1]
    rw [dirDeriv_translate_links, translate_periodic_L, firstEquiv_links]
  have hinj : ∀ k, Function.Injective fun p : Pt ℤ × (∀ i, Lifts L (es i)) =>
      ((bij (k, p.1), p.2) : J × (∀ i, Lifts L (es i))) := by
    intro k p p' h
    have h' : ((bij (k, p.1), p.2) : J × (∀ i, Lifts L (es i))) = (bij (k, p'.1), p'.2) := h
    simp only [Prod.mk.injEq] at h'
    have h1 := bij.injective h'.1
    simp only [Prod.mk.injEq] at h1
    exact Prod.ext h1.2 h'.2
  have hinner : ∀ k, ∑' fs : (∀ l, Lifts L
      ((Fin.cons (projLink L e) es : Fin (j' + 1) → Link (Torus L)) l)),
        dirDeriv (r (ι k)) (periodic L A) (fun l => (fs l).1) Xs =
      ∑' z, ∑' fs, H (bij (k, z), fs) := by
    intro k
    rw [← (firstEquiv L e es).tsum_eq]
    have e1 : (fun p : Pt ℤ × (∀ i, Lifts L (es i)) =>
        dirDeriv (r (ι k)) (periodic L A) (fun l => (firstEquiv L e es p l).1) Xs) =
        fun p => H (bij (k, p.1), p.2) := funext fun p => hterm k p.1 p.2
    rw [e1]
    exact (hH.comp_injective (hinj k)).tsum_prod
  have hJ : Summable fun j => ∑' fs, H (j, fs) := hH.prod
  have hG : Summable fun kz : I × Pt ℤ => ∑' fs, H (bij kz, fs) :=
    (bij.summable_iff (f := fun j => ∑' fs, H (j, fs))).2 hJ
  have hG' : Summable fun kz : I × Pt ℤ => ∑' fs, H (bij (kz.1, kz.2), fs) := hG
  calc S = ∑' k, ∑' z, ∑' fs, H (bij (k, z), fs) := by
        rw [← hS.tsum_eq]
        exact tsum_congr hinner
    _ = ∑' kz : I × Pt ℤ, ∑' fs, H (bij kz, fs) := (hG'.tsum_prod).symm
    _ = ∑' j, ∑' fs, H (j, fs) := bij.tsum_eq (fun j => ∑' fs, H (j, fs))
    _ = ∑' fs, ∑' j, H (j, fs) :=
        (Summable.tsum_comm (f := fun j fs => H (j, fs)) hH).symm

end YMFlow.M2.Proofs.Remainder
