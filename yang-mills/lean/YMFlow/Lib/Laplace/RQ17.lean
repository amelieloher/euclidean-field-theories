module

public import YMFlow.Lib.Laplace.RQ9
public import YMFlow.Lib.Taylor.RQ2
public import YMFlow.M2.Statements.OneLoop

/-!
# Convexity of `Φ` in the exponential coordinates of the free links

The second derivative along `t ↦ A₀ + t·ext(v)` is `Σ_{p,p'} v_p (D²Φ)_{pp'} v_{p'}` with the matrix `hessExpT`
(l.criticalfield (i)), so a lower bound `HessGeT … c_H` gives `c_H ‖v‖²`.

Taken from `YMFlow.M3.Proofs.Reproduction.Conv`, only the declarations
that the requested files need.
-/

@[expose] public section

noncomputable section

open Set Metric Filter Topology
open YMFlow.Lib.SUChart (coordE coordE_apply)

namespace YMFlow.Lib.Laplace

open YMFlow.Lib.Taylor (dirLin dirLin_apply)

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

theorem iteratedFDeriv_two_comp {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (F : Y → ℝ) (A₀ : Y) (hF : ContDiffAt ℝ 2 F A₀) (Lm : X →L[ℝ] Y) (m : Fin 2 → X) :
    iteratedFDeriv ℝ 2 (fun t => F (A₀ + Lm t)) 0 m = fderiv ℝ (fderiv ℝ F) A₀ (Lm (m 0)) (Lm (m 1)) := by
  have hF' : ContDiffAt ℝ 2 F (A₀ + Lm 0) := by rwa [map_zero, add_zero]
  have hG : ContDiffAt ℝ 2 (fun A => F (A₀ + A)) (Lm 0) := hF'.comp _ (contDiffAt_const.add contDiffAt_id)
  have h := YMFlow.Lib.Taylor.iteratedFDeriv_comp_clm_at (f := fun A => F (A₀ + A)) Lm hG le_rfl
  rw [show (fun t => F (A₀ + Lm t)) = (fun A => F (A₀ + A)) ∘ Lm from rfl, h,
    ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero, iteratedFDeriv_comp_add_left, add_zero,
    iteratedFDeriv_two_apply]

theorem iteratedDeriv_two_line {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (F : Y → ℝ) (A₀ : Y)
    (hF : ContDiffAt ℝ 2 F A₀) (D : Y) :
    iteratedDeriv 2 (fun t : ℝ => F (A₀ + t • D)) 0 = fderiv ℝ (fderiv ℝ F) A₀ D D := by
  rw [iteratedDeriv_eq_iteratedFDeriv]
  have h := iteratedFDeriv_two_comp F A₀ hF ((ContinuousLinearMap.id ℝ ℝ).smulRight D) (fun _ => 1)
  simpa using h

theorem dirDeriv_two {L : ℕ+} (F : Field (Torus L) (Lie N) → ℝ) (A₀ : Field (Torus L) (Lie N))
    (hF : ContDiffAt ℝ 2 F A₀) (e e' : Link (Torus L)) (X X' : Lie N) :
    dirDeriv F A₀ ![e, e'] ![X, X'] = fderiv ℝ (fderiv ℝ F) A₀ (atLink e X) (atLink e' X') := by
  unfold dirDeriv
  have h := iteratedFDeriv_two_comp F A₀ hF (dirLin ![e, e'] ![X, X']) (fun i => Pi.single i 1)
  have he : (fun t : Fin 2 → ℝ => F (A₀ + ∑ i, t i • atLink (![e, e'] i) (![X, X'] i))) =
      fun t => F (A₀ + dirLin ![e, e'] ![X, X'] t) := funext fun t => by rw [dirLin_apply]
  rw [he, h]
  simp [dirLin_apply]

theorem extL_eq_sum {b : ℕ} {L : ℕ+} (v : EuclideanSpace ℝ (FreeT b L × LieIdx N)) :
    extL b L v = ∑ q, v q • atLink q.1.1 (lieBasis N q.2) := by
  funext e
  rw [Finset.sum_apply]
  by_cases he : inTreeT b e
  · rw [extL_tree v he]
    refine (Finset.sum_eq_zero fun q _ => ?_).symm
    have hq : q.1.1 ≠ e := fun h => q.1.2 (h ▸ he)
    simp [atLink, Ne.symm hq]
  · rw [show e = (⟨e, he⟩ : FreeT b L).1 from rfl, extL_free, coordE_apply, Fintype.sum_prod_type,
      Finset.sum_eq_single (⟨e, he⟩ : FreeT b L)]
    · simp [atLink]
    · intro f _ hf
      have hf' : f.1 ≠ e := fun h => hf (Subtype.ext h)
      simp [atLink, Ne.symm hf']
    · simp

/-- The free coordinates `(link, index)` of `hessExpT` and those of the Euclidean space. -/
def freeEquiv (b : ℕ) (L : ℕ+) (N : ℕ) : FreeLinkT b L N ≃ FreeT b L × LieIdx N where
  toFun p := (⟨p.1.1, p.2⟩, p.1.2)
  invFun q := ⟨(q.1.1, q.2), q.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The second derivative along a line of free directions is at least `c_H ‖v‖²`.** -/
theorem hess_line_ge (K : Construction N ε) (W0 : LocalAction N c Cj) {Lc : ℕ+}
    (V : Field (Torus Lc) (SU N)) (A₀ : Field (Torus (K.fineSide Lc)) (Lie N))
    (hF : ContDiffAt ℝ 2 (fun A => torusPhi K W0 (expField A) V) A₀) {cH : ℝ}
    (hH : _root_.YMFlow.M2.HessGeT (hessExpT K W0 V A₀) cH) (v : EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N)) :
    cH * ‖v‖ ^ 2 ≤
      iteratedDeriv 2 (fun t : ℝ => torusPhi K W0 (expField (A₀ + t • extL K.b (K.fineSide Lc) v)) V) 0 := by
  set F := fun A => torusPhi K W0 (expField A) V with hFdef
  set σ := freeEquiv K.b (K.fineSide Lc) N
  set M := fderiv ℝ (fderiv ℝ F) A₀
  have h1 := iteratedDeriv_two_line F A₀ hF (extL K.b (K.fineSide Lc) v)
  rw [show (fun t : ℝ => torusPhi K W0 (expField (A₀ + t • extL K.b (K.fineSide Lc) v)) V) =
    fun t => F (A₀ + t • extL K.b (K.fineSide Lc) v) from rfl, h1, extL_eq_sum]
  have hexp : M (∑ q, v q • atLink q.1.1 (lieBasis N q.2)) (∑ q, v q • atLink q.1.1 (lieBasis N q.2)) =
      ∑ q, ∑ q', v q * M (atLink q.1.1 (lieBasis N q.2)) (atLink q'.1.1 (lieBasis N q'.2)) * v q' := by
    have hw : ∀ w, M w (∑ q', v q' • atLink q'.1.1 (lieBasis N q'.2)) =
        ∑ q', v q' * M w (atLink q'.1.1 (lieBasis N q'.2)) := fun w => by
      rw [map_sum]; simp only [map_smul, smul_eq_mul]
    have hw2 : ∀ x, M (∑ q, v q • atLink q.1.1 (lieBasis N q.2)) x =
        ∑ q, v q * M (atLink q.1.1 (lieBasis N q.2)) x := fun x => by
      show M.flip x (∑ q, v q • atLink q.1.1 (lieBasis N q.2)) = _
      rw [map_sum]
      simp only [map_smul, smul_eq_mul, ContinuousLinearMap.flip_apply]
    rw [hw]
    simp only [hw2, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun q' _ => ?_
    ring
  rw [hexp]
  have hent : ∀ p p' : FreeLinkT K.b (K.fineSide Lc) N, hessExpT K W0 V A₀ p p' =
      M (atLink (σ p).1.1 (lieBasis N (σ p).2)) (atLink (σ p').1.1 (lieBasis N (σ p').2)) := fun p p' =>
    dirDeriv_two F A₀ hF _ _ _ _
  have hH' := hH (fun p => v (σ p))
  simp only [hent] at hH'
  have hn : ‖v‖ ^ 2 = ∑ q, v q ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp [Real.norm_eq_abs, sq_abs]
  rw [hn]
  rw [Fintype.sum_equiv σ (fun p => v (σ p) ^ 2) (fun q => v q ^ 2) (fun _ => rfl),
    Fintype.sum_equiv σ _ (fun q => ∑ q', v q * M (atLink q.1.1 (lieBasis N q.2))
      (atLink q'.1.1 (lieBasis N q'.2)) * v q') (fun p => by
        exact Fintype.sum_equiv σ _ _ (fun _ => rfl))] at hH'
  exact hH'

end YMFlow.Lib.Laplace
