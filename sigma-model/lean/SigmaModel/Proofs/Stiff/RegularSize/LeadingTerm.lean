module

public import SigmaModel.Proofs.Stiff.RegularSize.ConditionalTop
public import SigmaModel.Proofs.Stiff.RegularSize.WardContraction
import SigmaModel.Proofs.Pred.Distance.GridDistance
import SigmaModel.Proofs.Compact.MinimumMatch.GridGeometry

/-! # The highest incoming derivative in the bare mean (P2:L2654–2666) -/

public section

namespace SigmaModel.RegularSizeEstimate

open Compact Stiff

/-- First-jet locality at a site can be moved to the anchor, at a cost in the fine metric. -/
private theorem reanchor_prediction {g : Grid} (hg : g.Legal) {a : ℝ} (ha : 0 ≤ a)
    (x y : g.X) (Y : g.Y) :
    Real.exp (-a * siteDist (g.index y) Y) ≤
      Real.exp (2*a) * Real.exp (-a * siteDist (g.index x) Y) *
        Real.exp ((a/g.L) * siteDist x y) := by
  have hl : 0 < (g.L : ℝ) := by exact_mod_cast (show 0 < g.L by have := hg.2.1; omega)
  have hf := (CutGridDistance.proof.1 g hg).1 x y
  have hx : (siteDist (g.index x) (g.index y) : ℝ) ≤ 2 + siteDist x y / (g.L : ℝ) := by
    rw [← sub_le_iff_le_add', le_div_iff₀ hl]
    linarith
  have hy : (siteDist (g.index x) Y : ℝ) ≤
      siteDist (g.index x) (g.index y) + (siteDist (g.index y) Y : ℝ) := by
    exact_mod_cast Bg.PathGeometry.dist_triangle (g.index x) (g.index y) Y
  have h : (siteDist (g.index x) Y : ℝ) ≤ 2 + siteDist x y / (g.L : ℝ) +
      (siteDist (g.index y) Y : ℝ) := by linarith
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hh := mul_le_mul_of_nonneg_left h ha
  linarith only [hh, show a * (siteDist x y / (g.L : ℝ)) = a / g.L * siteDist x y by ring]

/-- Full highest-order contraction. The coefficient of the highest incoming derivative
is fixed before the block side, and the correction uses only the preceding derivative. -/
theorem conditional_highest_derivative (d n : ℕ) {a B csp cprev : ℝ}
    (ha : 0 < a) (hB : 0 < B) (hcsp : 0 < csp) (hcprev : 0 < cprev) :
    ∃ Ctop Cprev : ℝ, 0 < Ctop ∧ 0 < Cprev ∧
    ∀ (g : Grid) (D : ConditionalData g d), g.Legal →
      2*((n+1 : ℕ) : ℝ)*a ≤ csp*g.L → (n : ℝ)*(a/g.L) ≤ cprev/2 →
      (∀ x, ∑ Y, g.P D.φ D.incoming.K x Y = 1) →
      g.PredictionBound D.φ D.incoming.K a B →
      0 < D.tests.τ → D.tests.τ ≤ 1 → D.tests.τ ≤ (g.L : ℝ)⁻¹ →
      ∀ V : Config g.Y (d+1), (∀ e, chord V e ≤ D.tests.τ) →
      (∀ x, 3/4 ≤ ‖g.predict D.φ D.incoming.K V x‖) →
      ∀ (E : Frame d g.X), Stiff.IsFrame (D.pred V) E → ∀ (z : EuclidCoords g.X d),
      ∀ (q : Config g.X (d+1)), (∀ x, (q x : Amb (d+1)) = D.q V E z x) →
      ∀ (F : Config g.X (d+1) → ℝ) (Mtop Mprev τ : ℝ), 0 ≤ Mtop → 0 ≤ Mprev →
      ContDiffOn ℝ (↑(⊤ : ENat)) (normalizedExtension F) (ambientChart (chart τ)) →
      (∀ r q, q ∈ chart τ → F (rotConfig r q) = F q) → q ∈ chart τ →
      (∀ (Z : Fin (n+2) → g.X) (u : Fin (n+2) → Amb (d+1)), (∀ i, ‖u i‖ ≤ 1) →
        |jet F q Z u| ≤ Mtop * Real.exp (-csp * diameter Z)) →
      (∀ (Z : Fin (n+1) → g.X) (u : Fin (n+1) → Amb (d+1)), (∀ i, ‖u i‖ ≤ 1) →
        |jet F q Z u| ≤ Mprev * Real.exp (-cprev * diameter Z)) →
      ∀ (I : Fin (n+2) → g.Y) (v : Fin (n+2) → Amb (d+1)), (∀ i, ‖v i‖ ≤ 1) →
      let J (i : Fin (n+2)) (x : g.X) :=
        jet (fun V' => D.q V' (D.localFrame V E V') z x) V ![I i] ![v i]
      |iteratedFDeriv ℝ (n+2) (normalizedExtension F) (fun y => (q y : Amb (d+1))) J| ≤
        (Ctop * Mtop * (g.L : ℝ)^(3 - ((n+2 : ℕ) : ℤ)) +
          Cprev * Mprev * (g.L : ℝ)^2) * Real.exp (-(a/4) * diameter I) := by
  obtain ⟨Ctop, hCtop, htop⟩ := conditional_top_contraction d (n+1) (by omega) ha hB hcsp
  obtain ⟨Cprev, hCprev, hprev⟩ := ward_correction_bound n ha hcprev
  obtain ⟨K, hK, hread⟩ := conditional_read_rotation_difference d ha hB
  set K' := (2+Real.exp (2*a))*K with hKdef
  have hK' : 0 < K' := by rw [hKdef]; positivity
  refine ⟨Ctop, Cprev*K'^(n+2), hCtop, by positivity, ?_⟩
  intro g D hg hL hL' hrow hP hτ hτ₁ hτL V hV hp E hE z q hq F Mtop Mprev τ hMt hMp
    hF hrot hq' hjt hjp I v hv J
  let Q := fun y => (q y : Amb (d+1))
  let A (x : g.X) : Fin (n+2) → Amb (d+1) →L[ℝ] Amb (d+1) :=
    Fin.cons 0 (fun i => tangentGenerator (Q x) (J i.succ x))
  let u (x : g.X) : Fin (n+2) → g.X → Amb (d+1) :=
    Fin.cons (Pi.single x (J 0 x)) (fun i : Fin (n+1) => J i.succ)
  let H := iteratedFDeriv ℝ (n+2) (normalizedExtension F) Q
  have ht := htop g D hg hL hrow hP hτ hτ₁ hτL V hV hp E hE z q hq F Mtop hMt hjt I v hv
  have hlocal (i : Fin (n+2)) (x : g.X) :
      ‖J i x‖ ≤ K * Real.exp (-a * siteDist (g.index x) (I i)) :=
    (hread g D hg hrow hP hτ hτ₁ hτL V hV hp E hE z x x (I i) (v i) (hv i)).1
  have hAloc (x : g.X) (i : Fin (n+2)) :
      ‖A x i‖ ≤ K' * Real.exp (-a * siteDist (g.index x) (I i)) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [A, Fin.cons_zero, norm_zero]
      positivity
    · simp only [A, Fin.cons_succ]
      have hq1 : ‖Q x‖ = 1 := by simp [Q]
      have h := norm_tangentGenerator_le (Q x) (J j.succ x)
      rw [hq1, mul_one] at h
      refine h.trans ((mul_le_mul_of_nonneg_left (hlocal j.succ x) (by positivity)).trans ?_)
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
      rw [hKdef]
      linarith [mul_nonneg (Real.exp_nonneg (2*a)) hK.le]
  have h0 (x : g.X) : u x 0 = Pi.single x (u x 0 x) := by simp [u]
  have hA (x : g.X) (i : Fin (n+2)) : Bg.SpinSkew (A x i) := by
    refine Fin.cases ?_ (fun j => tangentGenerator_skew _ _) i
    simp [A, Bg.SpinSkew]
  have huv (x : g.X) (i : Fin (n+2)) (y : g.X) :
      ‖u x i y‖ ≤ K' * Real.exp (-a * siteDist (g.index x) (I i)) *
        Real.exp ((a/g.L) * siteDist x y) := by
    have hnorm : ‖u x i y‖ ≤ ‖J i y‖ := by
      refine Fin.cases ?_ (fun _ => le_rfl) i
      by_cases h : y = x <;> simp [u, h]
    refine hnorm.trans ((hlocal i y).trans ?_)
    have he := mul_le_mul_of_nonneg_left (reanchor_prediction hg ha.le x y (I i)) hK.le
    refine he.trans ?_
    rw [← mul_assoc, ← mul_assoc, mul_comm K]
    gcongr
    rw [hKdef]
    nlinarith
  have herror := hprev g hg (d+1) F q I hF hrot hq' u A K' Mprev (a/g.L)
    hK'.le hMp (by positivity) hL' h0 (fun _ => rfl) hA hjp hAloc huv
  have hd (x : g.X) :
      (fun i => u x i - A x i ∘ Q) =
        Fin.cons (Pi.single x (J 0 x))
          (fun i : Fin (n+1) => J i.succ - tangentGenerator (Q x) (J i.succ x) ∘ Q) := by
    funext i
    refine Fin.cases ?_ (fun _ => rfl) i
    simp [u, A]
  have htop' : (∑ x, |H (fun i => u x i - A x i ∘ Q)|) ≤
      Ctop * Mtop * (g.L : ℝ)^(3 - ((n+2 : ℕ) : ℤ)) * Real.exp (-(a/4) * diameter I) := by
    simp_rw [hd]
    exact ht
  have hsum : H J = ∑ x, H (u x) := by
    let k : (g.X → Amb (d+1)) →L[ℝ] ℝ := H.toContinuousLinearMap J 0
    have hJ : (∑ x : g.X, Pi.single x (J 0 x)) = J 0 := by
      funext y
      simp [Finset.sum_apply]
    have hu' (x : g.X) : Function.update J 0 (Pi.single x (J 0 x)) = u x := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [u]
      · simp [u]
    have h := congrArg k hJ
    rw [map_sum] at h
    simpa only [k, ContinuousMultilinearMap.toContinuousLinearMap_apply,
      Function.update_eq_self, hu'] using h.symm
  change |H J| ≤ _
  rw [hsum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ x, (|H (fun i => u x i - A x i ∘ Q)| +
        |H (u x) - H (fun i => u x i - A x i ∘ Q)|) := by
      refine Finset.sum_le_sum fun x _ => ?_
      have h := abs_add_le (H (fun i => u x i - A x i ∘ Q))
        (H (u x) - H (fun i => u x i - A x i ∘ Q))
      rwa [add_comm, sub_add_cancel] at h
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      exact (add_le_add htop' herror).trans_eq (by ring)

end SigmaModel.RegularSizeEstimate
