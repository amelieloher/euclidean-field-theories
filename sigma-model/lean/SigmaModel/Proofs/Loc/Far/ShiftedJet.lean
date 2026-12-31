module

public import SigmaModel.Proofs.Loc.ActionDerivative.Ambient
import SigmaModel.Proofs.Obs.Law.BlockKernel
public import SigmaModel.Proofs.Bg.Sphere.Rotations.WordFlow
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries

/-! Shifted time derivatives, with conjugated generators, for LocDerivativeFar (L3010, L3017). -/

public section

namespace SigmaModel.LocFar

open Classical LocDerivative

/-- The normalized action is the restriction of the smooth ambient logarithm. -/
theorem actionExtension {n : ℕ} (hn : 3 ≤ n) (X : TorusChain) (g : ℕ → StepGrid) (b : ℕ → ℝ)
    (β : ℝ) (A : ℕ → ℝ) (i : ℕ) (hsteps : ∀ k < i, (g k).IsRegular A ∧ 0 < b k) :
    ∃ F : (X.Grp i → Amb n) → ℝ, ContDiff ℝ (⊤ : ℕ∞) F ∧
      ∀ q : Config (X.Grp i) n, X.locAction g b β i q = F (Bg.ambientConfig q) := by
  let f := ambientDensity (n := n) X g b β i
  have ⟨hs, hp⟩ := ambientDensity_smooth_pos X BlockKernel.proof (by omega : 2 ≤ n)
    g b β A i hsteps
  have hZ := partition_pos X (by omega : 0 < n) β
  let Z := periodPartition (X.per 0).proj n β
  let F := fun v => -Real.log (f v / Z)
  refine ⟨F, ?_, ?_⟩
  · apply ContDiff.neg
    apply contDiff_iff_contDiffAt.mpr
    intro v
    change ContDiffAt ℝ (⊤ : ℕ∞) (Real.log ∘ (fun z => f z / Z)) v
    exact (Real.contDiffAt_log.mpr (div_pos (hp v) hZ).ne').comp v
      (hs.div_const Z).contDiffAt
  · intro q
    simp only [TorusChain.locAction, TorusChain.locDensity, F, f, Z,
      LocDerivative.ambientDensity_eq]

/-- Bounds on the ordered words of length one greater than the original word also bound each
derivative of its mixed time derivative throughout the cube. -/
theorem timeDerivativeBound {G : Type*} [Fintype G] {n : ℕ}
    (w : LocWord G n) (hw : w.IsUnit) (q : Config G n) (U : Config G n → ℝ)
    (F : (G → Amb n) → ℝ) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hU : ∀ p, U p = F (Bg.ambientConfig p)) (B : ℝ)
    (hB : ∀ w' : LocWord G n, w'.length = w.length + 1 → w'.IsUnit →
      ∀ p, |locWordDeriv w' U p| ≤ B) :
    let f := fun z => U (locSpinFlow w z q)
    ContDiff ℝ (w.length + 1 : ℕ) f ∧ ∀ (a : Fin w.length → ℝ) (j : Fin w.length),
      ‖fderiv ℝ (fun z => iteratedFDeriv ℝ w.length f z (fun k => Pi.single k 1)) a
          (Pi.single j 1)‖ ≤ B := by
  have hrot (w' : LocWord G n) (hw' : w'.IsUnit) (p : Config G n) :
      (fun a => U (locSpinFlow w' a p)) =
        fun a => F (Bg.rotFlow w' a (Bg.ambientConfig p)) := by
    funext a
    rw [hU, LocDerivative.ambient_locSpinFlow w' hw']
  change ContDiff ℝ (w.length + 1 : ℕ) (fun z => U (locSpinFlow w z q)) ∧ _
  let f := fun a => F (Bg.rotFlow w a (Bg.ambientConfig q))
  have hf : ContDiff ℝ (⊤ : ℕ∞) f :=
    hF.comp ((LocDerivative.rotFlow_smooth w).comp (contDiff_id.prodMk contDiff_const))
  have hf' : ContDiff ℝ (w.length + 1 : ℕ) f := hf.of_le (by simp)
  rw [hrot w hw q]
  refine ⟨hf', fun a j => ?_⟩
  let e : Fin w.length → (Fin w.length → ℝ) := fun k => Pi.single k 1
  let inds : Fin (w.length + 1) → Fin w.length := Fin.cons j id
  have hm : DifferentiableAt ℝ (iteratedFDeriv ℝ w.length f) a :=
    (hf'.differentiable_iteratedFDeriv (by
      exact_mod_cast Nat.lt_succ_self w.length)).differentiableAt
  have h := hm.iteratedFDeriv_succ_apply_left' (m := e ∘ inds)
  have ht : Fin.tail (e ∘ inds) = e := by
    funext k
    change e (inds k.succ) = e k
    simp [inds]
  have h0 : (e ∘ inds) 0 = e j := by simp [inds]
  rw [ht, h0] at h
  change ‖fderiv ℝ (fun z => iteratedFDeriv ℝ w.length f z e) a (e j)‖ ≤ B
  rw [← h]
  have hsk (c) (hc : c ∈ w) : Bg.SpinSkew c.2 := (hw c hc).1
  obtain ⟨w', hlen, hnotes, he⟩ := (Bg.RotWordFlow.proof n w F (Bg.ambientConfig q)
    hsk).2 (w.length + 1) (hF.of_le (by simp)) a inds
  have hw' : LocWord.IsUnit w' := by
    intro c hc
    obtain ⟨hs, k, _, hk⟩ := hnotes c hc
    exact ⟨hs, hk.trans_le (hw _ (List.get_mem _ _)).2⟩
  change iteratedFDeriv ℝ (w.length + 1) f a (e ∘ inds) = _ at he
  rw [he, ← LocDerivative.ambient_locSpinFlow w hw]
  have he' := (Bg.RotWordFlow.proof n w' F (Bg.ambientConfig (locSpinFlow w a q))
    (fun c hc => (hw' c hc).1)).1 (hF.of_le (by simp))
  rw [← he', ← hrot w' hw' (locSpinFlow w a q)]
  simpa only [locWordDeriv, Real.norm_eq_abs] using hB w' hlen hw' (locSpinFlow w a q)

end SigmaModel.LocFar
