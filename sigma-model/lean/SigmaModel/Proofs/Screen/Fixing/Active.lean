module

public import SigmaModel.Proofs.Screen.Fixing.Pasting

/-!
# Restricting the scalar test energy
Only active labels contribute to the derivative term of `ScreenFixDual`, L5820–L5822.
-/

@[expose] public section

namespace SigmaModel.ScreenFixing

open Bg FormCalc

variable {n t w : ℕ} {X E : Finset (Site t w)}

/-- The inclusion of the active labels into the full box. -/
def activeIncl (X E : Finset (Site t w)) (x : ↥(X \ E)) : X :=
  ⟨x, (Finset.mem_sdiff.mp x.2).1⟩

theorem activeIncl_injective (X E : Finset (Site t w)) :
    Function.Injective (activeIncl X E) :=
  fun _ _ h => Subtype.ext (congrArg (fun z : X => (z : Site t w)) h)

/-- The speed in the limiting scalar test, zero on the frozen sites. -/
noncomputable def activeSpeed (X E : Finset (Site t w)) (d : ℝ) (x : X) : ℝ :=
  if (x : Site t w) ∈ E then 0 else d

theorem activeSpeed_incl (d : ℝ) (x : ↥(X \ E)) :
    activeSpeed X E d (activeIncl X E x) = d := by
  simp [activeSpeed, activeIncl, (Finset.mem_sdiff.mp x.2).2]

private theorem active_sum (d : ℝ) (a : Smooth ℝ X n 0) (q : Config X n) :
    ∑ D, (a.ext (activeSpeed X E d) q D) ^ 2 =
      ∑ D : Idx ↥(X \ E) n 1,
        (a.ext (activeSpeed X E d) q (fun k => (activeIncl X E (D k).1, (D k).2))) ^ 2 := by
  classical
  let f (D : Idx ↥(X \ E) n 1) : Idx X n 1 := fun k => (activeIncl X E (D k).1, (D k).2)
  have hf : Function.Injective f := by
    intro D D' h
    funext k
    have hk := congrFun h k
    exact Prod.ext (activeIncl_injective X E (congrArg Prod.fst hk))
      (congrArg (fun p : X × Fin n => p.2) hk)
  change (∑ D, (a.ext (activeSpeed X E d) q D) ^ 2) =
    ∑ D, (a.ext (activeSpeed X E d) q (f D)) ^ 2
  rw [← Finset.sum_image (f := fun D => (a.ext (activeSpeed X E d) q D) ^ 2) hf.injOn]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro D _ hD
  have hE : ((D 0).1 : Site t w) ∈ E := by
    by_contra hn
    let x : ↥(X \ E) := ⟨(D 0).1, Finset.mem_sdiff.mpr ⟨(D 0).1.2, hn⟩⟩
    apply hD
    refine Finset.mem_image.mpr ⟨fun _ => (x, (D 0).2), Finset.mem_univ _, ?_⟩
    funext k
    fin_cases k
    rfl
  rw [scalarFun_ext]
  simp [activeSpeed, hE]

/-- Restricting a test with zero frozen speeds preserves its pointwise dual integrand. -/
theorem active_test (hfix : SmoothFormFix.Stmt) (d : ℝ)
    (ζ : Config X n) (e : Config ↥(X \ E) n → Config X n)
    (he : ∀ r k, e r (activeIncl X E k) = r k)
    (he' : ∀ r x, x ∉ Set.range (activeIncl X E) → e r x = ζ x)
    (a : Smooth ℝ X n 0) (G : Config ↥(X \ E) n → ℝ) :
    ∃ b : Smooth ℝ ↥(X \ E) n 0, ∀ r,
      testIntegrand (activeSpeed X E d) (fun _ => G r) a (e r) =
        testIntegrand (fun _ => d) G b r := by
  obtain ⟨b, hb, hd⟩ := hfix ℝ X ↥(X \ E) n 0 _ (activeIncl_injective X E) ζ e he he' a
  have hw : activeSpeed X E d ∘ activeIncl X E = fun _ => d :=
    funext (activeSpeed_incl d)
  refine ⟨b, fun r => ?_⟩
  unfold testIntegrand
  have hb' : b.val r default = a.val (e r) default :=
    (hb r default).trans (congrArg (a.val (e r)) (Subsingleton.elim _ _))
  rw [active_sum, ← hb']
  simp only [← hd, hw]

/-- A fibre test lifted along active restriction has the same pointwise energy. -/
theorem lift_active_test (d : ℝ) (a : Smooth ℝ ↥(X \ E) n 0) (q : Config X n) (g : ℝ) :
    testIntegrand (activeSpeed X E d) (fun _ => g) (liftTest (activeIncl X E) a) q =
      testIntegrand (fun _ => d) (fun _ => g) a (q ∘ activeIncl X E) := by
  have hw : activeSpeed X E d ∘ activeIncl X E = fun _ => d :=
    funext (activeSpeed_incl d)
  simp only [testIntegrand, liftTest_val, active_sum, liftTest_ext _ (activeIncl_injective X E), hw]

end SigmaModel.ScreenFixing
