module

public import SigmaModel.Defs.FormCalc.Basic
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap

/-! Pullback of a smooth test to selected site labels, for L4694 and L4710. -/

public section

open ContinuousAlternatingMap
namespace SigmaModel.PinIdentity

open FormCalc

variable {G H : Type*} [Fintype G] [Fintype H] {n p : ℕ}

/-- Restriction of ambient configurations to a specified collection of sites. -/
noncomputable def readSites (s : G → H) : (H → Amb n) →L[ℝ] (G → Amb n) :=
  ContinuousLinearMap.pi fun x => ContinuousLinearMap.proj (s x)

omit [Fintype G] [Fintype H] in
@[simp] theorem readSites_apply (s : G → H) (u : H → Amb n) (x : G) :
    readSites s u x = u (s x) := by
  unfold readSites
  rfl

/-- Pullback by a site restriction. -/
noncomputable def pullTest (s : G → H) (a : Smooth ℝ G n p) : Smooth ℝ H n p where
  toFun u := (a.toFun (readSites s u)).compContinuousLinearMap (readSites s)
  smooth := (compContinuousLinearMapCLM (𝕜 := ℝ) (ι := Fin p) (F := ℝ)
    (readSites (n := n) s)).contDiff.comp (a.smooth.comp (readSites s).contDiff)

omit [Fintype G] [Fintype H] in
private theorem read_frame (s : G → H) (hs : Function.Injective s)
    (q : Config H n) (x : G × Fin n) :
    readSites s (frame q (s x.1, x.2)) = frame (q ∘ s) x := by
  classical
  funext y
  simp only [readSites_apply, frame, ambFrame, ambient, Pi.single_apply]
  by_cases h : y = x.1
  · subst y
    simp
  · have hn : s y ≠ s x.1 := fun e => h (hs e)
    simp [h, hn]

omit [Fintype G] [Fintype H] in
private theorem read_frame_off (s : G → H) (q : Config H n) (x : H × Fin n)
    (hx : x.1 ∉ Set.range s) :
    readSites s (frame q x) = 0 := by
  classical
  funext y
  have hn : s y ≠ x.1 := fun h => hx ⟨y, h⟩
  simp [frame, ambFrame, hn]

private theorem pullTest_deriv (s : G → H) (a : Smooth ℝ G n p)
    (u v : H → Amb n) :
    fderiv ℝ (pullTest s a).toFun u v =
      (fderiv ℝ a.toFun (readSites s u) (readSites s v)).compContinuousLinearMap
        (readSites s) := by
  let P := compContinuousLinearMapCLM (𝕜 := ℝ) (ι := Fin p) (F := ℝ) (readSites (n := n) s)
  have h := P.hasFDerivAt.comp u
    ((a.smooth.differentiable (by simp) (readSites s u) |>.hasFDerivAt).comp u
      (readSites s).hasFDerivAt)
  exact congrArg (fun L => L v) h.fderiv

/-- Values of a pulled back form on the included labels. -/
theorem pullTest_val (s : G → H) (hs : Function.Injective s)
    (a : Smooth ℝ G n p) (q : Config H n) (I : Idx G n p) :
    (pullTest s a).val q (fun j => (s (I j).1, (I j).2)) = a.val (q ∘ s) I := by
  unfold Smooth.val Smooth.coeff pullTest
  change (a.toFun (readSites s (ambient q)))
    (fun k => readSites s (frame q (s (I k).1, (I k).2))) = _
  simp only [read_frame s hs]
  congr 1

/-- Exterior derivative of the pullback on the included labels. -/
theorem pullTest_ext (s : G → H) (hs : Function.Injective s)
    (a : Smooth ℝ G n p) (q : Config H n) (I : Idx G n (p + 1)) :
    (pullTest s a).ext (fun _ => 1) q (fun j => (s (I j).1, (I j).2)) =
      a.ext (fun _ => 1) (q ∘ s) I := by
  unfold Smooth.ext
  simp only [pullTest_deriv, compContinuousLinearMap_apply, Function.comp_def,
    read_frame s hs]
  have he : readSites s (ambient q) = ambient (q ∘ s) := by
    funext x
    exact readSites_apply s (ambient q) x
  rw [he]
  rfl

/-- Pullback components off the image vanish. -/
theorem pullTest_val_off (s : G → H) (a : Smooth ℝ G n p) (q : Config H n)
    (I : Idx H n p) (j : Fin p) (hj : (I j).1 ∉ Set.range s) :
    (pullTest s a).val q I = 0 := by
  unfold Smooth.val Smooth.coeff pullTest
  simp only [compContinuousLinearMap_apply]
  exact (a.toFun (readSites s (ambient q))).toAlternatingMap.map_coord_zero j
    (read_frame_off s q (I j) hj)

/-- Exterior derivative components off the image vanish. -/
theorem pullTest_ext_off (s : G → H) (a : Smooth ℝ G n p) (q : Config H n)
    (I : Idx H n (p + 1)) (j : Fin (p + 1)) (hj : (I j).1 ∉ Set.range s) :
    (pullTest s a).ext (fun _ => 1) q I = 0 := by
  unfold Smooth.ext
  apply Finset.sum_eq_zero
  intro k _
  rw [pullTest_deriv]
  by_cases h : k = j
  · subst k
    simp [read_frame_off s q (I j) hj]
  · obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq (Ne.symm h)
    have he : readSites s (frame q (I (k.succAbove l))) = 0 := by
      rw [hl]
      exact read_frame_off s q (I j) hj
    simp only [compContinuousLinearMap_apply]
    let T := fderiv ℝ a.toFun (readSites s (ambient q)) (readSites s (frame q (I k)))
    have hz : T (readSites s ∘ fun t => frame q (I (k.succAbove t))) = 0 :=
      T.toAlternatingMap.map_coord_zero l he
    rw [hz, mul_zero]

/-- Summing a component function supported on included sites amounts to a sum on
the smaller site set. -/
theorem sum_included (s : G → H) (hs : Function.Injective s) {A : Type*}
    [AddCommMonoid A] (f : Idx H n p → A)
    (hf : ∀ I, (∃ j, (I j).1 ∉ Set.range s) → f I = 0) :
    ∑ I, f I = ∑ I : Idx G n p, f (fun j => (s (I j).1, (I j).2)) := by
  classical
  let e : Idx G n p ↪ Idx H n p := ⟨fun I j => (s (I j).1, (I j).2), by
    intro I J h
    funext j
    exact Prod.ext (hs (congrArg Prod.fst (congrFun h j)))
      (congrArg (Prod.snd : H × Fin n → Fin n) (congrFun h j))⟩
  change _ = ∑ I, f (e I)
  rw [← Finset.sum_map Finset.univ e]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro I _ hI
  apply hf
  by_contra! h
  choose t ht using h
  exact hI (Finset.mem_map.mpr ⟨fun j => (t j, (I j).2), Finset.mem_univ _,
    funext fun j => Prod.ext (ht j) rfl⟩)

end SigmaModel.PinIdentity
