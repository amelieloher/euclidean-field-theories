module

public import SigmaModel.Defs.Field.Dual

/-! # Local tests for the conditional dual

Evaluation and differentiation after restricting or relabelling the tests at L7503–L7513
and L7656–L7660.
-/

public section

open scoped ComplexConjugate

namespace SigmaModel.PointDual

variable {ι κ : Type*} {n : ℕ}

private noncomputable def selected (j : κ ↪ ι) (S : Finset κ) (x : ι) : Option S := by
  classical
  exact if h : ∃ y : S, j y = x then some h.choose else none

private theorem selected_eq_some (j : κ ↪ ι) (S : Finset κ) (x : ι) (y : S) :
    selected j S x = some y ↔ j y = x := by
  classical
  by_cases h : ∃ y : S, j y = x
  · simp only [selected, dite_eq_left h, Option.some.injEq]
    exact ⟨fun he => he ▸ h.choose_spec,
      fun he => Subtype.ext (j.injective (h.choose_spec.trans he.symm))⟩
  · simp only [selected, dite_eq_right h, reduceCtorEq, false_iff]
    exact fun he => h ⟨y, he⟩

private noncomputable def project (F : LocalFun ι n) (j : κ ↪ ι) (S : Finset κ) :
    (S → Amb n) →L[ℝ] (F.sites → Amb n) :=
  ContinuousLinearMap.pi fun x =>
    (selected j S x).elim 0 ContinuousLinearMap.proj

private noncomputable def offset (F : LocalFun ι n) (j : κ ↪ ι) (S : Finset κ)
    (c : ι → Amb n) : F.sites → Amb n :=
  fun x => (selected j S x).elim (c x) (fun _ => 0)

/-- Insert fixed ambient coordinates and relabel the variable coordinates. -/
noncomputable def pullback (F : LocalFun ι n) (j : κ ↪ ι) (S : Finset κ)
    (c : ι → Amb n) : LocalFun κ n where
  sites := S
  toFun v := F.toFun (project F j S v + offset F j S c)
  smooth := F.smooth.comp ((project F j S).contDiff.add contDiff_const)

private theorem project_add_offset (F : LocalFun ι n) (j : κ ↪ ι) (S : Finset κ)
    (c : ι → Amb n) (v : S → Amb n) (x : F.sites) :
    (project F j S v + offset F j S c) x = (selected j S x).elim (c x) v := by
  simp only [project, ContinuousLinearMap.coe_pi', Pi.add_apply, offset]
  cases selected j S (x : ι) <;> simp

/-- The inserted ambient coordinates reproduce the given configuration on the test support. -/
private theorem pullback_coords (F : LocalFun ι n) (j : κ ↪ ι) (S : Finset κ)
    (c : ι → Amb n) (q : Config κ n) (p : Config ι n)
    (hcov : ∀ y, j y ∈ F.sites → y ∈ S)
    (hj : ∀ y, p (j y) = q y)
    (hc : ∀ x ∉ Set.range j, (p x : Amb n) = c x) :
    project F j S (fun y => (q y : Amb n)) + offset F j S c =
      fun x : F.sites => (p x : Amb n) := by
  funext x
  rw [project_add_offset]
  by_cases h : (x : ι) ∈ Set.range j
  · obtain ⟨y, hy⟩ := h
    have hyS := hcov y (hy.symm ▸ x.property)
    rw [(selected_eq_some j S x ⟨y, hyS⟩).2 hy]
    simpa only [Option.elim_some, ← hy] using (congrArg Subtype.val (hj y)).symm
  · have hn : selected j S x = none := by
      cases he : selected j S x with
      | none => rfl
      | some y => exact (h ⟨y, (selected_eq_some j S x y).1 he⟩).elim
    simpa only [hn, Option.elim_none] using (hc x h).symm

/-- Values agree after inserting the exterior and relabelling the region. -/
theorem pullback_val (F : LocalFun ι n) (j : κ ↪ ι) (S : Finset κ)
    (c : ι → Amb n) (q : Config κ n) (p : Config ι n)
    (hcov : ∀ y, j y ∈ F.sites → y ∈ S)
    (hj : ∀ y, p (j y) = q y)
    (hc : ∀ x ∉ Set.range j, (p x : Amb n) = c x) :
    (pullback F j S c).val q = F.val p := by
  simpa only [LocalFun.val, pullback] using congrArg F.toFun
    (pullback_coords F j S c q p hcov hj hc)

open Classical in
private theorem project_single (F : LocalFun ι n) (j : κ ↪ ι) (S : Finset κ)
    (y : S) (v : Amb n) (x : F.sites) :
    project F j S (Pi.single y v) x = if (x : ι) = j y then v else 0 := by
  classical
  simp only [project, ContinuousLinearMap.coe_pi']
  by_cases hx : (x : ι) = j y
  · rw [(selected_eq_some j S x y).2 hx.symm, ite_eq_left hx]
    simp
  · rw [ite_eq_right hx]
    cases he : selected j S x with
    | none => rfl
    | some z =>
      have hz : z ≠ y := fun h => hx ((selected_eq_some j S x y).1 (h ▸ he)).symm
      simp [Pi.single_eq_of_ne hz]

private theorem pullback_ambGrad (F : LocalFun ι n) (j : κ ↪ ι) (S : Finset κ)
    (c : ι → Amb n) (q : Config κ n) (p : Config ι n)
    (hcov : ∀ y, j y ∈ F.sites → y ∈ S)
    (hj : ∀ y, p (j y) = q y)
    (hc : ∀ x ∉ Set.range j, (p x : Amb n) = c x) (y : κ) (i : Fin n) :
    (pullback F j S c).ambGrad q y i = F.ambGrad p (j y) i := by
  classical
  by_cases hy : y ∈ S
  · let a : S → Amb n := fun x => q x
    let b : (S → Amb n) → (F.sites → Amb n) := fun v => project F j S v + offset F j S c
    have hb : HasFDerivAt b (project F j S) a := (project F j S).hasFDerivAt.add_const _
    have hd := ((F.smooth.differentiable (by simp) (b a)).hasFDerivAt.comp a hb).fderiv
    have hy' : y ∈ (pullback F j S c).sites := hy
    simp only [LocalFun.ambGrad, hy', dite_true]
    change fderiv ℝ (F.toFun ∘ b) a (Pi.single ⟨y, hy⟩ _) = _
    rw [hd, ContinuousLinearMap.comp_apply]
    change fderiv ℝ F.toFun
      (project F j S a + offset F j S c) _ = _
    rw [pullback_coords F j S c q p hcov hj hc]
    by_cases h : j y ∈ F.sites
    · rw [dite_eq_left h]
      congr 1
      ext x : 1
      rw [project_single]
      by_cases he : (x : ι) = j y
      · have hx : x = ⟨j y, h⟩ := Subtype.ext he
        simp [hx]
      · have hx : x ≠ ⟨j y, h⟩ := fun he' => he (congrArg Subtype.val he')
        simp [he, Pi.single_eq_of_ne hx]
    · rw [dite_eq_right h]
      have hz : project F j S (Pi.single ⟨y, hy⟩ (EuclideanSpace.single i (1 : ℝ))) = 0 := by
        funext x
        have he : (x : ι) ≠ j y := fun he => h (he ▸ x.property)
        rw [project_single, ite_eq_right he]
        rfl
      rw [hz, map_zero]
  · have h : j y ∉ F.sites := fun h => hy (hcov y h)
    have hy' : y ∉ (pullback F j S c).sites := hy
    simp [LocalFun.ambGrad, hy', h]

/-- The gradient at a variable spin is the corresponding original gradient. -/
theorem pullback_grad (F : LocalFun ι n) (j : κ ↪ ι) (S : Finset κ)
    (c : ι → Amb n) (q : Config κ n) (p : Config ι n)
    (hcov : ∀ y, j y ∈ F.sites → y ∈ S)
    (hj : ∀ y, p (j y) = q y)
    (hc : ∀ x ∉ Set.range j, (p x : Amb n) = c x) (y : κ) :
    (pullback F j S c).grad q y = F.grad p (j y) := by
  simp only [LocalFun.grad, hj, pullback_ambGrad F j S c q p hcov hj hc]

/-- Restrict a cylinder test to a conditional region. -/
noncomputable def restrictTest {t w : ℕ} (Q : Finset (Site t w))
    (η : Config (Site t w) n) (F : LocalFun (Site t w) n) : LocalFun Q n :=
  pullback F ⟨Subtype.val, Subtype.val_injective⟩ Finset.univ (fun x => (η x : Amb n))

private theorem restrict_glue_in {t w : ℕ} (Q : Finset (Site t w))
    (η : Config (Site t w) n) (q : Config Q n) (x : Q) :
    glue Q q η x = q x := by
  simp [glue, x.property]

private theorem restrict_glue_out {t w : ℕ} (Q : Finset (Site t w))
    (η : Config (Site t w) n) (q : Config Q n)
    (x : Site t w) (hx : x ∉ Set.range (Subtype.val : Q → Site t w)) :
    (glue Q q η x : Amb n) = η x := by
  have h : x ∉ Q := fun h => hx ⟨⟨x, h⟩, rfl⟩
  simp [glue, h]

theorem restrictTest_val {t w : ℕ} (Q : Finset (Site t w)) (η : Config (Site t w) n)
    (F : LocalFun (Site t w) n) (q : Config Q n) :
    (restrictTest Q η F).val q = F.val (glue Q q η) :=
  pullback_val _ _ _ _ _ _ (fun _ _ => Finset.mem_univ _)
    (restrict_glue_in Q η q) (restrict_glue_out Q η q)

theorem restrictTest_grad {t w : ℕ} (Q : Finset (Site t w)) (η : Config (Site t w) n)
    (F : LocalFun (Site t w) n) (q : Config Q n) (x : Q) :
    (restrictTest Q η F).grad q x = F.grad (glue Q q η) x :=
  pullback_grad _ _ _ _ _ _ (fun _ _ => Finset.mem_univ _)
    (restrict_glue_in Q η q) (restrict_glue_out Q η q) x

private noncomputable def onSites (S : Finset ι) (F : LocalFun ι n) : LocalFun ι n :=
  pullback F (Function.Embedding.refl ι) S 0

private theorem onSites_val (S : Finset ι) (F : LocalFun ι n) (hS : F.sites ⊆ S)
    (q : Config ι n) : (onSites S F).val q = F.val q :=
  pullback_val _ _ _ _ q q (fun _ hx => hS hx) (fun _ => rfl)
    (fun x hx => (hx ⟨x, rfl⟩).elim)

private theorem onSites_grad (S : Finset ι) (F : LocalFun ι n) (hS : F.sites ⊆ S)
    (q : Config ι n) (x : ι) : (onSites S F).grad q x = F.grad q x :=
  pullback_grad _ _ _ _ q q (fun _ hx => hS hx) (fun _ => rfl)
    (fun x hx => (hx ⟨x, rfl⟩).elim) x

private noncomputable def addOn (S : Finset ι) (F G : LocalFun ι n) : LocalFun ι n where
  sites := S
  toFun u := (onSites S F).toFun u + (onSites S G).toFun u
  smooth := (onSites S F).smooth.add (onSites S G).smooth

private theorem addOn_ambGrad (S : Finset ι) (F G : LocalFun ι n)
    (q : Config ι n) (x : ι) (i : Fin n) :
    (addOn S F G).ambGrad q x i = (onSites S F).ambGrad q x i + (onSites S G).ambGrad q x i := by
  classical
  by_cases hx : x ∈ S
  · have ha : x ∈ (addOn S F G).sites := hx
    have hf : x ∈ (onSites S F).sites := hx
    have hg : x ∈ (onSites S G).sites := hx
    simp only [LocalFun.ambGrad, ha, hf, hg, dite_true]
    let a : S → Amb n := fun y => q y
    let v : S → Amb n := Pi.single ⟨x, hx⟩ (EuclideanSpace.single i 1)
    let f : (S → Amb n) → ℂ := (onSites S F).toFun
    let g : (S → Amb n) → ℂ := (onSites S G).toFun
    have hF : DifferentiableAt ℝ f a := (onSites S F).smooth.differentiable (by simp) a
    have hG : DifferentiableAt ℝ g a := (onSites S G).smooth.differentiable (by simp) a
    change fderiv ℝ (f + g) a v = fderiv ℝ f a v + fderiv ℝ g a v
    rw [fderiv_add hF hG]
    rfl
  · have ha : x ∉ (addOn S F G).sites := hx
    have hf : x ∉ (onSites S F).sites := hx
    have hg : x ∉ (onSites S G).sites := hx
    simp [LocalFun.ambGrad, ha, hf, hg]

private theorem addOn_grad (S : Finset ι) (F G : LocalFun ι n)
    (q : Config ι n) (x : ι) :
    (addOn S F G).grad q x = (onSites S F).grad q x + (onSites S G).grad q x := by
  ext i
  simp only [LocalFun.grad, WithLp.ofLp_toLp, PiLp.add_apply, addOn_ambGrad,
    mul_add, Finset.sum_add_distrib]
  ring

/-- Adding two cylinder tests uses the union of their supports. -/
theorem exists_add_test (F G : LocalFun ι n) :
    ∃ H : LocalFun ι n, (∀ q, H.val q = F.val q + G.val q) ∧
      ∀ q x, H.grad q x = F.grad q x + G.grad q x := by
  classical
  let S := F.sites ∪ G.sites
  refine ⟨addOn S F G, fun q => ?_, fun q x => ?_⟩
  · change (onSites S F).val q + (onSites S G).val q = _
    rw [onSites_val _ _ Finset.subset_union_left, onSites_val _ _ Finset.subset_union_right]
  · rw [addOn_grad, onSites_grad _ _ Finset.subset_union_left,
      onSites_grad _ _ Finset.subset_union_right]

/-- The zero test has zero value and gradient. -/
theorem exists_zero_test (ι : Type*) (n : ℕ) :
    ∃ F : LocalFun ι n, (∀ q, F.val q = 0) ∧ ∀ q x, F.grad q x = 0 := by
  classical
  let F : LocalFun ι n := ⟨∅, fun _ => 0, contDiff_const⟩
  refine ⟨F, fun _ => rfl, fun q x => ?_⟩
  have hx : x ∉ F.sites := Finset.notMem_empty x
  ext i
  simp [LocalFun.grad, LocalFun.ambGrad, hx]

end SigmaModel.PointDual
