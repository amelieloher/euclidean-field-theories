module

public import SigmaModel.Proofs.Del.RefinementEstimates.MeshDifferenceError
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# DelRefinementEstimates: integral of the directional quotient error
Count the second differences in the physical window, P2:L4461–4464.
-/

public section

namespace SigmaModel.DelRefinementEstimates

open Compact Del MeasureTheory

/-- A mesh index read on the torus relative to its centre. -/
@[expose] def meshSite {R : ℕ} (o : Site R R) (p : ℤ × ℤ) : Site R R :=
  o+((p.1 : ZMod R),(p.2 : ZMod R))

theorem meshSite_add {R : ℕ} (o : Site R R) (p q : ℤ × ℤ) :
    meshSite o (p+q) = meshSite o p+meshSite (0 : Site R R) q := by
  simp [meshSite, Prod.fst_add, Prod.snd_add, Int.cast_add, Prod.mk_add_mk, add_assoc]

private theorem meshStep_site {R : ℕ} (i : Fin 2) :
    meshSite (0 : Site R R) (meshStep i) = latticeStep i := by
  fin_cases i <;> simp [meshSite, meshStep, latticeStep]

private theorem measurable_meshField (h : ℝ) (u : ℤ × ℤ → Amb 3) :
    Measurable (meshField h u) := by
  have hp := measurable_meshIndex h
  have hx : Measurable (fun z : E2 => z 0/h - (meshIndex h z).1) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable.div_const h).sub
      ((Measurable.of_discrete (f := (Int.cast : ℤ → ℝ))).comp hp.fst)
  have hy : Measurable (fun z : E2 => z 1/h - (meshIndex h z).2) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable.div_const h).sub
      ((Measurable.of_discrete (f := (Int.cast : ℤ → ℝ))).comp hp.snd)
  have hv (a b : ℤ) : Measurable (fun z => u ((meshIndex h z).1+a,(meshIndex h z).2+b)) :=
    (Measurable.of_discrete (f := fun p : ℤ × ℤ => u (p.1+a,p.2+b))).comp hp
  have h₀ := hv 0 0
  have h₁ := hv 1 0
  have h₂ := hv 0 1
  have h₃ := hv 1 1
  simp only [add_zero] at h₀ h₁ h₂
  exact Measurable.ite (measurableSet_le (hx.add hy) measurable_const)
    ((((measurable_const.sub hx).sub hy).smul h₀).add (hx.smul h₁) |>.add (hy.smul h₂))
    ((((hx.add hy).sub measurable_const).smul h₃).add ((measurable_const.sub hy).smul h₁) |>.add
      ((measurable_const.sub hx).smul h₂))

private theorem sum_shifted_budget {R : ℕ} [NeZero R] (q : Config (Site R R) 3)
    (o o' : Site R R) (r m : ℕ) (i : Fin 2) (S : Finset (ℤ × ℤ))
    (hinj : Set.InjOn (meshSite o) ↑S)
    (hroom : ∀ p ∈ S, ∀ t ∈ meshDifferenceStencil m,
      meshSite o (p+(t.1 : ℤ) • meshStep i+(t.2.1.val : ℤ) • meshStep (1-i)) ∈ ball o' r) :
    ∑ p ∈ S, meshDifferenceBudget (fun p => (q (meshSite o p) : Amb 3)) i p m ≤
      4*(m+1 : ℕ)*secondDifferenceSq o' r q := by
  classical
  unfold meshDifferenceBudget
  rw [Finset.sum_comm]
  have h (t) (ht : t ∈ meshDifferenceStencil m) :
      (∑ p ∈ S, ‖meshDiff (meshDiff (fun p => (q (meshSite o p) : Amb 3)) i) t.2.2
        (p+(t.1 : ℤ) • meshStep i+(t.2.1.val : ℤ) • meshStep (1-i))‖^2) ≤
        secondDifferenceSq o' r q := by
    let f (p : ℤ × ℤ) :=
      meshSite o (p+(t.1 : ℤ) • meshStep i+(t.2.1.val : ℤ) • meshStep (1-i))
    have hfi : Set.InjOn f ↑S := by
      intro p hp q hq he
      dsimp only [f] at he
      simp only [meshSite_add] at he
      exact hinj hp hq (add_right_cancel (add_right_cancel he))
    let g := fun (x : Site R R) =>
      ‖(q (x+latticeStep t.2.2+latticeStep i) : Amb 3) -
        q (x+latticeStep t.2.2)-q (x+latticeStep i)+q x‖^2
    calc
      _ = ∑ p ∈ S, g (f p) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        unfold g meshDiff
        simp only [meshSite_add, meshStep_site, f]
        congr 1
        abel_nf
      _ = ∑ x ∈ S.image f, g x := (Finset.sum_image (fun _ hp _ hq => hfi hp hq)).symm
      _ ≤ ∑ x ∈ ball o' r, g x := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by dsimp [g]; positivity)
        intro x hx
        obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
        exact hroom p hp t ht
      _ ≤ _ := by
        unfold secondDifferenceSq
        refine Finset.sum_le_sum fun x _ => ?_
        let N (a b : Fin 2) := ‖(q (x+latticeStep a+latticeStep b) : Amb 3) -
          q (x+latticeStep a)-q (x+latticeStep b)+q x‖^2
        calc
          _ = N t.2.2 i := rfl
          _ ≤ ∑ b, N t.2.2 b := Finset.single_le_sum (f := N t.2.2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
          _ ≤ ∑ a, ∑ b, N a b := Finset.single_le_sum (f := fun a => ∑ b, N a b)
            (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ t.2.2)
  refine (Finset.sum_le_sum h).trans_eq ?_
  have hcard : (meshDifferenceStencil m).card = 4*(m+1) := by
    simp [meshDifferenceStencil, Fintype.card_prod]
    omega
  simp [hcard]

/-- The squared directional error between a derivative and a quotient over m cells
integrates to at most a constant times m² times the local counting norm. -/
theorem integral_quotient_error {R : ℕ} [NeZero R] {h : ℝ} (hh : 0 < h)
    (q : Config (Site R R) 3) (o o' : Site R R) (r : ℕ) {m : ℕ} (hm : 0 < m)
    (i : Fin 2) (B : Set E2) (S : Finset (ℤ × ℤ))
    (hS : ∀ z ∈ B, meshIndex h z ∈ S)
    (hB : MeasurableSet B) (hinj : Set.InjOn (meshSite o) ↑S)
    (hroom : ∀ p ∈ S, ∀ t ∈ meshDifferenceStencil m,
      meshSite o (p+(t.1 : ℤ) • meshStep i+(t.2.1.val : ℤ) • meshStep (1-i)) ∈ ball o' r) :
    let f := affineField h o q
    let F := fun z => ‖fderiv ℝ f z (EuclideanSpace.single i 1) -
      (h*m)⁻¹ • (f (z+(h*m) • EuclideanSpace.single i 1)-f z)‖^2
    IntegrableOn F B ∧ ∫ z in B, F z ≤ 1024*(m+1 : ℕ)^2*secondDifferenceSq o' r q := by
  let u := fun p => (q (meshSite o p) : Amb 3)
  let f := meshField h u
  let F := fun z : E2 => ‖fderiv ℝ f z (EuclideanSpace.single i 1) -
    (h*m)⁻¹ • (f (z+(h*m) • EuclideanSpace.single i 1)-f z)‖^2
  let C := fun p => 256*(m+1 : ℕ)*h⁻¹^2*meshDifferenceBudget u i p m
  have hf : Measurable f := measurable_meshField h u
  let shift : E2 := (h*m) • EuclideanSpace.single i 1
  have hshift : Measurable (fun z : E2 => z+shift) := measurable_id.add measurable_const
  have hdiff : Measurable (fun z : E2 => f (z+shift)-f z) := (hf.comp hshift).sub hf
  have hF : Measurable F := by
    unfold F
    apply Measurable.pow_const
    apply Measurable.norm
    exact (measurable_fderiv_apply_const ℝ f (EuclideanSpace.single i 1)).sub
      ((measurable_const (a := (h*m)⁻¹)).smul hdiff)
  have hC (p) : 0 ≤ C p := by
    dsimp [C, meshDifferenceBudget]
    positivity
  have hae : ∀ᵐ z ∂volume.restrict B, meshIndex h z ∈ S ∧ 0 ≤ F z ∧ F z ≤ C (meshIndex h z) := by
    filter_upwards [(ae_restrict_iff' hB).2 (Filter.Eventually.of_forall hS),
      ae_restrict_of_ae (ae_mesh_difference_error hh u i hm)] with z h₁ h₂
    exact ⟨h₁, sq_nonneg _, h₂⟩
  obtain ⟨hi, hI⟩ := integral_le_cell_sum hh B S F C hF (fun p _ => hC p) hae
  have hsum := sum_shifted_budget q o o' r m i S hinj hroom
  have hf' : f = affineField h o q := meshField_eq_affineField h o q
  refine ⟨by simpa only [F, hf'] using hi, ?_⟩
  change (∫ z in B, ‖fderiv ℝ (affineField h o q) z (EuclideanSpace.single i 1) -
    (h*m)⁻¹ • (affineField h o q (z+(h*m) • EuclideanSpace.single i 1)-
      affineField h o q z)‖^2) ≤ _
  rw [← hf']
  change ∫ z in B, F z ≤ _
  refine hI.trans ?_
  dsimp only [C]
  rw [← Finset.mul_sum, ← mul_assoc, show h^2*(256*(m+1 : ℕ)*h⁻¹^2) = 256*(m+1 : ℕ) by
    push_cast; field_simp]
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by push_cast; ring)

end SigmaModel.DelRefinementEstimates
