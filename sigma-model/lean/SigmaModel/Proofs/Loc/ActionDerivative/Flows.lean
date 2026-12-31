module

public import SigmaModel.Statements.Loc.Prefix
import SigmaModel.Proofs.Bg.Sphere.Rotations.Flow
import SigmaModel.Proofs.Bg.Gauss.Param.ParamSmooth
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Rotation paths for the bounds in `LocActionDerivative` and `LocBlockDerivative`
(L2740–L2744, L2754–L2760). -/

public section

namespace SigmaModel.LocDerivative

open Set MeasureTheory Filter
open NormedSpace

noncomputable section

private abbrev Generator (n : ℕ) := Amb n →L[ℝ] Amb n
abbrev Times (r : ℕ) := Fin r → ℝ
private abbrev SpinData (n r : ℕ) := (Fin r → Generator n) × Amb n

private def path {n : ℕ} : (r : ℕ) → Times r → SpinData n r → Amb n
  | 0, _, p => p.2
  | r + 1, t, p =>
      path r (fun j => t j.succ) (fun j => p.1 j.succ, exp (t 0 • p.1 0) p.2)

private theorem smooth_path {n : ℕ} (r : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : Times r × SpinData n r => path r p.1 p.2) := by
  induction r with
  | zero => exact contDiff_snd.comp contDiff_snd
  | succ r ih =>
    have he : ContDiff ℝ (⊤ : ℕ∞) (exp : Generator n → Generator n) :=
      contDiff_iff_contDiffAt.mpr fun A => (exp_analytic (𝕂 := ℝ) A).contDiffAt
    have ht : ContDiff ℝ (⊤ : ℕ∞) (fun p : Times (r + 1) × SpinData n (r + 1) => p.1 0) :=
      by fun_prop
    have hA : ContDiff ℝ (⊤ : ℕ∞)
        (fun p : Times (r + 1) × SpinData n (r + 1) => p.2.1 0) :=
      by fun_prop
    have htail : ContDiff ℝ (⊤ : ℕ∞)
        (fun (p : Times (r + 1) × SpinData n (r + 1)) (j : Fin r) => p.1 j.succ) :=
      contDiff_pi.mpr fun j => by fun_prop
    have hgens : ContDiff ℝ (⊤ : ℕ∞)
        (fun (p : Times (r + 1) × SpinData n (r + 1)) (j : Fin r) => p.2.1 j.succ) :=
      contDiff_pi.mpr fun j => by fun_prop
    exact ih.comp (htail.prodMk (hgens.prodMk
      ((he.comp (ht.smul hA)).clm_apply (contDiff_snd.comp contDiff_snd))))

private def generators {G : Type*} [DecidableEq G] {n : ℕ} (w : LocWord G n) (x : G) :
    Fin w.length → Generator n :=
  fun j => if (w.get j).1 = x then (w.get j).2 else 0

private theorem rotFlow_eq_path {G : Type*} [DecidableEq G] {n : ℕ} (w : LocWord G n)
    (t : Times w.length) (q : G → Amb n) (x : G) :
    Bg.rotFlow w t q x = path w.length t (generators w x, q x) := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
    rcases a with ⟨y, A⟩
    rw [Bg.rotFlow, ih]
    change path w.length (fun j => t j.succ) (_, _) =
      path w.length (fun j => t j.succ) (_, _)
    congr 2
    by_cases h : y = x
    · subst y
      simp [generators, Function.update_self]
    · simp only [generators, Function.update_of_ne (Ne.symm h)]
      change q x = (exp ((t 0) • (if y = x then A else (0 : Generator n)))) (q x)
      have he : (if y = x then A else (0 : Generator n)) = 0 := ite_eq_right h
      have hzsmul : t 0 • (0 : Generator n) = 0 := by
        ext1 v
        change t 0 • (0 : Amb n) = 0
        exact smul_zero _
      have ha : t 0 • (if y = x then A else (0 : Generator n)) = 0 :=
        (congrArg (fun B : Generator n => t 0 • B) he).trans hzsmul
      have hz : exp (0 : Generator n) = 1 := exp_zero
      exact (congrArg (fun B : Generator n => (exp B) (q x)) ha |>.trans
        (congrArg (fun B : Generator n => B (q x)) hz)).symm

theorem rotFlow_smooth {G : Type*} [Fintype G] [DecidableEq G] {n : ℕ} (w : LocWord G n) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : Times w.length × (G → Amb n) => Bg.rotFlow w p.1 p.2) := by
  apply contDiff_pi.mpr
  intro x
  simp only [rotFlow_eq_path]
  exact (smooth_path w.length).comp (contDiff_fst.prodMk (contDiff_const.prodMk
    (by fun_prop)))

theorem rotFlow_norm {G : Type*} [DecidableEq G] {n : ℕ} (w : LocWord G n)
    (hw : w.IsUnit) (t : Times w.length) (q : G → Amb n) (x : G) :
    ‖Bg.rotFlow w t q x‖ = ‖q x‖ := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
    rcases a with ⟨y, A⟩
    rw [Bg.rotFlow, ih (fun a ha => hw a (List.mem_cons_of_mem _ ha))]
    by_cases h : x = y
    · subst x
      have hA : Bg.SpinSkew A := (hw (y, A) (List.mem_cons_self ..)).1
      rw [Function.update_self, Bg.rotationExp_norm A hA]
    · rw [Function.update_of_ne h]

open Classical in
theorem ambient_locSpinFlow {G : Type*} {n : ℕ} (w : LocWord G n) (hw : w.IsUnit)
    (t : Times w.length) (q : Config G n) :
    Bg.ambientConfig (locSpinFlow w t q) = Bg.rotFlow w t (Bg.ambientConfig q) := by
  funext x
  have h : Bg.rotFlow w t (Bg.ambientConfig q) x ∈ Metric.sphere (0 : Amb n) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, rotFlow_norm w hw]
    simp [Bg.ambientConfig]
  change ((locSpinFlow w t q x : Sph n) : Amb n) = _
  rw [locSpinFlow, dite_eq_left h]

theorem rotFlow_fixed {G : Type*} [DecidableEq G] {n : ℕ} (w : LocWord G n)
    (t : Times w.length) (q : G → Amb n) (x : G) (hx : x ∉ w.map Prod.fst) :
    Bg.rotFlow w t q x = q x := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
    have h : x ≠ a.1 ∧ x ∉ List.map Prod.fst w := by simpa using hx
    rw [Bg.rotFlow, ih _ _ h.2, Function.update_of_ne h.1]

theorem continuous_section_jet {E D F Ω : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Ω]
    {f : E × D → F} (hF : ContDiff ℝ (⊤ : ℕ∞) f)
    {g : Ω → D} (hg : Continuous g) (j : ℕ) :
    Continuous fun p : E × Ω => iteratedFDeriv ℝ j (fun x => f (x, g p.2)) p.1 := by
  let A := ContinuousLinearMap.inl ℝ E D
  have he (x : E) (z : Ω) :
      iteratedFDeriv ℝ j (fun y => f (y, g z)) x =
        ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin j => A)
          (iteratedFDeriv ℝ j f (x, g z)) := by
    let G := fun p : E × D => f (p + (0, g z))
    have hG : ContDiff ℝ (⊤ : ℕ∞) G := hF.comp (contDiff_id.add contDiff_const)
    have heq : (fun y => f (y, g z)) = G ∘ A := by ext y; simp [G, A]
    rw [heq, A.iteratedFDeriv_comp_right hG x (by simp)]
    change ContinuousMultilinearMap.compContinuousLinearMap
      (iteratedFDeriv ℝ j (fun p => f (p + (0, g z))) (A x)) (fun _ => A) = _
    rw [iteratedFDeriv_comp_add_right]
    simp [A, ContinuousMultilinearMap.compContinuousLinearMapL]
  simp_rw [he]
  exact (ContinuousLinearMap.continuous _).comp
    ((hF.continuous_iteratedFDeriv (by simp)).comp
      (continuous_fst.prodMk (hg.comp continuous_snd)))

theorem rotation_path_bounds (n r : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {G : Type*} [DecidableEq G] (w : LocWord G n),
      w.length = r → w.IsUnit → ∀ (q : G → Amb n) (x : G), ‖q x‖ ≤ 1 →
      ∀ j ≤ r, ‖iteratedFDeriv ℝ j (fun t => Bg.rotFlow w t q x) 0‖ ≤ C := by
  let K := Metric.closedBall (0 : Fin r → Generator n) 1 ×ˢ
    Metric.closedBall (0 : Amb n) 1
  have hK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hc (j : ℕ) : Continuous fun p : SpinData n r =>
      iteratedFDeriv ℝ j (fun t => path r t p) 0 :=
    (continuous_section_jet (smooth_path r) continuous_id j).comp
      (continuous_const.prodMk continuous_id)
  choose C hC using fun j : ℕ => hK.exists_bound_of_continuousOn (hc j).continuousOn
  refine ⟨1 + ∑ j ∈ Finset.range (r + 1), max (C j) 0, ?_, ?_⟩
  · exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => le_max_right (C j) 0)
  intro G inst w hr hw q x hq j hj
  subst r
  simp only [rotFlow_eq_path]
  have hp : (generators w x, q x) ∈ K := by
    refine ⟨?_, by simpa using hq⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have hn := (hw (w.get i) (List.get_mem _ _)).2
    change ‖(if (w.get i).1 = x then (w.get i).2 else 0)‖ ≤ 1
    split_ifs
    · exact hn
    · simp
  exact (hC j _ hp).trans ((le_max_left _ _).trans
    ((Finset.single_le_sum (f := fun j => max (C j) 0) (fun k _ => le_max_right _ _)
      (Finset.mem_range.mpr (by omega))).trans (le_add_of_nonneg_left zero_le_one)))


end

end SigmaModel.LocDerivative
