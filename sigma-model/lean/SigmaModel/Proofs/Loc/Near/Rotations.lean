module

public import SigmaModel.Defs.Loc.Action
public import SigmaModel.Proofs.Bg.Sphere.Rotations.WordFlow
import SigmaModel.Proofs.Loc.ActionDerivative.Flows
import Mathlib.Analysis.Calculus.MeanValue

/-! Motion on the time cube in `LocDerivativeNear` (L2878 and L3002). -/

public section

namespace SigmaModel.LocNear

open NormedSpace

private theorem exp_displacement {n : ℕ} (A : Amb n →L[ℝ] Amb n) (hs : Bg.SpinSkew A)
    (hA : ‖A‖ ≤ 1) (q : Amb n) (hq : ‖q‖ = 1) (t : ℝ) :
    ‖exp (t • A) q - q‖ ≤ |t| := by
  let f := fun s : ℝ => exp ((s * t) • A) q
  have hf (s : ℝ) :
      HasDerivAt f (t • A (exp ((s * t) • A) q)) s := by
    have hin : HasDerivAt (fun v : ℝ => v * t) t s := by
      simpa using (hasDerivAt_id s).mul_const t
    have h := (Bg.hasDerivAt_rotationExp_apply A (s * t) q).scomp s hin
    simpa only [Function.comp_def, id_eq, one_mul, mul_comm t] using h
  have hder (s : ℝ) : ‖t • A (exp ((s * t) • A) q)‖ ≤ |t| := by
    rw [norm_smul, Real.norm_eq_abs]
    conv_rhs => rw [← mul_one |t|]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact (A.le_opNorm _).trans (by simpa only [Bg.rotationExp_norm A hs, hq, mul_one] using hA)
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := 1) (C := |t|)
    (f := f) (fun s _ => (hf s).hasDerivWithinAt) (fun s _ => hder s) 1 (by simp)
  simpa [f, Bg.rotationExp_zero] using h

private theorem ambient_motion {G : Type*} [DecidableEq G] {n : ℕ}
    (w : LocWord G n) (hw : w.IsUnit) (t : Fin w.length → ℝ)
    (q : G → Amb n) (hq : ∀ x, ‖q x‖ = 1) (R : ℝ) (hR : 0 ≤ R)
    (ht : ∀ j, |t j| ≤ R) (x : G) :
    ‖Bg.rotFlow w t q x‖ = 1 ∧ ‖Bg.rotFlow w t q x - q x‖ ≤ w.length * R ∧
      (x ∉ w.map Prod.fst → Bg.rotFlow w t q x = q x) := by
  induction w generalizing q with
  | nil => simpa [Bg.rotFlow] using hq x
  | cons a w ih =>
    obtain ⟨y, A⟩ := a
    let p := Function.update q y (exp (t 0 • A) (q y))
    have hA := hw (y, A) (List.mem_cons_self ..)
    have hp (z : G) : ‖p z‖ = 1 := by
      by_cases hz : z = y
      · subst z
        simp [p, Bg.rotationExp_norm A hA.1, hq]
      · simpa only [p, Function.update_of_ne hz] using hq z
    have hs : ‖p x - q x‖ ≤ R := by
      by_cases hx : x = y
      · subst x
        simpa only [p, Function.update_self] using
          (exp_displacement A hA.1 hA.2 (q y) (hq y) (t 0)).trans (ht 0)
      · simpa [p, Function.update_of_ne hx] using hR
    obtain ⟨hunit, hdisp, hfix⟩ := ih (fun a ha => hw a (List.mem_cons_of_mem _ ha))
      (fun j => t j.succ) p hp (fun j => ht j.succ)
    change ‖Bg.rotFlow w (fun j => t j.succ) p x‖ = 1 ∧
      ‖Bg.rotFlow w (fun j => t j.succ) p x - q x‖ ≤ (w.length + 1 : ℕ) * R ∧
        (x ∉ ((y, A) :: w).map Prod.fst → _)
    refine ⟨hunit, ?_, fun hx => ?_⟩
    · have htri := norm_sub_le_norm_sub_add_norm_sub
        (Bg.rotFlow w (fun j => t j.succ) p x) (p x) (q x)
      simpa [Nat.cast_add, add_mul] using htri.trans (add_le_add hdisp hs)
    · have hx' : x ≠ y ∧ x ∉ w.map Prod.fst := by simpa using hx
      change Bg.rotFlow w (fun j => t j.succ) p x = q x
      rw [hfix hx'.2]
      exact Function.update_of_ne hx'.1 _ _

theorem spin_motion {G : Type*} {n : ℕ} (w : LocWord G n) (hw : w.IsUnit)
    (t : Fin w.length → ℝ) (q : Config G n) (R : ℝ) (hR : 0 ≤ R) (ht : ∀ j, |t j| ≤ R)
    (x : G) : ‖(locSpinFlow w t q x : Amb n) - q x‖ ≤ w.length * R ∧
      (x ∉ w.map Prod.fst → locSpinFlow w t q x = q x) := by
  classical
  obtain ⟨hu, hd, hf⟩ := ambient_motion w hw t (Bg.ambientConfig q)
    (fun x => mem_sphere_zero_iff_norm.mp (q x).property) R hR ht x
  have hm : Bg.rotFlow w t (Bg.ambientConfig q) x ∈ Metric.sphere (0 : Amb n) 1 :=
    mem_sphere_zero_iff_norm.mpr hu
  refine ⟨?_, fun hx => Subtype.ext ?_⟩
  · simpa only [locSpinFlow, dite_eq_left hm, Bg.ambientConfig] using hd
  · simpa only [locSpinFlow, dite_eq_left hm, Bg.ambientConfig] using hf hx

open Classical in
theorem spin_flow_ambient {G : Type*} {n : ℕ} (w : LocWord G n) (hw : w.IsUnit)
    (t : Fin w.length → ℝ) (q : Config G n) :
    Bg.ambientConfig (locSpinFlow w t q) = Bg.rotFlow w t (Bg.ambientConfig q) := by
  funext x
  have h := (ambient_motion w hw t (Bg.ambientConfig q) (fun x => by simp [Bg.ambientConfig])
    ‖t‖ (norm_nonneg _) (fun j => (Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm _ j)) x).1
  have hm := mem_sphere_zero_iff_norm.mpr h
  simp only [Bg.ambientConfig, locSpinFlow, dite_eq_left hm]

theorem ambient_mixed_time {G : Type*} [Fintype G] {n m : ℕ}
    (w : LocWord G n) (hw : w.IsUnit) (F : (G → Amb n) → ℝ) (hF : ContDiff ℝ m F)
    (q : Config G n) (a : Fin w.length → ℝ) (j : Fin m → Fin w.length) :
    ∃ w' : LocWord G n, w'.length = m ∧ w'.IsUnit ∧
      (∀ c ∈ w', c.1 ∈ w.map Prod.fst) ∧
      iteratedFDeriv ℝ m (fun t => F (Bg.ambientConfig (locSpinFlow w t q))) a
        (fun k => Pi.single (j k) 1) =
        locWordDeriv w' (fun p => F (Bg.ambientConfig p)) (locSpinFlow w a q) := by
  classical
  have hsk (c) (hc : c ∈ w) := (hw c hc).1
  obtain ⟨w', hwlen, hword, he⟩ :=
    (Bg.RotWordFlow.proof n w F (Bg.ambientConfig q) hsk).2 m hF a j
  have hunit (c) (hc : c ∈ w') : Bg.SpinSkew c.2 ∧ ‖c.2‖ ≤ 1 := by
    obtain ⟨hs, k, _, hn⟩ := hword c hc
    exact ⟨hs, hn.trans_le (hw _ (List.get_mem _ _)).2⟩
  refine ⟨w', hwlen, hunit, fun c hc => ?_, ?_⟩
  · obtain ⟨_, k, hx, _⟩ := hword c hc
    exact List.mem_map.mpr ⟨_, List.get_mem _ _, hx.symm⟩
  · simp only [locWordDeriv, spin_flow_ambient _ hw, spin_flow_ambient _ hunit]
    refine he.trans ?_
    have hh := (Bg.RotWordFlow.proof n w' F (Bg.rotFlow w a (Bg.ambientConfig q))
      (fun c hc => (hunit c hc).1)).1 (by rwa [hwlen])
    exact hh.symm

open Classical in
theorem smooth_ambient_flow {G : Type*} [Fintype G] {n : ℕ} (w : LocWord G n)
    (k : ℕ) :
    ContDiff ℝ k (fun p : (Fin w.length → ℝ) × (G → Amb n) => Bg.rotFlow w p.1 p.2) := by
  exact (LocDerivative.rotFlow_smooth w).of_le (by simp)

end SigmaModel.LocNear
