module

public import SigmaModel.Proofs.Loc.Near.Ambient
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Linear operations and local agreement for the ordered derivatives in
`LocDerivativeNear` (L3004–L3008). -/

public section

namespace SigmaModel.LocNear

variable {G : Type*} [Fintype G] {n : ℕ} (w : LocWord G n) (q : Config G n)

omit [Fintype G] in
theorem word_add (f g : Config G n → ℝ)
    (hf : ContDiffAt ℝ w.length (fun t => f (locSpinFlow w t q)) 0)
    (hg : ContDiffAt ℝ w.length (fun t => g (locSpinFlow w t q)) 0) :
    locWordDeriv w (fun p => f p + g p) q = locWordDeriv w f q + locWordDeriv w g q := by
  exact DFunLike.congr_fun (iteratedFDeriv_add_apply hf hg) _

omit [Fintype G] in
theorem word_sub (f g : Config G n → ℝ)
    (hf : ContDiffAt ℝ w.length (fun t => f (locSpinFlow w t q)) 0)
    (hg : ContDiffAt ℝ w.length (fun t => g (locSpinFlow w t q)) 0) :
    locWordDeriv w (fun p => f p - g p) q = locWordDeriv w f q - locWordDeriv w g q := by
  exact DFunLike.congr_fun (iteratedFDeriv_sub_apply hf hg) _

omit [Fintype G] in
theorem word_smul (c : ℝ) (f : Config G n → ℝ)
    (hf : ContDiffAt ℝ w.length (fun t => f (locSpinFlow w t q)) 0) :
    locWordDeriv w (fun p => c * f p) q = c * locWordDeriv w f q := by
  exact DFunLike.congr_fun (iteratedFDeriv_const_smul_apply' (a := c) hf) _

omit [Fintype G] in
theorem flow_fixed_outside (hw : w.IsUnit) (S : Finset G) (hS : ∀ c ∈ w, c.1 ∈ S)
    (t : Fin w.length → ℝ) (x : G) (hx : x ∉ S) : locSpinFlow w t q x = q x := by
  refine (spin_motion w hw t q ‖t‖ (norm_nonneg _)
    (fun j => (Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm _ j)) x).2 ?_
  rintro h
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
  exact hx (hS c hc)

open Classical in
theorem word_eq_of_ambient_agreement (hw : w.IsUnit) (hl : 1 ≤ w.length)
    (S : Finset G) (hS : ∀ c ∈ w, c.1 ∈ S) (F : Config G n → ℝ)
    (f : (G → Amb n) → ℝ) (a : ℝ)
    (hf : ContDiff ℝ w.length f)
    (he : ∀ p, (∀ x ∉ S, p x = q x) → F p = f (Bg.ambientConfig p) + a) :
    locWordDeriv w F q = Bg.rotWord w f (Bg.ambientConfig q) := by
  let g : Config G n → ℝ := fun p => f (Bg.ambientConfig p)
  have hg : ContDiffAt ℝ w.length (fun t => g (locSpinFlow w t q)) 0 := by
    simp only [g, spin_flow_ambient w hw]
    exact (hf.comp ((smooth_ambient_flow w w.length).comp
      (contDiff_id.prodMk contDiff_const))).contDiffAt
  have ha : locWordDeriv w (fun _ => a) q = 0 := by
    unfold locWordDeriv
    rw [iteratedFDeriv_const_of_ne (by omega : w.length ≠ 0)]
    rfl
  have he' : (fun t => F (locSpinFlow w t q)) =
      fun t => g (locSpinFlow w t q) + a := funext fun t =>
    he _ (fun x hx => flow_fixed_outside w q hw S hS t x hx)
  calc
    _ = locWordDeriv w (fun p => g p + a) q := by simp only [locWordDeriv, he']
    _ = locWordDeriv w g q := by rw [word_add w q g (fun _ => a) hg contDiffAt_const, ha, add_zero]
    _ = _ := ambient_word_jet w hw q g f (fun _ => rfl) hf.contDiffAt

end SigmaModel.LocNear
