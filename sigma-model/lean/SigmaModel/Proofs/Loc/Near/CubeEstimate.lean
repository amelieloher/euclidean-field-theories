module

public import SigmaModel.Proofs.Loc.Near.TimeCube
public import SigmaModel.Proofs.Loc.Near.WordAlgebra
public import SigmaModel.Defs.Loc.RegionTree

/-! Recovery of the ordered derivative from good-set finite differences
in `LocDerivativeNear` (L3002–L3006). -/

public section

open Classical in
theorem SigmaModel.LocNear.good_cube_estimate {G : Type} [Fintype G] {n : ℕ}
    (ε u t C err : ℝ) (ht : 0 < t) (hC : 0 ≤ C) (hsmall : 14 * t ≤ ε * u / 8)
    (F : Config G n → ℝ) (q : Config G n) (S : Finset G) (w : LocWord G n)
    (hl : 1 ≤ w.length) (hl7 : w.length ≤ 7) (hw : w.IsUnit) (hS : ∀ a ∈ w, a.1 ∈ S)
    (hF : ∀ p, LocRegionNear q p ε u → (∀ x ∉ S, p x = q x) →
      ∃ f : (G → Amb n) → ℝ,
        ContDiffAt ℝ (w.length + 1 : ℕ) f (Bg.ambientConfig p) ∧
        ∀ v, (∀ x ∉ S, v x = q x) → f (Bg.ambientConfig v) = F v)
    (hword : ∀ p, LocRegionNear q p ε u → (∀ x ∉ S, p x = q x) →
      ∀ w' : LocWord G n, w'.length = w.length + 1 → w'.IsUnit →
        (∀ a ∈ w', a.1 ∈ S) → |locWordDeriv w' F p| ≤ C)
    (hval : ∀ p, LocRegionNear q p ε u → (∀ x ∉ S, p x = q x) → |F p - F q| ≤ err) :
    |locWordDeriv w F q| ≤ w.length * C * t + 2 ^ w.length * err / t ^ w.length := by
  let r := w.length
  let g := fun a : Fin r → ℝ => F (locSpinFlow w a q) - F q
  let ψ := fun a : Fin r → ℝ => Bg.ambientConfig (locSpinFlow w a q)
  let f := fun p : Config G n => F p - F q
  have hfix (a : Fin r → ℝ) (x : G) (hx : x ∉ S) : locSpinFlow w a q x = q x :=
    SigmaModel.LocNear.flow_fixed_outside w q hw S hS a x hx
  have hr : (w.length : ℝ) ≤ 7 := by exact_mod_cast hl7
  have hnear (a : Fin r → ℝ) (ha : ‖a‖ ≤ 2 * t) :
      LocRegionNear q (locSpinFlow w a q) ε u := by
    intro x
    have h := SigmaModel.LocNear.spin_motion w hw a q (2 * t) (by positivity)
      (fun i => ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm _ i)).trans ha) x
    exact h.1.trans ((mul_le_mul_of_nonneg_right hr (by positivity)).trans (by linarith))
  have hv : ContDiff ℝ (r + 1 : ℕ) ψ := by
    simp only [ψ, SigmaModel.LocNear.spin_flow_ambient w hw]
    exact (SigmaModel.LocNear.smooth_ambient_flow w (r + 1)).comp
      (contDiff_id.prodMk contDiff_const)
  have hs (a : Fin r → ℝ) (ha : ‖a‖ < 2 * t) : ContDiffAt ℝ (r + 1 : ℕ) g a := by
    obtain ⟨g', hg, he⟩ := hF _ (hnear a ha.le) (hfix a)
    have hh (v : Fin r → ℝ) : F (locSpinFlow w v q) = g' (ψ v) := (he _ (hfix v)).symm
    simp only [g, hh]
    exact (hg.comp a hv.contDiffAt).sub contDiffAt_const
  have hc (a : Fin r → ℝ) (ha : a ∈ Set.Icc (0 : Fin r → ℝ) (fun _ => t)) : ‖a‖ ≤ t :=
    (pi_norm_le_iff_of_nonneg ht.le).mpr fun j => by
      rw [Real.norm_of_nonneg (ha.1 j)]
      exact ha.2 j
  have hd (a : Fin r → ℝ) (ha : a ∈ Set.Icc (0 : Fin r → ℝ) (fun _ => t)) (j : Fin r) :
      ‖iteratedFDeriv ℝ (r + 1) g a (Fin.cons (Pi.single j 1) (fun i => Pi.single i 1))‖ ≤ C := by
    have ha' : ‖a‖ ≤ 2 * t := (hc a ha).trans (by linarith)
    obtain ⟨g', hg, he⟩ := hF _ (hnear a ha') (hfix a)
    obtain ⟨w', hl', hw', hs', h₁⟩ := SigmaModel.LocNear.local_mixed_time w hw q S hS a F g' hg
      he (Fin.cons j id)
    have hvec : (fun i : Fin (r + 1) =>
        (Pi.single (Fin.cons (α := fun _ => Fin r) j id i) 1 : Fin r → ℝ)) =
        Fin.cons (Pi.single j 1) (fun i => Pi.single i 1) := by
      funext i
      cases i using Fin.cases <;> rfl
    rw [hvec] at h₁
    have hh : iteratedFDeriv ℝ (r + 1) g a =
        iteratedFDeriv ℝ (r + 1) (fun t => F (locSpinFlow w t q)) a := by
      change iteratedFDeriv ℝ (r + 1) ((fun t => F (locSpinFlow w t q)) - fun _ => F q) a = _
      rw [iteratedFDeriv_sub_apply _ contDiffAt_const,
        iteratedFDeriv_const_of_ne (by omega : r + 1 ≠ 0), Pi.zero_apply, sub_zero]
      have hcomp (v : Fin r → ℝ) : F (locSpinFlow w v q) = g' (ψ v) := (he _ (hfix v)).symm
      simp only [hcomp]
      exact hg.comp a hv.contDiffAt
    rw [hh, h₁, Real.norm_eq_abs]
    exact hword _ (hnear a ha') (hfix a) w' hl' hw' hs'
  have he (τ : Fin r → Bool) : ‖g (fun i => if τ i then t else 0)‖ ≤ err := by
    let a : Fin r → ℝ := fun i => if τ i then t else 0
    have hh : a ∈ Set.Icc (0 : Fin r → ℝ) (fun _ => t) := by
      refine ⟨fun i => ?_, fun i => ?_⟩
      · change 0 ≤ a i
        cases hi : τ i <;> simp [a, hi, ht.le]
      · cases hi : τ i <;> simp [a, hi, ht.le]
    exact hval _ (hnear a ((hc a hh).trans (by linarith))) (hfix a)
  have hmain := SigmaModel.LocNear.mixed_time_bound r t C err ht hC g hs hd he
  have hzero : iteratedFDeriv ℝ r g 0 = iteratedFDeriv ℝ r (fun t => F (locSpinFlow w t q)) 0 := by
    change iteratedFDeriv ℝ r ((fun t => F (locSpinFlow w t q)) - fun _ => F q) 0 = _
    rw [iteratedFDeriv_sub_apply _ contDiffAt_const,
      iteratedFDeriv_const_of_ne (by omega : r ≠ 0), Pi.zero_apply, sub_zero]
    have h00 : ‖(0 : Fin r → ℝ)‖ < 2 * t := by simpa using (show 0 < 2 * t by positivity)
    have hsm := hs 0 h00
    change ContDiffAt ℝ (r + 1 : ℕ) ((fun t => F (locSpinFlow w t q)) - fun _ => F q) 0 at hsm
    have hfc : ContDiffAt ℝ (r + 1 : ℕ) (fun _ : Fin r → ℝ => F q) 0 := contDiffAt_const
    have hm : ContDiffAt ℝ (r + 1 : ℕ) (fun t => F (locSpinFlow w t q)) 0 := by
      simpa only [Pi.add_apply, Pi.sub_apply, sub_add_cancel] using hsm.add hfc
    exact hm.of_le (by exact_mod_cast Nat.le_succ r)
  rw [hzero, Real.norm_eq_abs] at hmain
  exact hmain
